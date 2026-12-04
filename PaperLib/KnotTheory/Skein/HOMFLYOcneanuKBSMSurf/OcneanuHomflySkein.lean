module

public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace
public import TauCeti.KnotTheory.Hecke.Trace
public import TauCeti.KnotTheory.Homfly.Jones
public import TauCeti.KnotTheory.Markov.Alexander

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.TemperleyLieb.Basic
import TauCeti.Algebra.TemperleyLieb.MarkovTrace
import TauCeti.Algebra.TemperleyLieb.Tower
import TauCeti.Algebra.TypeAHeckeAlgebra.CosetBasis
import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
import TauCeti.Algebra.TypeAHeckeAlgebra.Infinite
import TauCeti.Algebra.TypeAHeckeAlgebra.MarkovTrace
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.HeckeSkein
import TauCeti.KnotTheory.Homfly.Existence
import TauCeti.KnotTheory.Homfly.Reduced
import TauCeti.KnotTheory.Homfly.Specialization
import TauCeti.KnotTheory.Markov.Basic
import TauCeti.KnotTheory.Markov.Conway
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.TemperleyLieb
import TauCeti.LinearAlgebra.Matrix.ExtendLast

/-!
# Ocneanu Markov Trace, HOMFLY-PT Skein Specializations, and Annular Kauffman Skein Algebra

Four skein-theoretic pillars under standard Lean axioms: (1) Jones–coset & Markov uniqueness
(`ocneanuTrace_iwahoriHecke_uniqueMarkov`); (2) HOMFLY-PT `homflyptPoly` & specializations
(`homflyptPoly_specializes_alexanderJones`); (3) Franks–Williams–Morton braid-index lower bound
(`franksWilliamsMorton_braidIndex_lowerBound`); (4) `AnnulusSkein R A ≃ₐ[R] Polynomial R`,
Chebyshev $S_n(z)$ basis & Jones–Wenzl closure (`kbsmAnnulus_chebyshevPolynomial_algIso`).
-/

public noncomputable section
namespace KnotTheory.OcneanuConwayTorus
open TauCeti

/-! ### 1. Jones–Coset Direct Sum Decomposition & Ocneanu Markov Trace -/

section OcneanuHeckeTower
open InfiniteTypeAHeckeAlgebra
section StageCondExp
variable {R : Type*} [CommRing R] (q : Rˣ)

/-- Stage inclusion `stage R q n →ₐ[R] stage R q (n + 1)` in the infinite type-A Hecke algebra. -/
def heckeStageIncl (n : ℕ) : stage R q n →ₐ[R] stage R q (n + 1) :=
  Subalgebra.inclusion (stage_mono n.le_succ)
theorem heckeStageIncl_def (n : ℕ) :
    heckeStageIncl q n = Subalgebra.inclusion (stage_mono n.le_succ) := (rfl)
@[simp, grind =] theorem coe_heckeStageIncl (n : ℕ) (x : stage R q n) :
    ((heckeStageIncl q n x : stage R q (n + 1)) : InfiniteTypeAHeckeAlgebra R q) = x := (rfl)
/-- The generator `T q n` viewed inside `stage R q (n + 2)`. -/
def heckeLastT (n : ℕ) : stage R q (n + 2) := ⟨T q n, T_mem_stage (by omega)⟩
theorem heckeLastT_def (n : ℕ) : heckeLastT q n = ⟨T q n, T_mem_stage (by omega)⟩ := (rfl)
@[simp, grind =] theorem coe_heckeLastT (n : ℕ) :
    ((heckeLastT q n : stage R q (n + 2)) : InfiniteTypeAHeckeAlgebra R q) = T q n := (rfl)
variable (R) in
/-- Left `R`-submodule `H_{n+1}` inside `H_{n+2}` (`stage R q (n + 2)`). -/
def heckeStageLeftSubmod (n : ℕ) : Submodule R (stage R q (n + 2)) :=
  LinearMap.range (heckeStageIncl q (n + 1)).toLinearMap
variable (R) in theorem heckeStageLeftSubmod_def (n : ℕ) :
    heckeStageLeftSubmod R q n = LinearMap.range (heckeStageIncl q (n + 1)).toLinearMap := (rfl)
@[simp, grind =] theorem mem_heckeStageLeftSubmod_iff {n : ℕ} {x : stage R q (n + 2)} :
    x ∈ heckeStageLeftSubmod R q n ↔ ∃ a : stage R q (n + 1), heckeStageIncl q (n + 1) a = x :=
  Iff.rfl
variable (R) in
/-- Bimodule `R`-submodule `H_{n+1} T_n H_{n+1}` inside `H_{n+2}`. -/
def heckeStageBimoduleSubmod (n : ℕ) : Submodule R (stage R q (n + 2)) :=
  Submodule.span R (Set.range fun p : stage R q (n + 1) × stage R q (n + 1) ↦
    heckeStageIncl q (n + 1) p.1 * heckeLastT q n * heckeStageIncl q (n + 1) p.2)
variable (R) in theorem heckeStageBimoduleSubmod_def (n : ℕ) : heckeStageBimoduleSubmod R q n =
    Submodule.span R (Set.range fun p : stage R q (n + 1) × stage R q (n + 1) ↦
      heckeStageIncl q (n + 1) p.1 * heckeLastT q n * heckeStageIncl q (n + 1) p.2) := (rfl)
@[simp] theorem incl_mul_lastT_mul_incl_mem_heckeStageBimoduleSubmod (n : ℕ)
    (a b : stage R q (n + 1)) : heckeStageIncl q (n + 1) a * heckeLastT q n *
      heckeStageIncl q (n + 1) b ∈ heckeStageBimoduleSubmod R q n :=
  Submodule.subset_span ⟨(a, b), rfl⟩
private lemma incl_mul_lastT_mul_incl_coset_eq (n : ℕ) (a b : stage R q (n + 1)) :
    heckeStageIncl q (n + 1) a * heckeLastT q n * heckeStageIncl q (n + 1) b = ∑ m : Fin (n + 1),
      heckeStageIncl q (n + 1) (a * heckeStageIncl q n ((cosetEquiv R q n).symm b m)) *
        ⟨cosetRep q (n + 1) m, cosetRep_mem_stage (n + 1) m⟩ := by
  conv_lhs => rw [← (cosetEquiv R q n).apply_symm_apply b]
  simp only [cosetEquiv_apply, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  ext; simp only [Subalgebra.coe_mul, coe_heckeLastT, heckeStageIncl_def, Subalgebra.coe_inclusion]
  rw [mul_assoc (a : InfiniteTypeAHeckeAlgebra R q), ← mul_assoc (T q n), (commute_T_of_mem_stage
    le_rfl ((cosetEquiv R q n).symm b m).2).eq, mul_assoc _ (T q n),
    ← cosetRep_succ (Nat.lt_succ_iff.1 m.2), ← mul_assoc]
/-- Finite-stage conditional expectation `H_{n+2}(q) →ₗ[R] H_{n+1}(q)` with parameter `z`. -/
def heckeCondExp (z : R) (n : ℕ) : stage R q (n + 2) →ₗ[R] stage R q (n + 1) :=
  LinearMap.lsum R (fun _ : Fin (n + 2) ↦ stage R q (n + 1)) R (Fin.lastCases (motive := fun _ ↦
    stage R q (n + 1) →ₗ[R] stage R q (n + 1)) LinearMap.id fun m ↦ z • LinearMap.mulRight R
      ⟨cosetRep q n m, cosetRep_mem_stage n m⟩) ∘ₗ (cosetEquiv R q (n + 1)).symm.toLinearMap
theorem heckeCondExp_def (z : R) (n : ℕ) : heckeCondExp q z n = LinearMap.lsum R
    (fun _ : Fin (n + 2) ↦ stage R q (n + 1)) R (Fin.lastCases (motive := fun _ ↦ stage R q (n + 1)
      →ₗ[R] stage R q (n + 1)) LinearMap.id fun m ↦ z • LinearMap.mulRight R ⟨cosetRep q n m,
        cosetRep_mem_stage n m⟩) ∘ₗ (cosetEquiv R q (n + 1)).symm.toLinearMap := (rfl)
@[simp, grind =] theorem heckeCondExp_incl (z : R) (n : ℕ) (a : stage R q (n + 1)) :
    heckeCondExp q z n (heckeStageIncl q (n + 1) a) = a := by
  simp [heckeCondExp_def, heckeStageIncl_def, -LinearMap.lsum_apply, LinearMap.lsum_piSingle]
@[simp, grind =] theorem heckeCondExp_incl_mul_lastT_mul_incl (z : R) (n : ℕ)
    (a b : stage R q (n + 1)) : heckeCondExp q z n (heckeStageIncl q (n + 1) a * heckeLastT q n *
      heckeStageIncl q (n + 1) b) = z • (a * b) := by
  rw [incl_mul_lastT_mul_incl_coset_eq, map_sum]
  have hterm (m : Fin (n + 1)) : heckeCondExp q z n (heckeStageIncl q (n + 1) (a * heckeStageIncl
      q n ((cosetEquiv R q n).symm b m)) * ⟨cosetRep q (n + 1) m, cosetRep_mem_stage (n + 1) m⟩) =
      z • (a * (heckeStageIncl q n ((cosetEquiv R q n).symm b m) * ⟨cosetRep q n m,
        cosetRep_mem_stage n m⟩)) := by
    have hc := cosetEquiv_symm_inclusion_mul_cosetRep (R := R) (q := q) m.castSucc
      (a * heckeStageIncl q n ((cosetEquiv R q n).symm b m))
    simp only [Fin.val_castSucc, ← heckeStageIncl_def] at hc
    simp only [heckeCondExp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hc, LinearMap.lsum_piSingle]; simp [mul_assoc]
  simp_rw [hterm, ← Finset.smul_sum, ← Finset.mul_sum]; congr 2
  simp [heckeStageIncl_def, ← cosetEquiv_apply]
theorem heckeStage_disjoint (n : ℕ) :
    Disjoint (heckeStageLeftSubmod R q n) (heckeStageBimoduleSubmod R q n) :=
  disjoint_iff_inf_le.2 fun _ ⟨hxL, hxB⟩ ↦ by
    obtain ⟨a, rfl⟩ := (mem_heckeStageLeftSubmod_iff q).1 hxL
    have hk : heckeStageBimoduleSubmod R q n ≤ LinearMap.ker (heckeCondExp q (0 : R) n) :=
      Submodule.span_le.2 (by rintro _ ⟨⟨_, _⟩, rfl⟩; simp)
    have h0 := LinearMap.mem_ker.1 (hk hxB); rw [heckeCondExp_incl] at h0; simp [h0]
theorem heckeStage_codisjoint (n : ℕ) :
    Codisjoint (heckeStageLeftSubmod R q n) (heckeStageBimoduleSubmod R q n) := by
  refine codisjoint_iff.2 <| eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨c, rfl⟩ := (cosetEquiv R q (n + 1)).surjective x
  rw [cosetEquiv_apply, Fin.sum_univ_castSucc]
  refine Submodule.add_mem _ (Submodule.mem_sup_right <| Submodule.sum_mem _ fun m _ ↦ ?_)
    (Submodule.mem_sup_left ⟨c (Fin.last (n + 1)), by ext; simp [heckeStageIncl_def]⟩)
  rw [← heckeStageIncl_def, show (⟨cosetRep q (n + 1) m.castSucc, cosetRep_mem_stage (n + 1)
      m.castSucc⟩ : stage R q (n + 2)) = heckeLastT q n * heckeStageIncl q (n + 1) ⟨cosetRep q n
      m, cosetRep_mem_stage n m⟩ from by ext; simp [heckeStageIncl_def, heckeLastT_def,
    cosetRep_succ (Nat.lt_succ_iff.1 m.2)], ← mul_assoc]
  exact incl_mul_lastT_mul_incl_mem_heckeStageBimoduleSubmod q n _ _
/-- **Jones–Coset direct-sum decomposition**:
$H_{n+2}(q) = H_{n+1}(q) \oplus H_{n+1}(q) T_n H_{n+1}(q)$. -/
theorem heckeStage_isCompl (n : ℕ) : IsCompl (heckeStageLeftSubmod R q n)
    (heckeStageBimoduleSubmod R q n) := ⟨heckeStage_disjoint q n, heckeStage_codisjoint q n⟩
private lemma heckeStage_linearMap_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : stage R q (n + 2) →ₗ[R] M}
    (hL : ∀ a, f (heckeStageIncl q (n + 1) a) = g (heckeStageIncl q (n + 1) a))
    (hB : ∀ a b, f (heckeStageIncl q (n + 1) a * heckeLastT q n * heckeStageIncl q (n + 1) b) =
      g (heckeStageIncl q (n + 1) a * heckeLastT q n * heckeStageIncl q (n + 1) b))
    (x : stage R q (n + 2)) : f x = g x := LinearMap.congr_fun (stage_linearMap_ext hL hB) x
theorem heckeCondExp_incl_mul (z : R) (n : ℕ) (a : stage R q (n + 1)) (x : stage R q (n + 2)) :
    heckeCondExp q z n (heckeStageIncl q (n + 1) a * x) = a * heckeCondExp q z n x :=
  heckeStage_linearMap_ext q (f := heckeCondExp q z n ∘ₗ LinearMap.mulLeft R
    (heckeStageIncl q (n + 1) a)) (g := LinearMap.mulLeft R a ∘ₗ heckeCondExp q z n)
    (fun _ ↦ by simp [← map_mul]) (fun c d ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
      rw [← map_mul, heckeCondExp_incl_mul_lastT_mul_incl, heckeCondExp_incl_mul_lastT_mul_incl,
        mul_smul_comm, mul_assoc]) x
theorem heckeCondExp_mul_incl (z : R) (n : ℕ) (x : stage R q (n + 2)) (b : stage R q (n + 1)) :
    heckeCondExp q z n (x * heckeStageIncl q (n + 1) b) = heckeCondExp q z n x * b :=
  heckeStage_linearMap_ext q (f := heckeCondExp q z n ∘ₗ LinearMap.mulRight R
    (heckeStageIncl q (n + 1) b)) (g := LinearMap.mulRight R b ∘ₗ heckeCondExp q z n)
    (fun _ ↦ by simp [← map_mul]) (fun c d ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]
      rw [← map_mul, ← mul_assoc, heckeCondExp_incl_mul_lastT_mul_incl,
        ← mul_assoc (heckeStageIncl q (n + 1) c), heckeCondExp_incl_mul_lastT_mul_incl,
        smul_mul_assoc, mul_assoc]) x
@[simp] theorem ocneanuTrace_heckeCondExp (z : R) (n : ℕ) (x : stage R q (n + 2)) :
    ocneanuTrace R q z (heckeCondExp q z n x : InfiniteTypeAHeckeAlgebra R q) =
      ocneanuTrace R q z (x : InfiniteTypeAHeckeAlgebra R q) := heckeStage_linearMap_ext q
  (f := ocneanuTrace R q z ∘ₗ (stage R q (n + 1)).val.toLinearMap ∘ₗ heckeCondExp q z n)
  (g := ocneanuTrace R q z ∘ₗ (stage R q (n + 2)).val.toLinearMap) (fun _ ↦ by simp) (fun a b ↦ by
    have hτ := isMarkovTrace_ocneanuTrace (R := R) (q := q) z
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      heckeCondExp_incl_mul_lastT_mul_incl, map_smul, smul_eq_mul, Subalgebra.coe_mul,
      coe_heckeStageIncl, coe_heckeLastT]
    rw [hτ.map_mul_T_mul a.2 b.2, hτ.map_mul_comm (a : InfiniteTypeAHeckeAlgebra R q) b]) x
end StageCondExp
/-- **Markov trace on the finite type-A Hecke tower**. -/
@[ext] structure IsMarkovTraceTower (R : Type*) [CommRing R] (q : Rˣ) (z : R)
    (φ : ∀ n : ℕ, TypeAHeckeAlgebra R q n →ₗ[R] R) : Prop where
  map_zero_one : φ 0 1 = 1
  map_strandIncl : ∀ n (x : TypeAHeckeAlgebra R q n),
    φ (n + 1) (TypeAHeckeAlgebra.strandIncl R q n x) = φ n x
  map_mul_comm : ∀ n (x y : TypeAHeckeAlgebra R q n), φ n (x * y) = φ n (y * x)
  map_markov : ∀ n (x : TypeAHeckeAlgebra R q (n + 1)), φ (n + 2) (TypeAHeckeAlgebra.strandIncl R
    q (n + 1) x * TypeAHeckeAlgebra.T q (Fin.last n)) = z * φ (n + 1) x
/-- Canonical restriction of the Ocneanu trace to the finite type-A Hecke algebra `H_n(q)`. -/
def finiteOcneanuTrace (R : Type*) [CommRing R] (q : Rˣ) (z : R) (n : ℕ) :
    TypeAHeckeAlgebra R q n →ₗ[R] R :=
  ocneanuTrace R q z ∘ₗ (TypeAHeckeAlgebra.toInfinite R q n).toLinearMap
section TowerAPI
variable {R : Type*} [CommRing R] (q : Rˣ)
theorem isMarkovTraceTower_iff (z : R) (φ : ∀ n : ℕ, TypeAHeckeAlgebra R q n →ₗ[R] R) :
    IsMarkovTraceTower R q z φ ↔ φ 0 1 = 1 ∧ (∀ n x, φ (n + 1)
      (TypeAHeckeAlgebra.strandIncl R q n x) = φ n x) ∧ (∀ n x y, φ n (x * y) = φ n (y * x)) ∧
        (∀ n x, φ (n + 2) (TypeAHeckeAlgebra.strandIncl R q (n + 1) x *
          TypeAHeckeAlgebra.T q (Fin.last n)) = z * φ (n + 1) x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
theorem finiteOcneanuTrace_def (z : R) (n : ℕ) : finiteOcneanuTrace R q z n =
    ocneanuTrace R q z ∘ₗ (TypeAHeckeAlgebra.toInfinite R q n).toLinearMap := (rfl)
@[simp, grind =] theorem finiteOcneanuTrace_apply (z : R) (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    finiteOcneanuTrace R q z n x = ocneanuTrace R q z (TypeAHeckeAlgebra.toInfinite R q n x) := by
  simp [finiteOcneanuTrace_def]
theorem isMarkovTraceTower_finiteOcneanuTrace (z : R) :
    IsMarkovTraceTower R q z (finiteOcneanuTrace R q z) where
  map_zero_one := by simp [ocneanuTrace_one]
  map_strandIncl n x := by simp [TypeAHeckeAlgebra.toInfinite_strandIncl]
  map_mul_comm n x y := by simpa [map_mul] using (isMarkovTrace_ocneanuTrace z).map_mul_comm _ _
  map_markov n x := by
    simpa [TypeAHeckeAlgebra.toInfinite_strandIncl, TypeAHeckeAlgebra.toInfinite_T] using
      (isMarkovTrace_ocneanuTrace z).map_mul_T
        (TypeAHeckeAlgebra.range_toInfinite (R := R) (q := q) (n := n + 1) ▸ ⟨x, rfl⟩)
theorem IsMarkovTraceTower.eq_finiteOcneanuTrace {z : R} {φ : ∀ n : ℕ, TypeAHeckeAlgebra R q n →ₗ[R]
    R} (hφ : IsMarkovTraceTower R q z φ) : φ = finiteOcneanuTrace R q z := funext fun n ↦
  LinearMap.ext fun x ↦ TypeAHeckeAlgebra.eq_ocneanuTrace_toInfinite φ hφ.map_zero_one
    hφ.map_strandIncl hφ.map_mul_comm hφ.map_markov n x
theorem existsUnique_isMarkovTraceTower (z : R) : ∃! φ : ∀ n : ℕ, TypeAHeckeAlgebra R q n →ₗ[R] R,
    IsMarkovTraceTower R q z φ := ⟨finiteOcneanuTrace R q z,
  isMarkovTraceTower_finiteOcneanuTrace q z, fun _ h ↦ h.eq_finiteOcneanuTrace⟩
end TowerAPI
/-- **Main Theorem 1 (Jones–Coset Decomposition & Ocneanu's Unique Markov Trace)**. -/
theorem ocneanuTrace_iwahoriHecke_uniqueMarkov (R : Type*) [CommRing R] (q : Rˣ) (z : R) :
    (∀ n : ℕ, IsCompl (heckeStageLeftSubmod R q n) (heckeStageBimoduleSubmod R q n)) ∧
    (∃! τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R, InfiniteTypeAHeckeAlgebra.IsMarkovTrace z τ) ∧
    (∃! φ : ∀ n : ℕ, TypeAHeckeAlgebra R q n →ₗ[R] R, IsMarkovTraceTower R q z φ) :=
  ⟨heckeStage_isCompl q, existsUnique_isMarkovTrace z, existsUnique_isMarkovTraceTower q z⟩
/-- Positive and negative witnesses for `IsMarkovTrace` and `IsMarkovTraceTower` over `ℤ`. -/
theorem isMarkovTrace_witnesses_int : IsMarkovTrace (1 : ℤ) (ocneanuTrace ℤ (1 : ℤˣ) (1 : ℤ)) ∧
    ¬ IsMarkovTrace (1 : ℤ) (ocneanuTrace ℤ (1 : ℤˣ) (0 : ℤ)) ∧
    IsMarkovTraceTower ℤ (1 : ℤˣ) (1 : ℤ) (finiteOcneanuTrace ℤ (1 : ℤˣ) (1 : ℤ)) ∧
    ¬ IsMarkovTraceTower ℤ (1 : ℤˣ) (1 : ℤ)
      (fun n ↦ (0 : TypeAHeckeAlgebra ℤ (1 : ℤˣ) n →ₗ[ℤ] ℤ)) :=
  ⟨isMarkovTrace_ocneanuTrace 1, fun h ↦ by
    simpa [ocneanuTrace_T] using h.map_mul_T (one_mem (stage ℤ (1 : ℤˣ) 1)),
   isMarkovTraceTower_finiteOcneanuTrace 1 1, fun h ↦ zero_ne_one h.map_zero_one⟩
end OcneanuHeckeTower

/-! ### 2. Two-Variable HOMFLY-PT Polynomial & Alexander–Jones Specializations -/

section HomflyptSpecializations
open TauCeti.MarkovBraid TauCeti.KnotTheory LaurentPolynomial BraidGroup TemperleyLieb

/-- The $(v, z)$-convention unknot factor $(v^{-1} - v) z^{-1}$ in `K[T;T⁻¹][T;T⁻¹]`. -/
def homflyptUnknot (K : Type*) [Field K] : K[T;T⁻¹][T;T⁻¹] := (T (-1) - T 1) * C (T (-1))
theorem homflyptUnknot_def (K : Type*) [Field K] :
    homflyptUnknot K = (T (-1) - T 1) * C (T (-1)) := (rfl)
@[simp, grind =] theorem invert_homflyUnknot (K : Type*) [Field K] :
    LaurentPolynomial.invert (TauCeti.KnotTheory.homflyUnknot K) = homflyptUnknot K := by
  rw [TauCeti.KnotTheory.homflyUnknot_def, homflyptUnknot_def, map_mul, map_sub, invert_T,
    invert_T, invert_C, neg_neg]
theorem homflyptUnknot_ne_zero (K : Type*) [Field K] : homflyptUnknot K ≠ 0 := by
  rw [← invert_homflyUnknot, ne_eq, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact TauCeti.KnotTheory.homflyUnknot_ne_zero K
/-- Two-variable HOMFLY-PT polynomial $P_L(v, z) \in K[z, z^{-1}][v, v^{-1}]$ ($v = a^{-1}$). -/
def homflyptPoly (K : Type*) [Field K] (β : MarkovBraid) : K[T;T⁻¹][T;T⁻¹] :=
  LaurentPolynomial.invert (β.reducedHomfly K)
theorem homflyptPoly_def (K : Type*) [Field K] (β : MarkovBraid) :
    homflyptPoly K β = LaurentPolynomial.invert (β.reducedHomfly K) := (rfl)
@[simp, grind =] theorem invert_homflyptPoly (K : Type*) [Field K] (β : MarkovBraid) :
    LaurentPolynomial.invert (homflyptPoly K β) = β.reducedHomfly K :=
  homflyptPoly_def K β ▸ involutive_invert (β.reducedHomfly K)
theorem reducedHomfly_ne_zero (K : Type*) [Field K] (β : MarkovBraid) : β.reducedHomfly K ≠ 0 := by
  let x : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have h1 := congrFun (eq_of_skein (F := fun γ ↦ homflySpecialization K 1 (γ.reducedHomfly K))
    (G := fun _ ↦ (1 : RatFunc K)) x (RatFunc.X - RatFunc.X⁻¹) 1
    (fun _ _ h ↦ congrArg _ (h.reducedHomfly_eq K)) (fun _ _ _ ↦ rfl) (fun n c i ↦ by
      simpa [x, one_mul, smul_eq_mul, mul_comm _ RatFunc.X, mul_comm _ RatFunc.X⁻¹] using
        congrArg (homflySpecialization K 1) (reducedHomfly_skein K 1 c i)) (fun _ _ _ ↦ by simp [x])
    (fun _ b ↦ by
      rw [reducedHomfly_strandIncl, map_mul, TauCeti.KnotTheory.homflyUnknot_def, map_mul, map_sub,
        homflySpecialization_T, homflySpecialization_T, homflySpecialization_C]
      simp [mul_inv_cancel₀ (transcendental_ratFunc_X_sub_inv K).ne_zero])
    (fun _ _ ↦ by simp) (by rw [reducedHomfly_one, pow_zero, map_one])) β
  exact fun h ↦ by simp [h] at h1
theorem homflyptPoly_ne_zero (K : Type*) [Field K] (β : MarkovBraid) : homflyptPoly K β ≠ 0 :=
  homflyptPoly_def K β ▸
    (AlgEquiv.injective _).ne_iff' (map_zero _) |>.2 (reducedHomfly_ne_zero K β)
theorem homflyptPoly_markovEquiv (K : Type*) [Field K] {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    homflyptPoly K β = homflyptPoly K γ := by simp [homflyptPoly_def, h.reducedHomfly_eq K]
@[simp] theorem homflyptPoly_one (K : Type*) [Field K] (n : ℕ) :
    homflyptPoly K ⟨n, 1⟩ = homflyptUnknot K ^ n := by
  rw [homflyptPoly_def, reducedHomfly_one, map_pow, invert_homflyUnknot]
@[simp, grind =] theorem homflyptPoly_one_strand (K : Type*) [Field K] (b : BraidGroup 1) :
    homflyptPoly K ⟨0, b⟩ = 1 := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, homflyptPoly_one, pow_zero]
@[simp] theorem homflyptPoly_strandIncl (K : Type*) [Field K] {n : ℕ} (b : BraidGroup (n + 1)) :
    homflyptPoly K ⟨n + 1, BraidGroup.strandIncl b⟩ = homflyptUnknot K * homflyptPoly K ⟨n, b⟩ := by
  rw [homflyptPoly_def, reducedHomfly_strandIncl, map_mul, invert_homflyUnknot, ← homflyptPoly_def]
theorem homflyptPoly_skein (K : Type*) [Field K] {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T (-1) * homflyptPoly K ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ - T 1 * homflyptPoly K
      ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * homflyptPoly K ⟨n, b * c⟩ := by
  simpa only [map_sub, map_mul, invert_T, invert_C, neg_neg, ← homflyptPoly_def] using
    congrArg (LaurentPolynomial.invert (R := K[T;T⁻¹])) (reducedHomfly_skein K b c i)
theorem eq_homflyptPoly_of_skein (K : Type*) [Field K] {F : MarkovBraid → K[T;T⁻¹][T;T⁻¹]}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ) (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T (-1) * F ⟨n, sigma (n := n + 1) i * c⟩ - T 1 * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        C (T 1) * F ⟨n, c⟩) (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ =
      homflyptUnknot K * F ⟨n, b⟩) (h₁ : F ⟨0, 1⟩ = 1) : F = homflyptPoly K :=
  eq_of_skein (genericUnit K[T;T⁻¹])⁻¹ (C (T 1)) (homflyptUnknot K) hF
    (fun _ _ h ↦ homflyptPoly_markovEquiv K h)
    (fun n c i ↦ by simpa [genericUnit_inv, genericUnit_val] using hFs n c i)
    (fun n c i ↦ by simpa [genericUnit_inv, genericUnit_val] using homflyptPoly_skein K 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using homflyptPoly_strandIncl K b)
    (h₁.trans (homflyptPoly_one_strand K 1).symm)
@[simp] theorem homflyptPoly_trefoil (K : Type*) [Field K] :
    homflyptPoly K ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = T 2 * C (T 2) + 2 * T 2 - T 4 := by
  rw [homflyptPoly_def, reducedHomfly_sigma_pow_three]
  simp only [map_sub, map_add, map_mul, map_ofNat, invert_T, invert_C]; rfl
private lemma eval₂_invert {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : Bˣ)
    (p : A[T;T⁻¹]) : eval₂ f x (LaurentPolynomial.invert p) = eval₂ f x⁻¹ p := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, hp, hq] | C_mul_T _ _ => simp
/-- **Ocneanu-trace realization of `homflyptPoly`** over any commutative ring `R`. -/
theorem eval₂_homflyptPoly_eq_heckeTrace_ocneanuTrace {K R : Type*} [Field K] [CommRing R]
    (φ : K →+* R) (β : MarkovBraid) (q u v w : Rˣ) (hu : (u : R) = (q : R) - ↑q⁻¹)
    (hw : (w : R) = (↑v⁻¹ : R) - (v : R)) : eval₂ (eval₂ φ u) v (homflyptPoly K β) =
      β.heckeTrace (InfiniteTypeAHeckeAlgebra.ocneanuTrace R q ((u : R) * ↑w⁻¹ * ↑v⁻¹))
        ((w : R) * ↑u⁻¹) v := by
  let τ := InfiniteTypeAHeckeAlgebra.ocneanuTrace R q ((u : R) * ↑w⁻¹ * ↑v⁻¹)
  have hτ := InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace (R := R) (q := q)
    ((u : R) * ↑w⁻¹ * ↑v⁻¹)
  refine congrFun (eq_of_skein (F := fun γ ↦ eval₂ (eval₂ φ u) v (homflyptPoly K γ))
    (G := fun γ ↦ γ.heckeTrace τ ((w : R) * ↑u⁻¹) v) v⁻¹ (u : R) ((w : R) * ↑u⁻¹)
    (fun _ _ h ↦ congrArg _ (homflyptPoly_markovEquiv K h)) (fun _ _ h ↦ h.heckeTrace_eq hτ _ _
      (by linear_combination (w : R) * (v : R) * ↑w⁻¹ * ↑v⁻¹ * u.inv_mul + (v : R) * ↑v⁻¹ *
        w.mul_inv + v.mul_inv) (by rw [← hu]; linear_combination (↑v⁻¹ * ↑v⁻¹ : R) * w.mul_inv +
        ((w : R) * ↑w⁻¹ * ↑v⁻¹ * ↑v⁻¹ - (w : R) * ↑v⁻¹) * u.mul_inv - ↑v⁻¹ * hw + v.mul_inv))
    (fun n c i ↦ by
      have hs := congrArg (eval₂ (eval₂ φ u) v) (homflyptPoly_skein K 1 c i)
      simp only [map_sub, map_mul, eval₂_T, eval₂_C, zpow_neg_one, zpow_one, one_mul,
        smul_eq_mul] at hs ⊢; simpa [smul_eq_mul] using hs)
    (fun n c i ↦ by simpa [one_mul, ← hu, smul_eq_mul, inv_inv] using
      heckeTrace_skein (τ := τ) ((w : R) * ↑u⁻¹) v 1 c i)
    (fun _ b ↦ by simp [homflyptPoly_strandIncl, homflyptUnknot_def, hw])
    (fun _ b ↦ by simpa using LinearMap.heckeTrace_strandIncl τ ((w : R) * ↑u⁻¹) v b)
    (by rw [homflyptPoly_one_strand, map_one, heckeTrace_one_strand hτ.map_one])) β
/-- **Alexander–Conway specialization** ($v = 1$). -/
theorem homflyptPoly_eval₂_conwayPolynomial {K R : Type*} [Field K] [CommRing R] (φ : K →+* R)
    (β : MarkovBraid) (z : Rˣ) : eval₂ (eval₂ φ z) 1 (homflyptPoly K β) =
      Polynomial.eval₂ (Int.castRingHom R) (z : R) β.conwayPolynomial :=
  let e : K[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ φ z) 1
  congrFun (eq_of_skein (R := R) (M := R) (F := fun γ ↦ e (homflyptPoly K γ))
    (G := fun γ ↦ Polynomial.eval₂ (Int.castRingHom R) (z : R) γ.conwayPolynomial) 1 (z : R) 0
    (fun _ _ h ↦ congrArg e (homflyptPoly_markovEquiv K h))
    (fun _ _ h ↦ congrArg _ h.conwayPolynomial_eq)
    (fun n c i ↦ by simpa [e, one_mul, smul_eq_mul] using congrArg e (homflyptPoly_skein K 1 c i))
    (fun n c i ↦ by simpa [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, one_mul]
      using congrArg (Polynomial.eval₂ (Int.castRingHom R) (z : R)) (conwayPolynomial_skein 1 c i))
    (fun _ b ↦ by simp [homflyptPoly_strandIncl, e, homflyptUnknot_def])
    (fun _ b ↦ by simp [conwayPolynomial_strandIncl]) (by simp [e, conwayPolynomial_one])) β
/-- **Normalized Burau specialization** ($v = 1, z = s^{-1} - s$). -/
theorem homflyptPoly_eval₂_normalizedBurauAlexander {K R : Type*} [Field K] [CommRing R]
    (φ : K →+* R) (β : MarkovBraid) (s z : Rˣ) (hz : (z : R) = ((s⁻¹ : Rˣ) : R) - (s : R)) :
    eval₂ (eval₂ φ z) 1 (homflyptPoly K β) = β.normalizedBurauAlexander s := by
  rw [homflyptPoly_eval₂_conwayPolynomial, hz, normalizedBurauAlexander_eq_eval₂_conwayPolynomial]
/-- **Writhe-normalized Jones trace specialization** ($v = A^{-4}, z = A^{-2} - A^2$). -/
theorem homflyptPoly_eval₂_jonesTrace {K R : Type*} [Field K] [CommRing R] (φ : K →+* R)
    (β : MarkovBraid) (A u : Rˣ) (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) :
    jonesDelta A * eval₂ (eval₂ φ u) (A ^ (-4 : ℤ)) (homflyptPoly K β) = β.jonesTrace A := by
  rw [homflyptPoly_def, eval₂_invert, show (A ^ (-4 : ℤ))⁻¹ = A ^ 4 by group]
  exact β.jonesDelta_mul_eval₂_reducedHomfly_jones φ A u hu
/-- **Braid-word closure Jones specialization** ($v = A^{-4}, z = A^{-2} - A^2$). -/
theorem homflyptPoly_eval₂_braidWord_jonesPolynomial {K R : Type*} [Field K] [CommRing R]
    (φ : K →+* R) {n : ℕ} (w : BraidWord (n + 1)) (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) :
    eval₂ (eval₂ φ u) (A ^ (-4 : ℤ)) (homflyptPoly K ⟨n, w.toBraid⟩) =
      eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) w.closure.jonesPolynomial := by
  rw [homflyptPoly_def, eval₂_invert, show (A ^ (-4 : ℤ))⁻¹ = A ^ 4 by group]
  exact BraidWord.eval₂_reducedHomfly_toBraid φ A u hu w
/-- **Main Theorem 2 (Alexander–Conway & Jones Specializations of HOMFLY-PT)**. -/
theorem homflyptPoly_specializes_alexanderJones {K R : Type*} [Field K] [CommRing R]
    (φ : K →+* R) (β : MarkovBraid) :
    (∀ (z : Rˣ), eval₂ (eval₂ φ z) 1 (homflyptPoly K β) =
      Polynomial.eval₂ (Int.castRingHom R) (z : R) β.conwayPolynomial) ∧
    (∀ (s z : Rˣ), (z : R) = ((s⁻¹ : Rˣ) : R) - (s : R) →
      eval₂ (eval₂ φ z) 1 (homflyptPoly K β) = β.normalizedBurauAlexander s) ∧
    (∀ (A u : Rˣ), (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2 →
      jonesDelta A * eval₂ (eval₂ φ u) (A ^ (-4 : ℤ)) (homflyptPoly K β) = β.jonesTrace A) ∧
    (∀ {n : ℕ} (w : BraidWord (n + 1)) (A u : Rˣ), β = ⟨n, w.toBraid⟩ →
      (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2 → eval₂ (eval₂ φ u) (A ^ (-4 : ℤ))
        (homflyptPoly K β) = eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) w.closure.jonesPolynomial) :=
  ⟨homflyptPoly_eval₂_conwayPolynomial φ β, homflyptPoly_eval₂_normalizedBurauAlexander φ β,
   homflyptPoly_eval₂_jonesTrace φ β, fun w A u hβ hu ↦ hβ ▸
     homflyptPoly_eval₂_braidWord_jonesPolynomial φ w A u hu⟩
end HomflyptSpecializations

/-! ### 3. Franks–Williams–Morton Braid-Index Lower Bound -/

section FranksWilliamsMorton
open TauCeti.MarkovBraid TauCeti.KnotTheory LaurentPolynomial BraidGroup
open scoped MonoidAlgebra

/-- Algebraic crossing writhe (exponent sum) of an Artin braid. -/
def knotWrithe {n : ℕ} (b : BraidGroup n) : ℤ := Multiplicative.toAdd (ArtinGroup.exponentSum _ b)
theorem knotWrithe_def {n : ℕ} (b : BraidGroup n) :
    knotWrithe b = Multiplicative.toAdd (ArtinGroup.exponentSum _ b) := (rfl)
@[simp, grind =] theorem knotWrithe_one (n : ℕ) : knotWrithe (1 : BraidGroup n) = 0 := by
  simp [knotWrithe_def]
@[simp, grind =] theorem knotWrithe_mul {n : ℕ} (a b : BraidGroup n) :
    knotWrithe (a * b) = knotWrithe a + knotWrithe b := by simp [knotWrithe_def]
@[simp, grind =] theorem knotWrithe_inv {n : ℕ} (b : BraidGroup n) :
    knotWrithe b⁻¹ = -knotWrithe b := by simp [knotWrithe_def]
@[simp, grind =] theorem knotWrithe_sigma {n : ℕ} (i : Fin (n - 1)) :
    knotWrithe (sigma i) = 1 := by simp [knotWrithe_def, BraidGroup.exponentSum_sigma]
@[simp, grind =] theorem knotWrithe_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    knotWrithe (BraidGroup.strandIncl b) = knotWrithe b :=
  congrArg Multiplicative.toAdd (BraidGroup.exponentSum_strandIncl b)
/-- Strand count `β.predStrands + 1` of a Markov braid. -/
def knotStrands (β : MarkovBraid) : ℕ := β.predStrands + 1
theorem knotStrands_def (β : MarkovBraid) : knotStrands β = β.predStrands + 1 := (rfl)
theorem knotStrands_pos (β : MarkovBraid) : 0 < knotStrands β := Nat.succ_pos _
/-- Bennequin's algebraic self-linking number `knotWrithe β.braid - knotStrands β`. -/
def knotSelfLinking (β : MarkovBraid) : ℤ := knotWrithe β.braid - knotStrands β
theorem knotSelfLinking_def (β : MarkovBraid) :
    knotSelfLinking β = knotWrithe β.braid - knotStrands β := (rfl)
/-- Minimum braid index across the Markov equivalence class of `β`. -/
def knotBraidIndex (β : MarkovBraid) : ℕ :=
  sInf (knotStrands '' {γ : MarkovBraid | MarkovEquiv β γ})
theorem knotBraidIndex_def (β : MarkovBraid) :
    knotBraidIndex β = sInf (knotStrands '' {γ : MarkovBraid | MarkovEquiv β γ}) := (rfl)
theorem knotBraidIndex_le {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    knotBraidIndex β ≤ knotStrands γ := Nat.sInf_le ⟨γ, h, rfl⟩
theorem exists_markovEquiv_knotStrands_eq_knotBraidIndex (β : MarkovBraid) :
    ∃ γ : MarkovBraid, MarkovEquiv β γ ∧ knotStrands γ = knotBraidIndex β := Nat.sInf_mem
  (⟨_, β, MarkovEquiv.refl β, rfl⟩ : (knotStrands '' {γ : MarkovBraid | MarkovEquiv β γ}).Nonempty)
theorem knotBraidIndex_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    knotBraidIndex β = knotBraidIndex γ := congrArg sInf <| Set.ext fun _ ↦ by
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨δ, hδ, r⟩ ↦ ⟨δ, h.symm.trans hδ, r⟩, fun ⟨δ, hδ, r⟩ ↦ ⟨δ, h.trans hδ, r⟩⟩
theorem support_coeff_homflyptPoly_nonempty (K : Type*) [Field K] (β : MarkovBraid) :
    (homflyptPoly K β).coeff.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 ↦
  homflyptPoly_ne_zero K β <| LaurentPolynomial.ext fun k ↦ by
    change (homflyptPoly K β).coeff k = 0; rw [← Finsupp.notMem_support_iff, h0]; simp
/-- Minimum $v$-exponent $\deg_{v,\min} P_\beta(v, z)$ of `homflyptPoly K β`. -/
def homflyptMinExpV (K : Type*) [Field K] (β : MarkovBraid) : ℤ :=
  (homflyptPoly K β).coeff.support.min' (support_coeff_homflyptPoly_nonempty K β)
theorem homflyptMinExpV_def (K : Type*) [Field K] (β : MarkovBraid) : homflyptMinExpV K β =
    (homflyptPoly K β).coeff.support.min' (support_coeff_homflyptPoly_nonempty K β) := (rfl)
/-- Maximum $v$-exponent $\deg_{v,\max} P_\beta(v, z)$ of `homflyptPoly K β`. -/
def homflyptMaxExpV (K : Type*) [Field K] (β : MarkovBraid) : ℤ :=
  (homflyptPoly K β).coeff.support.max' (support_coeff_homflyptPoly_nonempty K β)
theorem homflyptMaxExpV_def (K : Type*) [Field K] (β : MarkovBraid) : homflyptMaxExpV K β =
    (homflyptPoly K β).coeff.support.max' (support_coeff_homflyptPoly_nonempty K β) := (rfl)
/-- The $v$-span $\mathrm{span}_v P_\beta = \deg_{v,\max} P_\beta - \deg_{v,\min} P_\beta$. -/
def homflyptSpanV (K : Type*) [Field K] (β : MarkovBraid) : ℕ :=
  (homflyptMaxExpV K β - homflyptMinExpV K β).toNat
theorem homflyptSpanV_def (K : Type*) [Field K] (β : MarkovBraid) :
    homflyptSpanV K β = (homflyptMaxExpV K β - homflyptMinExpV K β).toNat := (rfl)
theorem homflyptMinExpV_le_homflyptMaxExpV (K : Type*) [Field K] (β : MarkovBraid) :
    homflyptMinExpV K β ≤ homflyptMaxExpV K β := Finset.min'_le _ _ (Finset.max'_mem _ _)
theorem natCast_homflyptSpanV (K : Type*) [Field K] (β : MarkovBraid) :
    (homflyptSpanV K β : ℤ) = homflyptMaxExpV K β - homflyptMinExpV K β := by
  simp [homflyptSpanV_def, homflyptMinExpV_le_homflyptMaxExpV K β]
theorem homflyptSpanV_markovEquiv (K : Type*) [Field K] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : homflyptMinExpV K β = homflyptMinExpV K γ ∧
      homflyptMaxExpV K β = homflyptMaxExpV K γ ∧ homflyptSpanV K β = homflyptSpanV K γ := by
  simp [homflyptMinExpV_def, homflyptMaxExpV_def, homflyptSpanV_def, homflyptPoly_markovEquiv K h]
@[simp, grind =] theorem coeff_homflyptPoly (K : Type*) [Field K] (β : MarkovBraid) (k : ℤ) :
    (homflyptPoly K β).coeff k = (β.reducedHomfly K).coeff (-k) := by simp [homflyptPoly_def]
private def mortonBand (K : Type*) [Field K] (m : ℕ) : Submodule (LaurentPolynomial K)
    (K[T;T⁻¹][T;T⁻¹]) where
  carrier := {P | ∀ k : ℤ, P.coeff k ≠ 0 → -(m : ℤ) ≤ k ∧ k ≤ m}; zero_mem' := by simp
  add_mem' {P Q} hP hQ k hk := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hk
    by_cases hPk : P.coeff k = 0; exacts [hQ k (by simpa [hPk] using hk), hP k hPk]
  smul_mem' _ {P} hP k hk := hP k (right_ne_zero_of_mul (by rwa [smul_eq_C_mul, coeff_C_mul] at hk))
private lemma T_shift_mem_mortonBand {K : Type*} [Field K] {m : ℕ} {P : K[T;T⁻¹][T;T⁻¹]}
    (hP : P ∈ mortonBand K m) {j : ℤ} (hj : j = 1 ∨ j = -1) : T j * P ∈ mortonBand K (m + 1) :=
  fun k hk ↦ by rw [coeff_T_mul] at hk; have := hP (k - j) hk; rcases hj with rfl | rfl <;> omega
private lemma T_writhe_mul_reducedHomfly_mem_mortonBand (K : Type*) [Field K] : ∀ (n : ℕ)
    (b : BraidGroup (n + 1)), T (knotWrithe b) * (⟨n, b⟩ : MarkovBraid).reducedHomfly K ∈
      mortonBand K n
  | 0, b, k, hk => by
    rw [BraidGroup.eq_one_of_le_one le_rfl b, knotWrithe_one, T_zero, one_mul, reducedHomfly_one,
      pow_zero, ← T_zero, T_apply] at hk; split_ifs at hk <;> [omega; exact absurd rfl hk]
  | m + 1, b, k, hk => by
    let f (g : BraidGroup (m + 2)) := T (knotWrithe g) * (⟨m + 1, g⟩ : MarkovBraid).reducedHomfly K
    let Φ := Finsupp.linearCombination K[T;T⁻¹] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv _).toLinearMap
    have hΦ (g r) : Φ (MonoidAlgebra.single g r) = r • f g := by
      simp [Φ, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    have ih := T_writhe_mul_reducedHomfly_mem_mortonBand K m
    have hle : BraidGroup.strandSpan K[T;T⁻¹] m ⊔ BraidGroup.heckeSkein K[T;T⁻¹] (T 1) (m + 2) ≤
        (mortonBand K (m + 1)).comap Φ := sup_le ((BraidGroup.strandSpan_le_iff _).2 ⟨fun d ↦ by
      simp only [Submodule.mem_comap, hΦ, one_smul, f, knotWrithe_strandIncl,
        reducedHomfly_strandIncl, TauCeti.KnotTheory.homflyUnknot_def]
      convert Submodule.smul_mem _ (T (-1) : K[T;T⁻¹]) (sub_mem (T_shift_mem_mortonBand (ih d)
        (.inl rfl)) (T_shift_mem_mortonBand (ih d) (.inr rfl))) using 1; rw [smul_eq_C_mul]; ring,
      fun d e ↦ by
        simp only [Submodule.mem_comap, hΦ, one_smul, f]
        rw [(MarkovEquiv.trans (by simpa [mul_assoc] using (IsMarkovMove.conj (strandIncl (e * d) *
          sigma (n := m + 2) (Fin.last m)) (strandIncl e)⁻¹).markovEquiv)
          (IsMarkovMove.stabilize (e * d)).markovEquiv).reducedHomfly_eq K, show knotWrithe
          (strandIncl d * sigma (Fin.last m) * strandIncl e) = 1 + knotWrithe (e * d) by
          simp; ring, T_add, mul_assoc]; exact T_shift_mem_mortonBand (ih (e * d)) (.inl rfl)⟩)
      ((BraidGroup.heckeSkein_le_iff _ _).2 fun g h i ↦ by
        simp only [Submodule.mem_comap, BraidGroup.heckeRelator_def, map_sub, hΦ, one_smul,
          smul_eq_C_mul, f]
        rw [show knotWrithe (g * sigma i * h) = knotWrithe (g * h) + 1 by simp; ring, show
          knotWrithe (g * (sigma i)⁻¹ * h) = knotWrithe (g * h) + (-1) by simp; ring, T_add, T_add]
        convert zero_mem (mortonBand K (m + 1))
        linear_combination congrArg (T (knotWrithe (g * h)) * ·) (reducedHomfly_skein K g h i))
    rw [BraidGroup.strandSpan_sup_heckeSkein_eq_top] at hle
    have hm := hle (Submodule.mem_top : MonoidAlgebra.single b (1 : K[T;T⁻¹]) ∈ ⊤)
    rw [Submodule.mem_comap, hΦ, one_smul] at hm; exact hm k hk
/-- Morton's writhe-strand bounds on minimum and maximum $v$-exponents of `homflyptPoly K β`. -/
theorem homflyptExpV_writhe_bounds (K : Type*) [Field K] (β : MarkovBraid) :
    -(knotStrands β : ℤ) + 1 ≤ homflyptMinExpV K β - knotWrithe β.braid ∧
      homflyptMaxExpV K β - knotWrithe β.braid ≤ (knotStrands β : ℤ) - 1 :=
  have bound {m : ℤ} (hm : m ∈ (homflyptPoly K β).coeff.support) : -(knotStrands β : ℤ) + 1 ≤
      m - knotWrithe β.braid ∧ m - knotWrithe β.braid ≤ (knotStrands β : ℤ) - 1 := by
    rw [Finsupp.mem_support_iff, coeff_homflyptPoly] at hm
    have := T_writhe_mul_reducedHomfly_mem_mortonBand K β.predStrands β.braid
      (knotWrithe β.braid - m) (by rwa [coeff_T_mul, sub_sub_cancel_left])
    rw [knotStrands_def]; omega
  ⟨(bound (Finset.min'_mem _ _)).1, (bound (Finset.max'_mem _ _)).2⟩
theorem selfLinking_le_homflyptMinExpV_sub_one (K : Type*) [Field K] (β : MarkovBraid) :
    knotSelfLinking β ≤ homflyptMinExpV K β - 1 := by
  have := (homflyptExpV_writhe_bounds K β).1; rw [knotSelfLinking_def]; omega
@[simp] theorem homflyptSpanV_trefoil (K : Type*) [Field K] :
    homflyptSpanV K ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 2 := by
  let p := homflyptPoly K ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩
  have hcoeff (k) : p.coeff k = (if 2 = k then T 2 + 2 else 0) - (if 4 = k then 1 else 0) := by
    rw [show p = C (T 2 + 2 : K[T;T⁻¹]) * T 2 - T 4 by
      dsimp [p]; rw [homflyptPoly_trefoil, map_add, map_ofNat]; ring,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul, T_apply, T_apply]
    split_ifs <;> ring
  have hb (k : ℤ) (hk : k ∈ p.coeff.support) : 2 ≤ k ∧ k ≤ 4 := by
    rw [Finsupp.mem_support_iff, hcoeff] at hk; by_contra hn
    simp [show 2 ≠ k from fun _ ↦ hn (by omega), show 4 ≠ k from fun _ ↦ hn (by omega)] at hk
  rw [homflyptSpanV_def, homflyptMaxExpV_def, homflyptMinExpV_def, le_antisymm (Finset.max'_le _ _ _
    fun k hk ↦ (hb k hk).2) (Finset.le_max' _ _ (Finsupp.mem_support_iff.2 (by simp [hcoeff 4]))),
    le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 fun h ↦ by
      simpa [hcoeff 2, T_apply] using congrArg (fun q : K[T;T⁻¹] ↦ q.coeff 2) h))
    (Finset.le_min' _ _ _ fun k hk ↦ (hb k hk).1)]; norm_num
private lemma spanV_add_two_le (K : Type*) [Field K] (β : MarkovBraid) :
    homflyptSpanV K β + 2 ≤ 2 * knotBraidIndex β := by
  obtain ⟨γ, hγ, hst⟩ := exists_markovEquiv_knotStrands_eq_knotBraidIndex β
  have hsp := (homflyptSpanV_markovEquiv K hγ).2.2; have hb := homflyptExpV_writhe_bounds K γ
  have hle : (homflyptSpanV K γ : ℤ) + 2 ≤ 2 * (knotStrands γ : ℤ) := by
    rw [natCast_homflyptSpanV]; omega
  rw [← hsp, hst] at hle; exact_mod_cast hle
theorem knotBraidIndex_trefoil : knotBraidIndex ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 2 := by
  have h1 := knotBraidIndex_le (MarkovEquiv.refl ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩)
  have h2 := spanV_add_two_le ℚ ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩
  simp only [knotStrands_def] at h1; rw [homflyptSpanV_trefoil] at h2; omega
/-- **Main Theorem 3 (Franks–Williams–Morton Braid-Index Lower Bound)**. -/
theorem franksWilliamsMorton_braidIndex_lowerBound (K : Type*) [Field K] (β : MarkovBraid) :
    (((homflyptSpanV K β : ℚ) / 2 + 1) ≤ (knotBraidIndex β : ℚ)) ∧
    (homflyptSpanV K β + 2 ≤ 2 * knotBraidIndex β) ∧
    (-(knotStrands β : ℤ) + 1 ≤ homflyptMinExpV K β - knotWrithe β.braid) ∧
    (knotSelfLinking β ≤ homflyptMinExpV K β - 1) ∧
    (homflyptSpanV K ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 2 ∧
      knotBraidIndex ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 2) := by
  have hnat := spanV_add_two_le K β
  have hq : (homflyptSpanV K β : ℚ) + 2 ≤ 2 * (knotBraidIndex β : ℚ) := by exact_mod_cast hnat
  exact ⟨by linarith, hnat, (homflyptExpV_writhe_bounds K β).1,
    selfLinking_le_homflyptMinExpV_sub_one K β, ⟨homflyptSpanV_trefoil K, knotBraidIndex_trefoil⟩⟩
/-- Negative witness: `homflyptPoly` distinguishes the right-handed trefoil from the unknot. -/
theorem not_markovEquiv_trefoil_unknot_via_homflypt :
    ¬ MarkovEquiv ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ ⟨0, 1⟩ := fun h ↦ by
  have h1 := (homflyptSpanV_markovEquiv ℚ h).2.2
  have h2 := spanV_add_two_le ℚ ⟨0, 1⟩; have h3 := knotBraidIndex_le (MarkovEquiv.refl ⟨0, 1⟩)
  rw [homflyptSpanV_trefoil] at h1; simp only [knotStrands_def] at h3; omega
end FranksWilliamsMorton

/-! ### 4. Kauffman Bracket Skein Algebra of the Annulus & Chebyshev Basis -/

section AnnularKauffmanSkein
open TauCeti.TemperleyLieb

section TemperleyLiebEmbeddings
variable {R : Type*} [CommSemiring R] {δ : R}

/-- Canonical `R`-algebra equivalence `TemperleyLieb R δ m ≃ₐ[R] TemperleyLieb R δ n` (`m = n`). -/
def tlCongr {m n : ℕ} (h : m = n) : TemperleyLieb R δ m ≃ₐ[R] TemperleyLieb R δ n :=
  AlgEquiv.ofAlgHom (lift (fun i : Fin (m - 1) ↦ e δ ⟨i.1, by omega⟩) (fun _ ↦ e_mul_self _)
      (fun hi ↦ e_mul_e_mul_e (by simpa using hi)) (fun hi ↦ (commute_e (by simpa using hi)).eq))
    (lift (fun i : Fin (n - 1) ↦ e δ ⟨i.1, by omega⟩) (fun _ ↦ e_mul_self _)
      (fun hi ↦ e_mul_e_mul_e (by simpa using hi)) (fun hi ↦ (commute_e (by simpa using hi)).eq))
    (hom_ext fun i ↦ by simp) (hom_ext fun i ↦ by simp)
@[simp, grind =] theorem tlCongr_e {m n : ℕ} (h : m = n) (i : Fin (m - 1)) :
    tlCongr h (e δ i : TemperleyLieb R δ m) = e δ ⟨i.1, by omega⟩ := lift_e _ _ _ _ i
@[simp, grind =] theorem tlCongr_rfl (m : ℕ) (x : TemperleyLieb R δ m) : tlCongr (rfl : m = m) x =
    x := DFunLike.congr_fun (hom_ext fun i ↦ tlCongr_e rfl i : (tlCongr (R := R) (δ := δ)
  rfl).toAlgHom = AlgHom.id R _) x
/-- Inner-strand `R`-algebra inclusion `TemperleyLieb R δ a →ₐ[R] TemperleyLieb R δ (a + b)`. -/
def tlLeftIncl (a b : ℕ) : TemperleyLieb R δ a →ₐ[R] TemperleyLieb R δ (a + b) :=
  lift (fun i : Fin (a - 1) ↦ e δ ⟨i.1, by omega⟩) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simpa using h)) (fun h ↦ (commute_e (by simpa using h)).eq)
theorem tlLeftIncl_def (a b : ℕ) : tlLeftIncl (R := R) (δ := δ) a b = lift
    (fun i : Fin (a - 1) ↦ e δ ⟨i.1, by omega⟩) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simpa using h)) (fun h ↦ (commute_e (by simpa using h)).eq) := (rfl)
@[simp, grind =] theorem tlLeftIncl_e (a b : ℕ) (i : Fin (a - 1)) :
    tlLeftIncl a b (e δ i : TemperleyLieb R δ a) = e δ ⟨i.1, by omega⟩ := lift_e _ _ _ _ i
@[simp] theorem tlLeftIncl_zero_right (a : ℕ) (x : TemperleyLieb R δ a) : tlLeftIncl a 0 x = x :=
  DFunLike.congr_fun (hom_ext fun i ↦ by
    rw [tlLeftIncl_e]; exact congrArg (e δ) (Fin.ext rfl) : tlLeftIncl a 0 = AlgHom.id R _) x
@[simp] theorem tlLeftIncl_one_right (n : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    tlLeftIncl (n + 1) 1 x = strandIncl x := DFunLike.congr_fun (hom_ext fun i ↦ by
  rw [tlLeftIncl_e, strandIncl_e]; exact congrArg (e δ) (Fin.ext rfl) :
  tlLeftIncl (R := R) (δ := δ) (n + 1) 1 = strandIncl) x
/-- Outer-strand `R`-algebra inclusion `TemperleyLieb R δ b →ₐ[R] TemperleyLieb R δ (a + b)`. -/
def tlRightIncl (a b : ℕ) : TemperleyLieb R δ b →ₐ[R] TemperleyLieb R δ (a + b) :=
  lift (fun j : Fin (b - 1) ↦ e δ ⟨a + j.1, by omega⟩) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simp; omega)) (fun h ↦ (commute_e (by simp; omega)).eq)
theorem tlRightIncl_def (a b : ℕ) : tlRightIncl (R := R) (δ := δ) a b = lift
    (fun j : Fin (b - 1) ↦ e δ ⟨a + j.1, by omega⟩) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simp; omega)) (fun h ↦ (commute_e (by simp; omega)).eq) := (rfl)
@[simp, grind =] theorem tlRightIncl_e (a b : ℕ) (j : Fin (b - 1)) :
    tlRightIncl a b (e δ j : TemperleyLieb R δ b) = e δ ⟨a + j.1, by omega⟩ := lift_e _ _ _ _ j
@[simp] theorem tlRightIncl_zero_left (b : ℕ) (y : TemperleyLieb R δ b) :
    tlRightIncl 0 b y = tlCongr (Nat.zero_add b).symm y := DFunLike.congr_fun
  (hom_ext fun j ↦ by simp : tlRightIncl (R := R) (δ := δ) 0 b = (tlCongr _).toAlgHom) y
private lemma mem_adjoin_e {n : ℕ} {S : Type*} [Semiring S] [Algebra R S]
    (f : TemperleyLieb R δ n →ₐ[R] S) (x) : f x ∈ Algebra.adjoin R (Set.range (f ∘ e δ)) := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_e, Algebra.map_top]; exact ⟨x, rfl⟩
theorem commute_tlLeftIncl_tlRightIncl (a b : ℕ) (x : TemperleyLieb R δ a)
    (y : TemperleyLieb R δ b) : Commute (tlLeftIncl a b x) (tlRightIncl a b y) := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (mem_adjoin_e _ x)
    fun _ ⟨i, hi⟩ ↦ ?_).symm
  subst hi; refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (mem_adjoin_e _ y)
    fun _ ⟨j, hj⟩ ↦ ?_).symm
  subst hj; simpa using commute_e (R := R) (δ := δ) (n := a + b) (i := ⟨i.1, by omega⟩)
    (j := ⟨a + j.1, by omega⟩) (Or.inl (by simp; omega))
/-- Inserting `k` straight blank strands at radial gap `a` between `u` and `v`. -/
def tlGapInsert (a k b : ℕ) (u : TemperleyLieb R δ a) (v : TemperleyLieb R δ b) :
    TemperleyLieb R δ (a + k + b) :=
  tlLeftIncl (a + k) b (tlLeftIncl a k u) * tlRightIncl (a + k) b v
theorem tlGapInsert_def (a k b : ℕ) (u : TemperleyLieb R δ a) (v : TemperleyLieb R δ b) :
    tlGapInsert a k b u v = tlLeftIncl (a + k) b (tlLeftIncl a k u) * tlRightIncl (a + k) b v :=
  (rfl)
private lemma tlCongr_hom {k m n : ℕ} (h : m = n)
    (f : TemperleyLieb R δ k →ₐ[R] TemperleyLieb R δ m)
    (g : TemperleyLieb R δ k →ₐ[R] TemperleyLieb R δ n)
    (hfg : ∀ i : Fin (k - 1), tlCongr h (f (e δ i)) = g (e δ i)) (x) : tlCongr h (f x) = g x :=
  DFunLike.congr_fun (hom_ext hfg : (tlCongr h).toAlgHom.comp f = g) x
private lemma tlCongr_tlBlock_left {a c a' d : ℕ} (ha : a + c = a') (h : a + (c + d) = a' + d)
    (x : TemperleyLieb R δ a) (u : TemperleyLieb R δ c) (v : TemperleyLieb R δ d) : tlCongr h
      (tlLeftIncl a (c + d) x * tlRightIncl a (c + d) (tlLeftIncl c d u * tlRightIncl c d v)) =
    tlLeftIncl a' d (tlCongr ha (tlLeftIncl a c x * tlRightIncl a c u)) * tlRightIncl a' d v := by
  subst ha; simp only [map_mul, tlCongr_rfl, mul_assoc]; exact congrArg₂ (· * ·)
    (tlCongr_hom h _ ((tlLeftIncl _ d).comp (tlLeftIncl a c)) (by simp) x) (congrArg₂ (· * ·)
      (tlCongr_hom h ((tlRightIncl _ _).comp _) ((tlLeftIncl _ d).comp _) (by simp) u)
      (tlCongr_hom h ((tlRightIncl _ _).comp _) _ (by simp [Nat.add_assoc]) v))
private lemma tlCongr_tlBlock_right {a c b : ℕ} (h : a + c + b = a + (c + b))
    (u : TemperleyLieb R δ a) (v : TemperleyLieb R δ c) (z : TemperleyLieb R δ b) :
    tlCongr h (tlLeftIncl (a + c) b (tlLeftIncl a c u * tlRightIncl a c v) *
        tlRightIncl (a + c) b z) =
      tlLeftIncl a (c + b) u * tlRightIncl a (c + b) (tlLeftIncl c b v * tlRightIncl c b z) := by
  simp only [map_mul, mul_assoc]; exact congrArg₂ (· * ·) (tlCongr_hom h ((tlLeftIncl _ b).comp _)
    (tlLeftIncl a _) (by simp) u) (congrArg₂ (· * ·) (tlCongr_hom h ((tlLeftIncl _ b).comp _)
    ((tlRightIncl a _).comp _) (by simp) v) (tlCongr_hom h (tlRightIncl _ b)
    ((tlRightIncl a _).comp _) (by simp [Nat.add_assoc]) z))
end TemperleyLiebEmbeddings

section AnnulusSkeinQuotient
open scoped DirectSum
/-- Pre-skein direct sum `⨁ n : ℕ, TemperleyLieb R (jonesDelta A) n`. -/
abbrev AnnulusPreSkein (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  ⨁ n : ℕ, TemperleyLieb R (jonesDelta A) n
section
variable (R : Type*) [CommRing R] (A : Rˣ)
/-- Annular Kauffman bracket skein relations on `AnnulusPreSkein R A`:
cyclic isotopy, radial contractible-loop removal, and radial S-bend isotopy. -/
def annulusSkeinRelSubmod : Submodule R (AnnulusPreSkein R A) :=
  let TL (n : ℕ) := TemperleyLieb R (jonesDelta A) n; let ι := DirectSum.lof R ℕ (fun m ↦ TL m)
  Submodule.span R ((Set.range fun p : Σ n : ℕ, TL n × TL n ↦ ι p.1 (p.2.1 * p.2.2) - ι p.1
    (p.2.2 * p.2.1)) ∪ (Set.range fun p : Σ a b : ℕ, TL a × TL b ↦ ι (p.1 + 2 + p.2.1)
    (tlGapInsert p.1 2 p.2.1 p.2.2.1 p.2.2.2 * e (n := p.1 + 2 + p.2.1) (jonesDelta A) ⟨p.1, by
    omega⟩) - jonesDelta A • ι (p.1 + p.2.1) (tlLeftIncl p.1 p.2.1 p.2.2.1 * tlRightIncl p.1 p.2.1
    p.2.2.2)) ∪ (Set.range fun p : (a : ℕ) × (b : ℕ) × TL (a + 1) × TL b ↦ ι (p.1 + 1 + 2 + p.2.1)
    (tlGapInsert (p.1 + 1) 2 p.2.1 p.2.2.1 p.2.2.2 * (e (n := p.1 + 1 + 2 + p.2.1) (jonesDelta A)
    ⟨p.1, by omega⟩ * e (n := p.1 + 1 + 2 + p.2.1) (jonesDelta A) ⟨p.1 + 1, by omega⟩)) - ι (p.1 +
    1 + p.2.1) (tlLeftIncl (p.1 + 1) p.2.1 p.2.2.1 * tlRightIncl (p.1 + 1) p.2.1 p.2.2.2)))
theorem annulusSkeinRelSubmod_def : annulusSkeinRelSubmod R A =
    let TL (n : ℕ) := TemperleyLieb R (jonesDelta A) n; let ι := DirectSum.lof R ℕ (fun m ↦ TL m)
    Submodule.span R ((Set.range fun p : Σ n : ℕ, TL n × TL n ↦ ι p.1 (p.2.1 * p.2.2) - ι p.1
      (p.2.2 * p.2.1)) ∪ (Set.range fun p : Σ a b : ℕ, TL a × TL b ↦ ι (p.1 + 2 + p.2.1)
      (tlGapInsert p.1 2 p.2.1 p.2.2.1 p.2.2.2 * e (n := p.1 + 2 + p.2.1) (jonesDelta A) ⟨p.1, by
      omega⟩) - jonesDelta A • ι (p.1 + p.2.1) (tlLeftIncl p.1 p.2.1 p.2.2.1 * tlRightIncl p.1
      p.2.1 p.2.2.2)) ∪ (Set.range fun p : (a : ℕ) × (b : ℕ) × TL (a + 1) × TL b ↦ ι (p.1 + 1 + 2
      + p.2.1) (tlGapInsert (p.1 + 1) 2 p.2.1 p.2.2.1 p.2.2.2 * (e (n := p.1 + 1 + 2 + p.2.1)
      (jonesDelta A) ⟨p.1, by omega⟩ * e (n := p.1 + 1 + 2 + p.2.1) (jonesDelta A) ⟨p.1 + 1, by
      omega⟩)) - ι (p.1 + 1 + p.2.1) (tlLeftIncl (p.1 + 1) p.2.1 p.2.2.1 * tlRightIncl (p.1 + 1)
      p.2.1 p.2.2.2))) := (rfl)
end
/-- **The Kauffman bracket skein module/algebra of the annulus** `KBSM(S¹ × I)`. -/
@[ext] structure AnnulusSkein (R : Type*) [CommRing R] (A : Rˣ) : Type _ where
  /-- Underlying quotient class in `AnnulusPreSkein R A ⧸ annulusSkeinRelSubmod R A`. -/
  toQuotient : AnnulusPreSkein R A ⧸ annulusSkeinRelSubmod R A
end AnnulusSkeinQuotient
open LaurentPolynomial
variable (R : Type*) [CommRing R] (A : Rˣ)
section AnnularClosureAndMultiplication
open scoped DirectSum
namespace AnnulusSkein
instance instZero : Zero (AnnulusSkein R A) := ⟨⟨0⟩⟩
instance instAdd : Add (AnnulusSkein R A) := ⟨fun x y ↦ ⟨x.toQuotient + y.toQuotient⟩⟩
instance instNeg : Neg (AnnulusSkein R A) := ⟨fun x ↦ ⟨-x.toQuotient⟩⟩
instance instSub : Sub (AnnulusSkein R A) := ⟨fun x y ↦ ⟨x.toQuotient - y.toQuotient⟩⟩
instance instSMul {S : Type*} [SMul S (AnnulusPreSkein R A ⧸ annulusSkeinRelSubmod R A)] :
    SMul S (AnnulusSkein R A) := ⟨fun s x ↦ ⟨s • x.toQuotient⟩⟩
instance instAddCommGroup : AddCommGroup (AnnulusSkein R A) :=
  Function.Injective.addCommGroup toQuotient (fun _ _ ↦ AnnulusSkein.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module R (AnnulusSkein R A) := Function.Injective.module R
  ⟨⟨toQuotient, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ AnnulusSkein.ext) (fun _ _ ↦ rfl)
end AnnulusSkein
/-- **Annular diagram closure** `TemperleyLieb R (jonesDelta A) n →ₗ[R] AnnulusSkein R A`. -/
def annularClosure (n : ℕ) : TemperleyLieb R (jonesDelta A) n →ₗ[R] AnnulusSkein R A where
  toFun x := ⟨(annulusSkeinRelSubmod R A).mkQ (DirectSum.lof R ℕ _ n x)⟩
  map_add' _ _ := AnnulusSkein.ext (by change _ = _ + _; rw [map_add, map_add])
  map_smul' _ _ := AnnulusSkein.ext (by change _ = _ • _; simp)
theorem annularClosure_def (n : ℕ) (x : TemperleyLieb R (jonesDelta A) n) :
    (annularClosure R A n x).toQuotient = (annulusSkeinRelSubmod R A).mkQ
      (DirectSum.lof R ℕ (fun m ↦ TemperleyLieb R (jonesDelta A) m) n x) := (rfl)
/-- The **single annular core loop** $z \in \mathrm{KBSM}(S^1 \times I)$. -/
def annularCore : AnnulusSkein R A := annularClosure R A 1 1
theorem annularCore_def : annularCore R A = annularClosure R A 1 1 := (rfl)
private lemma annularClosure_eq_of_sub_mem {x y : AnnulusPreSkein R A}
    (h : x - y ∈ annulusSkeinRelSubmod R A) : (⟨(annulusSkeinRelSubmod R A).mkQ x⟩ :
      AnnulusSkein R A) = ⟨(annulusSkeinRelSubmod R A).mkQ y⟩ := sub_eq_zero.mp <| AnnulusSkein.ext
  (by change _ - _ = 0; rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).2 h)
theorem annularClosure_mul_comm (n : ℕ) (x y : TemperleyLieb R (jonesDelta A) n) :
    annularClosure R A n (x * y) = annularClosure R A n (y * x) := annularClosure_eq_of_sub_mem R A
  (annulusSkeinRelSubmod_def R A ▸ Submodule.subset_span (Or.inl (Or.inl ⟨⟨n, x, y⟩, rfl⟩)))
theorem annularClosure_loop (a b : ℕ) (u : TemperleyLieb R (jonesDelta A) a)
    (v : TemperleyLieb R (jonesDelta A) b) :
    annularClosure R A (a + 2 + b) (tlGapInsert a 2 b u v * e (jonesDelta A) ⟨a, by omega⟩) =
      jonesDelta A • annularClosure R A (a + b) (tlLeftIncl a b u * tlRightIncl a b v) :=
  (annularClosure_eq_of_sub_mem R A (annulusSkeinRelSubmod_def R A ▸ Submodule.subset_span
    (Or.inl (Or.inr ⟨⟨a, b, u, v⟩, rfl⟩)))).trans (AnnulusSkein.ext (map_smul _ _ _))
theorem annularClosure_sBend (a b : ℕ) (u : TemperleyLieb R (jonesDelta A) (a + 1))
    (v : TemperleyLieb R (jonesDelta A) b) :
    annularClosure R A (a + 1 + 2 + b) (tlGapInsert (a + 1) 2 b u v *
        (e (jonesDelta A) ⟨a, by omega⟩ * e (jonesDelta A) ⟨a + 1, by omega⟩)) =
      annularClosure R A (a + 1 + b) (tlLeftIncl (a + 1) b u * tlRightIncl (a + 1) b v) :=
  annularClosure_eq_of_sub_mem R A
    (annulusSkeinRelSubmod_def R A ▸ Submodule.subset_span (Or.inr ⟨⟨a, b, u, v⟩, rfl⟩))
private lemma annularClosure_tlCongr {m n : ℕ} (h : m = n) (x : TemperleyLieb R (jonesDelta A) m) :
    annularClosure R A n (tlCongr h x) = annularClosure R A m x := by subst h; simp
variable {R A} in
/-- Universal `R`-linear lift out of `AnnulusSkein R A`. -/
def annularLiftLinear {M : Type*} [AddCommGroup M] [Module R M]
    (f : ∀ n : ℕ, TemperleyLieb R (jonesDelta A) n →ₗ[R] M)
    (hcomm : ∀ n (x y : TemperleyLieb R (jonesDelta A) n), f n (x * y) = f n (y * x))
    (hloop : ∀ a b (u : TemperleyLieb R (jonesDelta A) a) (v : TemperleyLieb R (jonesDelta A) b),
      f (a + 2 + b) (tlGapInsert a 2 b u v * e (jonesDelta A) ⟨a, by omega⟩) =
        jonesDelta A • f (a + b) (tlLeftIncl a b u * tlRightIncl a b v))
    (hsBend : ∀ a b (u : TemperleyLieb R (jonesDelta A) (a + 1)) (v : TemperleyLieb R (jonesDelta A)
      b), f (a + 1 + 2 + b) (tlGapInsert (a + 1) 2 b u v * (e (jonesDelta A) ⟨a, by omega⟩ *
      e (jonesDelta A) ⟨a + 1, by omega⟩)) = f (a + 1 + b) (tlLeftIncl (a + 1) b u * tlRightIncl
      (a + 1) b v)) : AnnulusSkein R A →ₗ[R] M where
  toFun x := (annulusSkeinRelSubmod R A).liftQ (DirectSum.toModule R ℕ M f) (by
    rw [annulusSkeinRelSubmod_def, Submodule.span_le]
    rintro _ ((⟨⟨n, u, v⟩, rfl⟩ | ⟨⟨a, b, u, v⟩, rfl⟩) | ⟨⟨a, b, u, v⟩, rfl⟩) <;>
      simp [LinearMap.mem_ker, hcomm, hloop, hsBend]) x.toQuotient
  map_add' _ _ := (map_add _ _ _); map_smul' _ _ := (map_smul _ _ _)
variable {R A} in
@[simp, grind =] theorem annularLiftLinear_annularClosure {M : Type*} [AddCommGroup M]
    [Module R M] (f : ∀ n : ℕ, TemperleyLieb R (jonesDelta A) n →ₗ[R] M) (hcomm hloop hsBend)
    (n : ℕ) (x : TemperleyLieb R (jonesDelta A) n) :
    annularLiftLinear f hcomm hloop hsBend (annularClosure R A n x) = f n x := by
  simp [annularLiftLinear, annularClosure]
variable {R A} in
theorem annulusSkein_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {g₁ g₂ : AnnulusSkein R A →ₗ[R] M} (h : ∀ n (x : TemperleyLieb R (jonesDelta A) n),
      g₁ (annularClosure R A n x) = g₂ (annularClosure R A n x)) : g₁ = g₂ := by
  let mk : AnnulusPreSkein R A →ₗ[R] AnnulusSkein R A := ⟨⟨fun v ↦ ⟨(annulusSkeinRelSubmod R A).mkQ
    v⟩, fun _ _ ↦ AnnulusSkein.ext (map_add _ _ _)⟩, fun _ _ ↦ AnnulusSkein.ext (map_smul _ _ _)⟩
  have hpre : g₁.comp mk = g₂.comp mk := DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun y ↦
    by simpa [mk, annularClosure] using h n y
  ext x; rcases x with ⟨q⟩; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact LinearMap.congr_fun hpre v
private lemma tlLeftIncl_mul_tlRightIncl_gapInsert {a k c d a' : ℕ} (ha : a + c = a')
    (h : a + (c + k + d) = a' + k + d) (x : TemperleyLieb R (jonesDelta A) a)
    (u : TemperleyLieb R (jonesDelta A) c) (v : TemperleyLieb R (jonesDelta A) d) :
    tlCongr h (tlLeftIncl a (c + k + d) x * tlRightIncl a (c + k + d) (tlGapInsert c k d u v)) =
      tlGapInsert a' k d (tlCongr ha (tlLeftIncl a c x * tlRightIncl a c u)) v := by
  rw [tlGapInsert_def, ← mul_one (tlLeftIncl c k u), ← map_one (tlRightIncl c k),
    tlCongr_tlBlock_left (by omega : a + (c + k) = a' + k) h, tlCongr_tlBlock_left ha (by omega)]
  simp [tlGapInsert_def]
private lemma tlGapInsert_mul_tlRightIncl {a k c b : ℕ} (h : a + k + c + b = a + k + (c + b))
    (u : TemperleyLieb R (jonesDelta A) a) (v : TemperleyLieb R (jonesDelta A) c)
    (z : TemperleyLieb R (jonesDelta A) b) :
    tlCongr h (tlLeftIncl (a + k + c) b (tlGapInsert a k c u v) * tlRightIncl (a + k + c) b z) =
      tlGapInsert a k (c + b) u (tlLeftIncl c b v * tlRightIncl c b z) := by
  rw [tlGapInsert_def, tlCongr_tlBlock_right h]; rfl
/-- Left radial juxtaposition operator on `AnnulusSkein R A` by a diagram `x`. -/
def annularMulLeft (a : ℕ) (x : TemperleyLieb R (jonesDelta A) a) :
    AnnulusSkein R A →ₗ[R] AnnulusSkein R A :=
  annularLiftLinear (fun b ↦ annularClosure R A (a + b) ∘ₗ
      LinearMap.mulLeft R (tlLeftIncl a b x) ∘ₗ (tlRightIncl a b).toLinearMap) (fun n u v ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, map_mul]
    rw [← mul_assoc, annularClosure_mul_comm, ← mul_assoc,
      ← (commute_tlLeftIncl_tlRightIncl a n x v).eq, mul_assoc]) (fun c d u v ↦ by
    have h1 : a + (c + 2 + d) = a + c + 2 + d := by omega
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
    rw [← annularClosure_tlCongr R A h1, ← annularClosure_tlCongr R A (by omega : a + (c + d) =
      a + c + d), map_mul (tlRightIncl _ _), ← mul_assoc, map_mul (tlCongr h1),
      tlLeftIncl_mul_tlRightIncl_gapInsert R A rfl h1, tlRightIncl_e, tlCongr_e,
      tlCongr_tlBlock_left rfl (by omega), tlCongr_rfl]
    exact annularClosure_loop R A (a + c) d (tlLeftIncl a c x * tlRightIncl a c u) v)
    (fun c d u v ↦ by
    have ha : a + (c + 1) = a + c + 1 := by omega
    have h1 : a + (c + 1 + 2 + d) = a + c + 1 + 2 + d := by omega
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
    rw [← annularClosure_tlCongr R A h1, ← annularClosure_tlCongr R A (by omega : a + (c + 1 + d) =
      a + c + 1 + d), map_mul (tlRightIncl _ _), map_mul (tlRightIncl _ _), ← mul_assoc,
      ← mul_assoc, map_mul (tlCongr h1), map_mul (tlCongr h1), tlLeftIncl_mul_tlRightIncl_gapInsert
      R A ha h1, tlRightIncl_e, tlCongr_e, tlRightIncl_e, tlCongr_e, mul_assoc, tlCongr_tlBlock_left
      ha]
    exact annularClosure_sBend R A (a + c) d (tlCongr ha (tlLeftIncl a _ x * tlRightIncl a _ u)) v)
@[simp] theorem annularMulLeft_annularClosure (a b : ℕ) (x : TemperleyLieb R (jonesDelta A) a)
    (y : TemperleyLieb R (jonesDelta A) b) : annularMulLeft R A a x (annularClosure R A b y) =
      annularClosure R A (a + b) (tlLeftIncl a b x * tlRightIncl a b y) :=
  annularLiftLinear_annularClosure _ _ _ _ b y
/-- Bilinear radial juxtaposition multiplication on `AnnulusSkein R A`. -/
def annularMul : AnnulusSkein R A →ₗ[R] AnnulusSkein R A →ₗ[R] AnnulusSkein R A :=
  annularLiftLinear (fun a ↦ ⟨⟨annularMulLeft R A a, fun _ _ ↦ annulusSkein_linearMap_ext fun _ _
    ↦ by simp [map_add, add_mul]⟩, fun _ _ ↦ annulusSkein_linearMap_ext fun _ _ ↦ by
    simp [map_smul]⟩) (fun n u v ↦ annulusSkein_linearMap_ext fun b z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, annularMulLeft_annularClosure, map_mul]
    have h1 := (commute_tlLeftIncl_tlRightIncl n b v z).eq
    rw [mul_assoc (tlLeftIncl n b u), h1, ← mul_assoc, annularClosure_mul_comm, mul_assoc
      (tlLeftIncl n b v), (commute_tlLeftIncl_tlRightIncl n b u z).eq, ← mul_assoc, h1, mul_assoc,
      annularClosure_mul_comm]) (fun a c u v ↦ annulusSkein_linearMap_ext fun b z ↦ by
    have h1 : a + 2 + c + b = a + 2 + (c + b) := by omega
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, annularMulLeft_annularClosure]
    rw [← annularClosure_tlCongr R A h1, ← annularClosure_tlCongr R A (by omega : a + c + b =
      a + (c + b)), map_mul (tlLeftIncl (a + 2 + c) b), mul_assoc, (commute_tlLeftIncl_tlRightIncl
      (a + 2 + c) b _ z).eq, ← mul_assoc, map_mul (tlCongr h1), tlGapInsert_mul_tlRightIncl R A h1,
      tlCongr_tlBlock_right]
    simpa using annularClosure_loop R A a (c + b) u (tlLeftIncl c b v * tlRightIncl c b z))
    (fun a c u v ↦ annulusSkein_linearMap_ext fun b z ↦ by
      have h1 : a + 1 + 2 + c + b = a + 1 + 2 + (c + b) := by omega
      have hc := (commute_tlLeftIncl_tlRightIncl (a + 1 + 2 + c) b (e (jonesDelta A) ⟨a, by omega⟩)
        z).mul_left (commute_tlLeftIncl_tlRightIncl _ b (e (jonesDelta A) ⟨a + 1, by omega⟩) z)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, annularMulLeft_annularClosure]
      rw [← annularClosure_tlCongr R A h1, ← annularClosure_tlCongr R A (by omega : a + 1 + c + b =
        a + 1 + (c + b)), map_mul (tlLeftIncl (a + 1 + 2 + c) b), map_mul (tlLeftIncl _ b),
        mul_assoc (tlLeftIncl _ _ (tlGapInsert _ 2 c u v)), hc.eq, ← mul_assoc,
        map_mul (tlCongr h1), tlGapInsert_mul_tlRightIncl R A h1, map_mul (tlCongr h1),
        tlCongr_tlBlock_right]
      simpa using annularClosure_sBend R A a (c + b) u (tlLeftIncl c b v * tlRightIncl c b z))
theorem annularMul_annularClosure (a b : ℕ) (x : TemperleyLieb R (jonesDelta A) a)
    (y : TemperleyLieb R (jonesDelta A) b) :
    annularMul R A (annularClosure R A a x) (annularClosure R A b y) =
      annularClosure R A (a + b) (tlLeftIncl a b x * tlRightIncl a b y) := by simp [annularMul]
theorem annularMul_one_left (x : AnnulusSkein R A) : annularMul R A (annularClosure R A 0 1) x =
    x := LinearMap.congr_fun (annulusSkein_linearMap_ext (g₁ := annularMul R A (annularClosure R A 0
  1)) (g₂ := .id) fun _ _ ↦ by
  simp [annularMul_annularClosure, annularClosure_tlCongr R A (Nat.zero_add _).symm]) x
theorem annularMul_one_right (x : AnnulusSkein R A) : annularMul R A x (annularClosure R A 0 1) =
    x := LinearMap.congr_fun (annulusSkein_linearMap_ext (g₁ := (annularMul R A).flip
  (annularClosure R A 0 1)) (g₂ := .id) fun _ _ ↦ by simp [annularMul_annularClosure]) x
theorem annularMul_assoc (x y z : AnnulusSkein R A) :
    annularMul R A (annularMul R A x y) z = annularMul R A x (annularMul R A y z) :=
  LinearMap.congr_fun (annulusSkein_linearMap_ext (g₁ := (annularMul R A).flip z ∘ₗ
    (annularMul R A).flip y) (g₂ := (annularMul R A).flip (annularMul R A y z)) fun a u ↦
    LinearMap.congr_fun (annulusSkein_linearMap_ext (g₁ := (annularMul R A).flip z ∘ₗ annularMul
      R A (annularClosure R A a u)) (g₂ := annularMul R A (annularClosure R A a u) ∘ₗ
      (annularMul R A).flip z) fun b v ↦ LinearMap.congr_fun (annulusSkein_linearMap_ext
      (g₁ := annularMul R A (annularMul R A (annularClosure R A a u) (annularClosure R A b v)))
      (g₂ := annularMul R A (annularClosure R A a u) ∘ₗ annularMul R A (annularClosure R A b v))
      fun c w ↦ by simp only [LinearMap.comp_apply, annularMul_annularClosure]; rw [←
        annularClosure_tlCongr R A (Nat.add_assoc a b c), tlCongr_tlBlock_right]) z) y) x
namespace AnnulusSkein
instance instOne : One (AnnulusSkein R A) := ⟨annularClosure R A 0 1⟩
instance instMul : Mul (AnnulusSkein R A) := ⟨fun x y ↦ annularMul R A x y⟩
theorem one_def : (1 : AnnulusSkein R A) = annularClosure R A 0 1 := rfl
theorem mul_def (x y : AnnulusSkein R A) : x * y = annularMul R A x y := rfl
instance instRing : Ring (AnnulusSkein R A) := { (inferInstance : AddCommGroup _) with
  mul := (· * ·), one := 1, zero_mul := fun x ↦ by change annularMul R A 0 x = 0; simp,
  mul_zero := fun x ↦ map_zero _, one_mul := annularMul_one_left R A,
  mul_one := annularMul_one_right R A, mul_assoc := annularMul_assoc R A,
  left_distrib := fun a b c ↦ map_add _ b c, right_distrib := fun _ _ _ ↦ by simp [mul_def] }
instance instAlgebra : Algebra R (AnnulusSkein R A) := Algebra.ofModule
  (fun _ _ _ ↦ by change annularMul R A (_ • _) _ = _; simp [mul_def]) fun _ _ _ ↦ map_smul _ _ _
@[simp, grind =] theorem algebraMap_eq_smul_one (r : R) :
    algebraMap R (AnnulusSkein R A) r = r • (1 : AnnulusSkein R A) :=
  Algebra.algebraMap_eq_smul_one r
end AnnulusSkein
@[simp] theorem annularClosure_zero_one : annularClosure R A 0 1 = 1 := rfl
@[simp, grind =] theorem annularClosure_tlBlock (a b : ℕ) (x : TemperleyLieb R (jonesDelta A) a)
    (y : TemperleyLieb R (jonesDelta A) b) : annularClosure R A a x * annularClosure R A b y =
      annularClosure R A (a + b) (tlLeftIncl a b x * tlRightIncl a b y) :=
  annularMul_annularClosure R A a b x y
@[simp, grind =] theorem annularClosure_strandIncl (n : ℕ)
    (x : TemperleyLieb R (jonesDelta A) (n + 1)) : annularClosure R A (n + 2) (strandIncl x) =
      annularClosure R A (n + 1) x * annularCore R A := by
  rw [annularCore_def, annularClosure_tlBlock, tlLeftIncl_one_right, map_one, mul_one]
/-- Annular closure of a braid `b : BraidGroup n` via the Jones representation. -/
def annularBraidClosure {n : ℕ} (b : BraidGroup n) : AnnulusSkein R A :=
  annularClosure R A n (jones n A b : TemperleyLieb R (jonesDelta A) n)
theorem annularBraidClosure_def {n : ℕ} (b : BraidGroup n) : annularBraidClosure R A b =
    annularClosure R A n (jones n A b : TemperleyLieb R (jonesDelta A) n) := (rfl)
@[simp] theorem annularBraidClosure_one : ∀ n : ℕ,
    annularBraidClosure R A (1 : BraidGroup n) = annularCore R A ^ n
  | 0 => by simp [annularBraidClosure_def] | 1 => by simp [annularBraidClosure_def, annularCore_def]
  | n + 2 => by
    have ih := annularBraidClosure_one (n + 1)
    rw [annularBraidClosure_def, map_one, Units.val_one] at ih ⊢
    rw [pow_succ, ← ih, ← annularClosure_strandIncl, map_one (strandIncl (δ := jonesDelta A))]
@[simp] private lemma annularClosure_two_e :
    annularClosure R A 2 (e (jonesDelta A) 0) = jonesDelta A • 1 := by
  simpa [tlGapInsert_def] using annularClosure_loop R A 0 0 1 1
private lemma annularClosure_one_eq (n : ℕ) : annularClosure R A n 1 = annularCore R A ^ n := by
  simpa [annularBraidClosure_def] using annularBraidClosure_one R A n
theorem annularBraidClosure_conj {n : ℕ} (b c : BraidGroup n) :
    annularBraidClosure R A (c * b * c⁻¹) = annularBraidClosure R A b := by
  simp only [annularBraidClosure_def, map_mul, map_inv, Units.val_mul]
  rw [annularClosure_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
theorem annularBraidClosure_skein {n : ℕ} (u v : BraidGroup n) (i : Fin (n - 1)) :
    annularBraidClosure R A (u * BraidGroup.sigma i * v) = (A : R) • annularBraidClosure R A (u * v)
      + ((A⁻¹ : Rˣ) : R) • annularClosure R A n ((jones n A u : TemperleyLieb R (jonesDelta A) n)
        * e (jonesDelta A) i * (jones n A v : TemperleyLieb R (jonesDelta A) n)) := by
  simp only [annularBraidClosure_def, map_mul, Units.val_mul, jones_sigma, jonesUnit_val,
    crossing_def, mul_add, add_mul, map_add, map_smul, mul_smul_comm, smul_mul_assoc, one_mul,
    mul_assoc]
end AnnularClosureAndMultiplication

/-! ### 4b. Spin-Weighted Annular Trace, Polynomial Isomorphism & Chebyshev Basis -/

section AnnularSpinTrace
open scoped Kronecker
private def annSpinVal : Bool → R[T;T⁻¹] | true => T 1 | false => T (-1)
private lemma annSpinVal_mul_anti {b c : Bool} (h : b ≠ c) :
    annSpinVal R b * annSpinVal R c = 1 := by
  cases b <;> cases c <;>
    first | exact absurd rfl h | (simp only [annSpinVal]; rw [← T_add]; norm_num)
private def annSpinWeight {n : ℕ} (s : Fin n → Bool) : R[T;T⁻¹] := ∏ i, annSpinVal R (s i)
private lemma annSpinWeight_snoc {m : ℕ} (s : Fin m → Bool) (b : Bool) : annSpinWeight R
    (Fin.snoc s b : Fin (m + 1) → Bool) = annSpinWeight R s * annSpinVal R b := by
  simp [annSpinWeight, Fin.prod_univ_castSucc]
private def annSpinMat (n : ℕ) :
    TemperleyLieb R (jonesDelta A) n →ₐ[R] Matrix (Fin n → Bool) (Fin n → Bool) R[T;T⁻¹] where
  toFun x := (spinRep (A ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq A) x).map C
  map_one' := (by ext; simp [Matrix.one_apply]); map_zero' := (by ext; simp)
  map_mul' _ _ := (by simp only [map_mul, Matrix.map_mul]); map_add' _ _ := (by ext; simp)
  commutes' _ := (by ext; simp only [Matrix.map_apply, AlgHom.commutes,
    Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]; split_ifs <;> simp)
@[simp] private lemma annSpinMat_apply (n : ℕ) (x : TemperleyLieb R (jonesDelta A) n) :
    annSpinMat R A n x = (spinRep (A ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq A) x).map C := rfl
private def annSpinTraceFun (n : ℕ) : TemperleyLieb R (jonesDelta A) n →ₗ[R] R[T;T⁻¹] where
  toFun x := Matrix.trace (Matrix.diagonal (annSpinWeight R) * annSpinMat R A n x)
  map_add' _ _ := (by rw [map_add, Matrix.mul_add, Matrix.trace_add])
  map_smul' _ _ := (by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply])
@[simp] private lemma annSpinTraceFun_apply (n : ℕ) (x : TemperleyLieb R (jonesDelta A) n) :
    annSpinTraceFun R A n x =
      Matrix.trace (Matrix.diagonal (annSpinWeight R) * annSpinMat R A n x) := rfl
private lemma annSpinTraceFun_mul_comm (n : ℕ) (x y : TemperleyLieb R (jonesDelta A) n) :
    annSpinTraceFun R A n (x * y) = annSpinTraceFun R A n (y * x) := by
  have hcomm : Commute (Matrix.diagonal (annSpinWeight R)) (annSpinMat R A n y) := by
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (mem_adjoin_e _ y) ?_
    rintro _ ⟨i, rfl⟩; refine Matrix.ext fun s t ↦ ?_
    simp only [Function.comp_apply, annSpinMat_apply, spinRep_e, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.map_apply, spinGenerator_apply]
    split_ifs with h
    · by_cases hs : s ⟨i.1, by omega⟩ = s ⟨i.1 + 1, by omega⟩; · simp [hs]
      by_cases ht : t ⟨i.1, by omega⟩ = t ⟨i.1 + 1, by omega⟩; · simp [ht]
      have hjk : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := fun he ↦ hs (he ▸ rfl)
      let S : Finset (Fin n) := {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}
      rw [show annSpinWeight R s = annSpinWeight R t from by
        simp_rw [annSpinWeight, ← Finset.prod_mul_prod_compl S, S, Finset.prod_pair hjk]
        rw [Finset.prod_congr rfl fun _ hl ↦ by rw [h _ (Finset.mem_compl.1 hl)]]
        congr 1; exact (annSpinVal_mul_anti R hs).trans (annSpinVal_mul_anti R ht).symm, mul_comm]
    · simp
  simp only [annSpinTraceFun_apply, map_mul]
  rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← hcomm.eq, mul_assoc]
private abbrev addBool {a b : ℕ} (s₁ : Fin a → Bool) (s₂ : Fin b → Bool) : Fin (a + b) → Bool :=
  @Fin.addCases a b (fun _ ↦ Bool) s₁ s₂
private def spinSumEquiv (a b : ℕ) : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun p := addBool p.1 p.2; invFun s := (fun i ↦ s (Fin.castAdd b i), fun j ↦ s (Fin.natAdd a j))
  left_inv _ := (by ext i <;> simp [addBool])
  right_inv _ := (by ext i; cases i using Fin.addCases <;> simp [addBool])
private lemma spinSumEquiv_reindex_tlLeftIncl (a b : ℕ) (u : TemperleyLieb R (jonesDelta A) a) :
    Matrix.reindex (spinSumEquiv a b).symm (spinSumEquiv a b).symm (annSpinMat R A (a + b)
      (tlLeftIncl a b u)) = annSpinMat R A a u ⊗ₖ (1 : Matrix (Fin b → Bool) _ R[T;T⁻¹]) := by
  let K : Matrix (Fin a → Bool) (Fin a → Bool) R[T;T⁻¹] →ₐ[R]
      Matrix ((Fin a → Bool) × (Fin b → Bool)) ((Fin a → Bool) × (Fin b → Bool)) R[T;T⁻¹] :=
    { toFun := (· ⊗ₖ 1), map_one' := Matrix.one_kronecker_one, map_zero' := (by ext; simp)
      map_mul' := fun _ _ ↦ by rw [← Matrix.mul_kronecker_mul, mul_one]
      map_add' := fun M N ↦ Matrix.add_kronecker M N 1
      commutes' := fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker] }
  refine DFunLike.congr_fun (hom_ext fun i ↦ Matrix.ext fun ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ ↦ ?_ :
    ((Matrix.reindexAlgEquiv R R[T;T⁻¹] (spinSumEquiv a b).symm).toAlgHom.comp (annSpinMat R A
      (a + b))).comp (tlLeftIncl a b) = K.comp (annSpinMat R A a)) u
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, spinSumEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
    tlLeftIncl_e, annSpinMat_apply, spinRep_e, Matrix.map_apply, spinGenerator_apply,
    Fin.forall_fin_add, addBool]
  by_cases h2 : s₂ = t₂
  · subst h2; have hc (w) {k : ℕ} (hk : k < a) : @Fin.addCases a b (fun _ ↦ Bool) w s₂ ⟨k, by
        omega⟩ = w ⟨k, hk⟩ := Fin.addCases_left (motive := fun _ ↦ Bool) ⟨k, hk⟩
    simp [K, spinGenerator_apply, Fin.ext_iff, hc _ (by omega : i.1 < a), hc _ (by omega :
      i.1 + 1 < a), show ∀ k : ℕ, a + k ≠ i.1 ∧ a + k ≠ i.1 + 1 from fun _ ↦ ⟨by omega, by omega⟩]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd (funext fun k ↦ by
      simpa using h.2 k (by simp [Fin.ext_iff]; omega)) h2]
    simp [K, Matrix.one_apply_ne h2]
private lemma spinSumEquiv_reindex_tlRightIncl (a b : ℕ) (v : TemperleyLieb R (jonesDelta A) b) :
    Matrix.reindex (spinSumEquiv a b).symm (spinSumEquiv a b).symm (annSpinMat R A (a + b)
      (tlRightIncl a b v)) = (1 : Matrix (Fin a → Bool) _ R[T;T⁻¹]) ⊗ₖ annSpinMat R A b v := by
  let K : Matrix (Fin b → Bool) (Fin b → Bool) R[T;T⁻¹] →ₐ[R]
      Matrix ((Fin a → Bool) × (Fin b → Bool)) ((Fin a → Bool) × (Fin b → Bool)) R[T;T⁻¹] :=
    { toFun := (1 ⊗ₖ ·), map_one' := Matrix.one_kronecker_one, map_zero' := (by ext; simp)
      map_mul' := fun _ _ ↦ by rw [← Matrix.mul_kronecker_mul, one_mul]
      map_add' := fun M N ↦ Matrix.kronecker_add 1 M N
      commutes' := fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul] }
  refine DFunLike.congr_fun (hom_ext fun j ↦ Matrix.ext fun ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ ↦ ?_ :
    ((Matrix.reindexAlgEquiv R R[T;T⁻¹] (spinSumEquiv a b).symm).toAlgHom.comp (annSpinMat R A
      (a + b))).comp (tlRightIncl a b) = K.comp (annSpinMat R A b)) v
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, spinSumEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
    tlRightIncl_e, annSpinMat_apply, spinRep_e, Matrix.map_apply, spinGenerator_apply,
    Fin.forall_fin_add, addBool, (Fin.ext (Nat.add_assoc a j.1 1) : (⟨a + j.1 + 1, by omega⟩ :
      Fin (a + b)) = ⟨a + (j.1 + 1), by omega⟩)]
  by_cases h1 : s₁ = t₁
  · subst h1; have hn (w) {m : ℕ} (hm : m < b) : @Fin.addCases a b (fun _ ↦ Bool) s₁ w ⟨a + m, by
        omega⟩ = w ⟨m, hm⟩ := Fin.addCases_right (motive := fun _ ↦ Bool) ⟨m, hm⟩
    simp [K, spinGenerator_apply, Fin.ext_iff, hn _ (by omega : j.1 < b), hn _ (by omega :
      j.1 + 1 < b), show ∀ k : Fin a, k.1 ≠ a + j.1 ∧ k.1 ≠ a + (j.1 + 1) from fun _ ↦ ⟨by omega,
      by omega⟩]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd (funext fun k ↦ by
      simpa using h.1 k (by simp [Fin.ext_iff]; omega)) h1]
    simp [K, Matrix.one_apply_ne h1]
private lemma annSpinTraceFun_tlLeftIncl_mul_tlRightIncl (a b : ℕ)
    (u : TemperleyLieb R (jonesDelta A) a) (v : TemperleyLieb R (jonesDelta A) b) :
    annSpinTraceFun R A (a + b) (tlLeftIncl a b u * tlRightIncl a b v) =
      annSpinTraceFun R A a u * annSpinTraceFun R A b v := by
  let E := Matrix.reindexAlgEquiv R R[T;T⁻¹] (spinSumEquiv a b).symm
  have hdiag : E (Matrix.diagonal (annSpinWeight R)) =
      Matrix.diagonal (annSpinWeight R) ⊗ₖ Matrix.diagonal (annSpinWeight R) := by
    rw [Matrix.coe_reindexAlgEquiv, Matrix.diagonal_kronecker_diagonal, Matrix.reindex_apply,
      Matrix.submatrix_diagonal_equiv]
    congr 1; funext ⟨s₁, s₂⟩; simp [spinSumEquiv, addBool, annSpinWeight, Fin.prod_univ_add]
  have htr (M) : Matrix.trace M = Matrix.trace (E M) := (Equiv.sum_comp _ _).symm
  rw [annSpinTraceFun_apply, annSpinTraceFun_apply, annSpinTraceFun_apply, map_mul, htr, map_mul,
    map_mul]; change Matrix.trace (E _ * (E _ * E _)) = _
  simp only [hdiag, E, Matrix.coe_reindexAlgEquiv, spinSumEquiv_reindex_tlLeftIncl,
    spinSumEquiv_reindex_tlRightIncl, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    Matrix.trace_kronecker]
private lemma sum_fin_snoc {m : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (m + 1) → Bool) → M) :
    ∑ s : Fin (m + 1) → Bool, f s = ∑ s : Fin m → Bool, ∑ b : Bool, f (Fin.snoc s b) := by
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]; rfl
private lemma annSpinTraceFun_e_two :
    annSpinTraceFun R A 2 (e (jonesDelta A) 0) = LaurentPolynomial.C (jonesDelta A) := by
  let e2 : (Fin 2 → Bool) ≃ Bool × Bool := ⟨fun s ↦ (s 0, s 1), fun p i ↦ if i.1 = 0 then p.1
    else p.2, fun s ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  simp only [annSpinTraceFun_apply, annSpinMat_apply, spinRep_e, Matrix.trace, Matrix.diag_apply,
    Matrix.diagonal_mul, Matrix.map_apply, spinGenerator_apply]
  rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e2, Equiv.coe_fn_symm_mk, annSpinWeight, Fin.prod_univ_two,
    Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false, spinCup_self, spinCap_self,
    spinCup_true_false, spinCap_true_false, spinCup_false_true, spinCap_false_true, annSpinVal,
    mul_zero, map_zero, zero_add, add_zero, one_mul, mul_one, map_neg, mul_neg, implies_true]
  have hw : (T (1 : ℤ) : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  rw [hw, mul_comm (T (-1)), hw]; simp [jonesDelta_def, add_comm]
private lemma annSpinTraceFun_loop (a b : ℕ) (u : TemperleyLieb R (jonesDelta A) a)
    (v : TemperleyLieb R (jonesDelta A) b) : annSpinTraceFun R A (a + 2 + b)
      (tlGapInsert a 2 b u v * e (jonesDelta A) ⟨a, by omega⟩) =
    jonesDelta A • annSpinTraceFun R A (a + b) (tlLeftIncl a b u * tlRightIncl a b v) := by
  rw [tlGapInsert_def, show (e (jonesDelta A) ⟨a, by omega⟩ : TemperleyLieb R (jonesDelta A)
    (a + 2 + b)) = tlLeftIncl (a + 2) b (tlRightIncl a 2 (e (jonesDelta A) 0)) by simp, mul_assoc,
    (commute_tlLeftIncl_tlRightIncl (a + 2) b _ v).symm.eq, ← mul_assoc, ← map_mul,
    annSpinTraceFun_tlLeftIncl_mul_tlRightIncl, annSpinTraceFun_tlLeftIncl_mul_tlRightIncl,
    annSpinTraceFun_e_two, annSpinTraceFun_tlLeftIncl_mul_tlRightIncl, smul_eq_C_mul]; ring
private lemma spinGenerator_map_C {n : ℕ} (j k : Fin n) : (spinGenerator (A ^ 2) j k).map C =
    spinGenerator (Units.map ((C : R →+* R[T;T⁻¹]) : R →* R[T;T⁻¹]) (A ^ 2)) j k := by
  ext s t; simp only [Matrix.map_apply, spinGenerator_apply]
  split_ifs <;> cases s j <;> cases s k <;> cases t j <;> cases t k <;>
    simp [spinCup_self, spinCap_self, ← map_inv]
@[simp] private lemma update_snoc_last {m : ℕ} (s : Fin m → Bool) (b c : Bool) : Function.update
    (Fin.snoc (α := fun _ ↦ Bool) s b) (Fin.last m) c = Fin.snoc (α := fun _ ↦ Bool) s c := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp
private lemma update_snoc_castSucc {m : ℕ} (s : Fin m → Bool) (b c : Bool) (i : Fin m) :
    Function.update (Fin.snoc (α := fun _ ↦ Bool) s b) i.castSucc c =
      Fin.snoc (α := fun _ ↦ Bool) (Function.update s i c) b := by
  ext j; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm]) (fun k ↦ by
    simp [Function.update_apply, Fin.castSucc_inj]) j
private lemma annSpinTraceFun_sBend (a b : ℕ) (u : TemperleyLieb R (jonesDelta A) (a + 1))
    (v : TemperleyLieb R (jonesDelta A) b) : annSpinTraceFun R A (a + 1 + 2 + b)
      (tlGapInsert (a + 1) 2 b u v * (e (jonesDelta A) ⟨a, by omega⟩ *
        e (jonesDelta A) ⟨a + 1, by omega⟩)) =
    annSpinTraceFun R A (a + 1 + b) (tlLeftIncl (a + 1) b u * tlRightIncl (a + 1) b v) := by
  have hext {m : ℕ} (X : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) R) : (Matrix.extendLast
      (α := fun _ : Fin (m + 2) ↦ Bool) X).map C = Matrix.extendLast (X.map C) := by
    ext; simp only [Matrix.map_apply, Matrix.extendLast_apply]; split_ifs <;> simp
  rw [tlGapInsert_def, show (e (jonesDelta A) ⟨a, by omega⟩ * e (jonesDelta A) ⟨a + 1, by omega⟩ :
    TemperleyLieb R (jonesDelta A) (a + 1 + 2 + b)) = tlLeftIncl (a + 1 + 2) b (e (jonesDelta A)
    ⟨a, by omega⟩ * e (jonesDelta A) ⟨a + 1, by omega⟩) by simp, mul_assoc,
    (commute_tlLeftIncl_tlRightIncl (a + 1 + 2) b _ v).symm.eq, ← mul_assoc, ← map_mul]
  simp_rw [annSpinTraceFun_tlLeftIncl_mul_tlRightIncl]; congr 1
  rw [DFunLike.congr_fun (hom_ext fun i ↦ by simp; rfl : tlLeftIncl (R := R) (δ := jonesDelta A)
    (a + 1) 2 = strandIncl.comp strandIncl) u]
  simp only [AlgHom.comp_apply, annSpinTraceFun_apply, annSpinMat_apply, map_mul,
    spinRep_strandIncl, hext, spinRep_e]
  let X := (spinRep (A ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq A) u).map C
  let q' : (R[T;T⁻¹])ˣ := Units.map ((C : R →+* R[T;T⁻¹]) : R →* R[T;T⁻¹]) (A ^ 2)
  change Matrix.trace (Matrix.diagonal (annSpinWeight R) * (Matrix.extendLast (Matrix.extendLast X)
    * ((spinGenerator (A ^ 2) (Fin.last a).castSucc.castSucc (Fin.last (a + 1)).castSucc).map C *
      (spinGenerator (A ^ 2) (Fin.last (a + 1)).castSucc (Fin.last (a + 2))).map C))) =
    Matrix.trace (Matrix.diagonal (annSpinWeight R) * X)
  rw [spinGenerator_map_C, spinGenerator_map_C, ← mul_assoc, Matrix.trace_mul_comm, mul_assoc
    (spinGenerator q' _ _), Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, spinGenerator_mul_apply, Matrix.diagonal_mul,
    Matrix.extendLast_apply]; rw [sum_fin_snoc]; simp_rw [sum_fin_snoc]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; let w := annSpinWeight R s
  simp only [Fintype.sum_bool, update_snoc_last, update_snoc_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc, Fin.init_snoc, annSpinWeight_snoc, spinCup_self, spinCap_self,
    spinCup_true_false, spinCap_true_false, spinCup_false_true, spinCap_false_true, annSpinVal,
    mul_zero, add_zero, zero_add, one_mul, neg_mul, mul_neg, neg_neg, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true]
  have hT : (T (1 : ℤ) : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  linear_combination (w * T 1 * T (-1) * T 1 * X (Fin.snoc s true) (Fin.snoc s true) + w * T (-1)
    * T 1 * T (-1) * X (Fin.snoc s false) (Fin.snoc s false)) * q'.mul_inv + (w * T 1 * X
    (Fin.snoc s true) (Fin.snoc s true) + w * T (-1) * X (Fin.snoc s false) (Fin.snoc s false)) * hT
/-- **Spin-weighted annular trace** `annulusSpinTrace : AnnulusSkein R A →ₐ[R] R[T;T⁻¹]`. -/
def annulusSpinTrace : AnnulusSkein R A →ₐ[R] R[T;T⁻¹] :=
  let f := annularLiftLinear (annSpinTraceFun R A) (annSpinTraceFun_mul_comm R A)
    (annSpinTraceFun_loop R A) (annSpinTraceFun_sBend R A)
  AlgHom.ofLinearMap f (by dsimp [f]; rw [AnnulusSkein.one_def, annularLiftLinear_annularClosure,
    annSpinTraceFun_apply, map_one, mul_one]; simp [Matrix.trace, annSpinWeight]) fun x y ↦
    LinearMap.congr_fun (annulusSkein_linearMap_ext (g₁ := f ∘ₗ .mulRight R y)
      (g₂ := .mulRight R (f y) ∘ₗ f) fun a u ↦ LinearMap.congr_fun (annulusSkein_linearMap_ext
        (g₁ := f ∘ₗ .mulLeft R (annularClosure R A a u)) (g₂ := .mulLeft R (f (annularClosure R A a
          u)) ∘ₗ f) fun b v ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, f, annularClosure_tlBlock,
            annularLiftLinear_annularClosure, annSpinTraceFun_tlLeftIncl_mul_tlRightIncl]) y) x
@[simp, grind =] theorem annulusSpinTrace_annularCore :
    annulusSpinTrace R A (annularCore R A) = T 1 + T (-1) := by
  change annularLiftLinear (annSpinTraceFun R A) (annSpinTraceFun_mul_comm R A)
    (annSpinTraceFun_loop R A) (annSpinTraceFun_sBend R A) (annularClosure R A 1 1) = _
  rw [annularLiftLinear_annularClosure, annSpinTraceFun_apply, map_one, mul_one, Matrix.trace,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp [Equiv.funUnique_symm_apply, annSpinWeight, annSpinVal]
end AnnularSpinTrace

private lemma strandIncl_strandIncl_eq_tlGapInsert {m : ℕ}
    (y : TemperleyLieb R (jonesDelta A) (m + 1)) :
    strandIncl (strandIncl y) = tlGapInsert (m + 1) 2 0 y 1 := by
  simpa [tlGapInsert_def] using DFunLike.congr_fun (hom_ext fun i ↦ by simp; rfl : strandIncl.comp
    (strandIncl (R := R) (δ := jonesDelta A) (n := m)) = (tlLeftIncl (m + 1 + 2) 0).comp
    (tlLeftIncl (m + 1) 2)) y
private lemma annularClosure_strandIncl₂_mul_e {m : ℕ}
    (y : TemperleyLieb R (jonesDelta A) (m + 1)) : annularClosure R A (m + 3)
      (strandIncl (strandIncl y) * e (jonesDelta A) (Fin.last (m + 1))) =
    jonesDelta A • annularClosure R A (m + 1) y := by
  rw [strandIncl_strandIncl_eq_tlGapInsert, show Fin.last (m + 1) = ⟨m + 1, by omega⟩ from rfl,
    annularClosure_loop R A (m + 1) 0 y 1, tlLeftIncl_zero_right]; simp
private lemma annularClosure_strandIncl_sBend {m : ℕ}
    (c d : TemperleyLieb R (jonesDelta A) (m + 1)) : annularClosure R A (m + 3)
      (strandIncl (strandIncl c * e (jonesDelta A) (Fin.last m) * strandIncl d) *
        e (jonesDelta A) (Fin.last (m + 1))) = annularClosure R A (m + 1) (d * c) := by
  simp only [map_mul]; rw [mul_assoc _ (strandIncl (strandIncl d)),
    (commute_e_last_strandIncl_strandIncl d).symm.eq, ← mul_assoc, annularClosure_mul_comm,
    ← mul_assoc (strandIncl (strandIncl _)), ← mul_assoc (strandIncl (strandIncl _)),
    ← map_mul (strandIncl (n := m + 1)), ← map_mul (strandIncl (n := m)),
    strandIncl_strandIncl_eq_tlGapInsert, strandIncl_e, show (Fin.last m).castSucc = ⟨m, by omega⟩
    from rfl, show Fin.last (m + 1) = ⟨m + 1, by omega⟩ from rfl, mul_assoc (tlGapInsert _ 2 _ _ 1),
    annularClosure_sBend R A m 0 (d * c) 1, tlLeftIncl_zero_right, map_one, mul_one]
private lemma aeval_annularCore_surjective : Function.Surjective
    (Polynomial.aeval (annularCore R A) : Polynomial R →ₐ[R] AnnulusSkein R A) := by
  let Rng := (Polynomial.aeval (annularCore R A) : Polynomial R →ₐ[R] AnnulusSkein R A).range
  let S := Rng.toSubmodule
  have hsmul {m} (hm : m ≤ 1) (x : TemperleyLieb R (jonesDelta A) m) : ∃ r : R, x = r • 1 :=
    ⟨algEquivOfLeOne (jonesDelta A) hm x, (algEquivOfLeOne (jonesDelta A) hm).injective (by simp)⟩
  have hspan {m : ℕ} (g : TemperleyLieb R (jonesDelta A) (m + 2) →ₗ[R] AnnulusSkein R A)
      (h1 : ∀ u, g (strandIncl u) ∈ S) (h2 : ∀ a b, g (strandIncl a * e (jonesDelta A) (Fin.last m)
        * strandIncl b) ∈ S) (z) : g z ∈ S := (Submodule.span_le (p := S.comap g).2 (by
    rintro _ (⟨_, rfl⟩ | ⟨⟨_, _⟩, rfl⟩); exacts [h1 _, h2 _ _]))
    ((span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top m).ge Submodule.mem_top)
  have hmem : ∀ n (x : TemperleyLieb R (jonesDelta A) n), annularClosure R A n x ∈ S := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> intro x
    · obtain ⟨_, rfl⟩ := hsmul (Nat.zero_le 1) x; simpa using S.smul_mem _ ⟨1, map_one _⟩
    · obtain ⟨_, rfl⟩ := hsmul le_rfl x
      simpa [← annularCore_def] using S.smul_mem _ ⟨Polynomial.X, by simp⟩
    · refine hspan (annularClosure R A (k + 2)) (fun u ↦ annularClosure_strandIncl R A k u ▸
        Rng.mul_mem (ih _ (by omega) u) ⟨Polynomial.X, by simp⟩) (fun a b ↦ ?_) x
      rw [annularClosure_mul_comm, ← mul_assoc, ← map_mul]; rcases k with _ | m
      · obtain ⟨_, hr⟩ := hsmul le_rfl (b * a)
        simpa [hr, show Fin.last 0 = (0 : Fin 1) from rfl] using
          S.smul_mem _ (S.smul_mem _ ⟨1, map_one _⟩)
      · refine hspan (annularClosure R A (m + 3) ∘ₗ LinearMap.mulRight R (e (jonesDelta A)
          (Fin.last (m + 1))) ∘ₗ strandIncl.toLinearMap) (fun y ↦ by
            simpa [annularClosure_strandIncl₂_mul_e] using S.smul_mem _ (ih _ (by omega) y))
          (fun c d ↦ by
            simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
            rw [annularClosure_strandIncl_sBend]; exact ih _ (by omega) (d * c)) (b * a)
  exact fun y ↦ (Submodule.Quotient.mk_eq_zero S).mp <| LinearMap.congr_fun
    (annulusSkein_linearMap_ext (g₁ := S.mkQ) (g₂ := 0) fun n x ↦ by simp [hmem n x]) y
private lemma coeff_T_one_add_T_neg_one_pow : ∀ d : ℕ, ((T 1 + T (-1) : R[T;T⁻¹]) ^ d).coeff d =
    1 ∧ ∀ k : ℤ, (d : ℤ) < k → ((T 1 + T (-1) : R[T;T⁻¹]) ^ d).coeff k = 0
  | 0 => ⟨by simp, fun k hk ↦ by rw [pow_zero, ← T_zero, T_apply, ite_eq_right_iff.2 fun _ ↦ by
      omega]⟩
  | d + 1 => by
    have ih := coeff_T_one_add_T_neg_one_pow d
    have step (m : ℤ) : ((T 1 + T (-1) : R[T;T⁻¹]) ^ (d + 1)).coeff m = ((T 1 + T (-1) :
        R[T;T⁻¹]) ^ d).coeff (m - 1) + ((T 1 + T (-1) : R[T;T⁻¹]) ^ d).coeff (m + 1) := by
      rw [pow_succ', add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
        coeff_T_mul, sub_neg_eq_add]
    exact ⟨by rw [step, Nat.cast_succ, add_sub_cancel_right, ih.1, ih.2 _ (by omega), add_zero],
      fun k hk ↦ by rw [step, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]⟩
/-- **Polynomial isomorphism** `AnnulusSkein R A ≃ₐ[R] Polynomial R` (`annularCore ↦ X`). -/
def annulusSkeinAlgEquiv : AnnulusSkein R A ≃ₐ[R] Polynomial R := (AlgEquiv.ofBijective
  (Polynomial.aeval (annularCore R A)) ⟨Function.Injective.of_comp (f := annulusSpinTrace R A)
    (by
      rw [← AlgHom.coe_comp, show (annulusSpinTrace R A).comp (Polynomial.aeval (annularCore R A))
        = Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) from Polynomial.algHom_ext
        (by simp [annulusSpinTrace_annularCore]), injective_iff_map_eq_zero]
      intro p hp; by_contra hp0
      have h0 : (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) p).coeff p.natDegree = 0 := by simp [hp]
      rw [Polynomial.aeval_eq_sum_range, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
          rw [smul_eq_C_mul, coeff_C_mul, (coeff_T_one_add_T_neg_one_pow R i).2 p.natDegree
            (by exact_mod_cast Finset.mem_range.1 hi), mul_zero], zero_add, smul_eq_C_mul,
        coeff_C_mul, (coeff_T_one_add_T_neg_one_pow R p.natDegree).1, mul_one] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Polynomial.coeff_natDegree.symm.trans h0)),
    aeval_annularCore_surjective R A⟩).symm
@[simp, grind =] theorem annulusSkeinAlgEquiv_symm_apply (p : Polynomial R) :
    (annulusSkeinAlgEquiv R A).symm p = Polynomial.aeval (annularCore R A) p := (rfl)
@[simp, grind =] theorem annulusSkeinAlgEquiv_annularCore :
    annulusSkeinAlgEquiv R A (annularCore R A) = Polynomial.X := by
  rw [← Polynomial.aeval_X (R := R) (annularCore R A), ← annulusSkeinAlgEquiv_symm_apply,
    AlgEquiv.apply_symm_apply]
/-- Universal Laurent-polynomial specialization `KBSM(S¹ × I; ℤ[A, A⁻¹]) ≃ₐ ℤ[A, A⁻¹][z]`. -/
def annulusSkeinLaurentAlgEquiv :
    AnnulusSkein ℤ[T;T⁻¹] (LaurentPolynomial.genericUnit ℤ) ≃ₐ[ℤ[T;T⁻¹]] Polynomial ℤ[T;T⁻¹] :=
  annulusSkeinAlgEquiv ℤ[T;T⁻¹] (LaurentPolynomial.genericUnit ℤ)
/-- Radial juxtaposition multiplication in `AnnulusSkein R A` is commutative. -/
theorem annulusSkein_mul_comm (x y : AnnulusSkein R A) : x * y = y * x :=
  (annulusSkeinAlgEquiv R A).injective (by rw [map_mul, map_mul, mul_comm])
section ChebyshevBasis
open Polynomial.Chebyshev
private lemma chebyshevS_succ_succ (k : ℕ) : S R (k + 2 : ℕ) =
    Polynomial.X * S R (k + 1 : ℕ) - S R (k : ℕ) := by
  rw [show (↑(k + 2) : ℤ) = k + 2 by omega, show (↑(k + 1) : ℤ) = k + 1 by omega]
  exact S_add_two R k
private lemma monic_natDegree_chebyshevS [Nontrivial R] :
    ∀ n : ℕ, (S R n).Monic ∧ (S R n).natDegree = n
  | 0 => by simp [S_zero] | 1 => by simp [S_one]
  | n + 2 => by
    have h0 := monic_natDegree_chebyshevS n; have h1 := monic_natDegree_chebyshevS (n + 1)
    have hlt : (S R ↑n).natDegree < (Polynomial.X * S R ↑(n + 1)).natDegree := by
      rw [h0.2, Polynomial.natDegree_X_mul h1.1.ne_zero, h1.2]; omega
    rw [chebyshevS_succ_succ]
    refine ⟨(Polynomial.monic_X.mul h1.1).sub_of_left (Polynomial.degree_lt_degree hlt), ?_⟩
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_mul h1.1.ne_zero, h1.2]
/-- Chebyshev `S_n` `Module.Basis` of `Polynomial R` over any commutative ring `R`. -/
def chebyshevSBasis : Module.Basis ℕ R (Polynomial R) :=
  Module.Basis.mk (v := fun n : ℕ ↦ S R n) (by
    classical
    rw [linearIndependent_iff']; intro s g hsum i hi; by_contra hgi
    let t := s.filter (fun j ↦ g j ≠ 0); have ht : t.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    let M := t.max' ht; have hMt := Finset.max'_mem t ht
    have hgM : g M ≠ 0 := (Finset.mem_filter.1 hMt).2; have : Nontrivial R := ⟨⟨g M, 0, hgM⟩⟩
    have hS := monic_natDegree_chebyshevS R M
    have hc := congrArg (Polynomial.lcoeff R M) (show ∑ j ∈ t, g j • S R j = 0 from by
      rw [Finset.sum_subset (Finset.filter_subset _ s) fun j _ hj ↦ by simp_all [t], hsum])
    rw [map_sum, map_zero, ← Finset.add_sum_erase t _ hMt, Polynomial.lcoeff_apply,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, show (S R ↑M).coeff M = 1 by
        simpa [hS.2] using hS.1.coeff_natDegree, mul_one, Finset.sum_eq_zero fun j hj ↦ by
      have hlt : (S R ↑j).natDegree < M := by
        rw [(monic_natDegree_chebyshevS R j).2]
        exact lt_of_le_of_ne (Finset.le_max' t j (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt], add_zero] at hc
    exact hgM hc) (by
    rcases subsingleton_or_nontrivial R with _ | _; · exact (Subsingleton.elim _ _ : _ = ⊤).ge
    exact ((⟨fun n ↦ S R n, fun n ↦ by
      have h := monic_natDegree_chebyshevS R n
      rw [Polynomial.degree_eq_natDegree h.1.ne_zero, h.2]⟩
      : Polynomial.Sequence R).span fun n ↦ (monic_natDegree_chebyshevS R n).1 ▸ isUnit_one).ge)
@[simp, grind =] theorem chebyshevSBasis_apply (n : ℕ) :
    chebyshevSBasis R n = Polynomial.Chebyshev.S R n := Module.Basis.mk_apply _ _ _
/-- **Chebyshev `S_n(z)` `Module.Basis` of `AnnulusSkein R A`**. -/
def annulusSkeinChebyshevBasis : Module.Basis ℕ R (AnnulusSkein R A) :=
  (chebyshevSBasis R).map (annulusSkeinAlgEquiv R A).symm.toLinearEquiv
@[simp, grind =] theorem annulusSkeinChebyshevBasis_apply (n : ℕ) :
    annulusSkeinChebyshevBasis R A n = Polynomial.aeval (annularCore R A)
      (Polynomial.Chebyshev.S R n) := by simp [annulusSkeinChebyshevBasis]
private lemma chebyshevS_mul_of_le : ∀ (m n : ℕ), m ≤ n →
    S R m * S R n = ∑ k ∈ Finset.range (m + 1), S R ↑(m + n - 2 * k)
  | 0, _, _ => by simp [S_zero]
  | 1, n, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.cast_one, S_one, Finset.sum_range_succ, Finset.sum_range_one, show 1 + (k + 1) - 2 * 0
      = k + 2 by omega, show 1 + (k + 1) - 2 * 1 = k by omega]
    linear_combination -(chebyshevS_succ_succ R k)
  | m + 2, n, h => by
    have hrn := chebyshevS_succ_succ R (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrn
    have hs (f : ℕ → ℕ) (hf : ∀ k ∈ Finset.range (m + 1), f k = m + n - 2 * k) : (∑ k ∈
        Finset.range (m + 1), S R ↑(f k)) = ∑ k ∈ Finset.range (m + 1), S R ↑(m + n - 2 * k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hf k hk]
    rw [show S R ↑(m + 2) * S R ↑n = S R ↑(m + 1) * S R ↑(n + 1) + S R ↑(m + 1) * S R ↑(n - 1) -
      S R ↑m * S R ↑n by linear_combination chebyshevS_succ_succ R m * S R ↑n - S R ↑(m + 1) * hrn,
      chebyshevS_mul_of_le (m + 1) (n + 1) (by omega), chebyshevS_mul_of_le (m + 1) (n - 1)
      (by omega), chebyshevS_mul_of_le m n (by omega), Finset.sum_range_succ' _ (m + 1),
      Finset.sum_range_succ _ (m + 1), show m + 1 + (n - 1) - 2 * (m + 1) = m + 2 + n - 2 * (m + 2)
      by omega, hs (fun k ↦ m + 1 + (n + 1) - 2 * (k + 1)) (fun k hk ↦ by
        have := Finset.mem_range.1 hk; omega), hs (fun k ↦ m + 1 + (n - 1) - 2 * k)
        (fun _ _ ↦ by omega)]; symm
    rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ' _ (m + 1), hs (fun k ↦ m + 2 + n -
      2 * (k + 1)) (fun _ _ ↦ by omega), show m + 1 + (n + 1) = m + 2 + n by omega]
    simp only [Nat.mul_zero, Nat.sub_zero]; abel
/-- **Clebsch–Gordan fusion rule** in `AnnulusSkein R A`. -/
theorem annulusSkein_chebyshev_fusion (m n : ℕ) :
    annulusSkeinChebyshevBasis R A m * annulusSkeinChebyshevBasis R A n =
      ∑ k ∈ Finset.range (min m n + 1), annulusSkeinChebyshevBasis R A (m + n - 2 * k) := by
  simp only [annulusSkeinChebyshevBasis_apply, ← map_mul, ← map_sum]; congr 1
  rcases le_total m n with h | h
  · rw [min_eq_left h]; exact chebyshevS_mul_of_le R m n h
  · rw [mul_comm, min_eq_right h, add_comm m n]; exact chebyshevS_mul_of_le R n m h
/-- **Closed Jones–Wenzl idempotents evaluate to Chebyshev `S_n(z)`** in `AnnulusSkein R A`. -/
theorem annularClosure_jonesWenzl_eq_chebyshevS :
    ∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R (jonesDelta A) k)) →
      annularClosure R A n (jonesWenzl (jonesDelta A) n) = annulusSkeinChebyshevBasis R A n
  | 0, _ => by simp [jonesWenzl_zero, S_zero]
  | 1, _ => by simp [jonesWenzl_one, S_one, annularCore_def]
  | 2, h => by
    rw [jonesWenzl_two, map_sub, map_smul, annularClosure_one_eq, annularClosure_two_e, smul_smul,
      Ring.inverse_mul_cancel _ (by simpa [qInt_two] using h 2 (by simp)), one_smul,
      annulusSkeinChebyshevBasis_apply, show (↑(2 : ℕ) : ℤ) = 2 from rfl, S_two]; simp
  | m + 3, h => by
    let q := qInt R (jonesDelta A); let jw := jonesWenzl (jonesDelta A)
    have hm (d : ℕ) (hd : d ≤ m + 3) : ∀ k ∈ Finset.Icc 1 d, IsUnit (q k) :=
      fun k hk ↦ h k (Finset.Icc_subset_Icc_right hd hk)
    have hm1 := hm (m + 1) (by omega); have hm2 := hm (m + 2) (by omega)
    have hrec : annularClosure R A (m + 3) (strandIncl (jw (m + 2)) * e (jonesDelta A)
        (Fin.last (m + 1))) = (q (m + 3) * Ring.inverse (q (m + 2))) • annularClosure R A (m + 1)
        (jw (m + 1)) := by
      dsimp only [jw]; rw [jonesWenzl_add_two m, map_sub, map_smul, sub_mul, map_sub,
        smul_mul_assoc, map_smul, annularClosure_strandIncl₂_mul_e, annularClosure_strandIncl_sBend,
        (isIdempotentElem_jonesWenzl hm1).eq, ← sub_smul,
        qInt_add_two_mul_inverse _ _ (hm2 (m + 2) (by simp))]
    rw [jonesWenzl_add_two, map_sub, map_smul, annularClosure_strandIncl,
      annularClosure_jonesWenzl_eq_chebyshevS (m + 2) hm2, annularClosure_mul_comm, ← mul_assoc,
      ← map_mul, (isIdempotentElem_jonesWenzl hm2).eq, hrec, smul_smul,
      annularClosure_jonesWenzl_eq_chebyshevS (m + 1) hm1, show (q (m + 1 + 1) * Ring.inverse
      (q (m + 1 + 2))) * (q (m + 3) * Ring.inverse (q (m + 2))) = (q (m + 2) * Ring.inverse
      (q (m + 2))) * (Ring.inverse (q (m + 3)) * q (m + 3)) by ring, Ring.mul_inverse_cancel _
      (hm2 (m + 2) (by simp)), Ring.inverse_mul_cancel _ (h (m + 3) (by simp)), mul_one, one_smul]
    simp only [annulusSkeinChebyshevBasis_apply, chebyshevS_succ_succ R (m + 1), map_sub, map_mul,
      Polynomial.aeval_X, annulusSkein_mul_comm R A (annularCore R A)]
end ChebyshevBasis
/-- **Main Theorem 4 (Kauffman Bracket Skein Algebra of the Annulus & Chebyshev Basis)**. -/
theorem kbsmAnnulus_chebyshevPolynomial_algIso :
    (∃ e : AnnulusSkein R A ≃ₐ[R] Polynomial R, e (annularCore R A) = Polynomial.X) ∧
    Nonempty (AnnulusSkein ℤ[T;T⁻¹] (LaurentPolynomial.genericUnit ℤ) ≃ₐ[ℤ[T;T⁻¹]]
      Polynomial ℤ[T;T⁻¹]) ∧
    (∀ n : ℕ, annulusSkeinChebyshevBasis R A n =
      Polynomial.aeval (annularCore R A) (Polynomial.Chebyshev.S R n)) ∧
    (∀ m n : ℕ, annulusSkeinChebyshevBasis R A m * annulusSkeinChebyshevBasis R A n =
      ∑ k ∈ Finset.range (min m n + 1), annulusSkeinChebyshevBasis R A (m + n - 2 * k)) ∧
    (∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R (jonesDelta A) k)) →
      annularClosure R A n (jonesWenzl (jonesDelta A) n) = annulusSkeinChebyshevBasis R A n) :=
  ⟨⟨annulusSkeinAlgEquiv R A, annulusSkeinAlgEquiv_annularCore R A⟩, ⟨annulusSkeinLaurentAlgEquiv⟩,
   annulusSkeinChebyshevBasis_apply R A, annulusSkein_chebyshev_fusion R A,
   annularClosure_jonesWenzl_eq_chebyshevS R A⟩
/-- Positive & negative witnesses for `AnnulusSkein`: nontriviality and `e 0 ≠ 1` in `KBSM`. -/
theorem annulusSkein_witnesses_int :
    Nontrivial (AnnulusSkein ℤ (1 : ℤˣ)) ∧ annularCore ℤ (1 : ℤˣ) ≠ 0 ∧
    annularClosure ℤ (1 : ℤˣ) 2 (e (jonesDelta (1 : ℤˣ)) 0) ≠ annularClosure ℤ (1 : ℤˣ) 2 1 := by
  have hne : annularCore ℤ (1 : ℤˣ) ≠ 0 :=
    fun h ↦ by have := congrArg (annulusSkeinAlgEquiv ℤ (1 : ℤˣ)) h; simp at this
  refine ⟨⟨⟨annularCore ℤ (1 : ℤˣ), 0, hne⟩⟩, hne, fun h ↦ ?_⟩
  rw [annularClosure_two_e, annularClosure_one_eq] at h
  exact absurd (congrArg (fun x ↦ (annulusSkeinAlgEquiv ℤ (1 : ℤˣ) x).eval 0) h)
    (by simp [jonesDelta_def, Algebra.smul_def, map_neg, map_ofNat])
end AnnularKauffmanSkein
end KnotTheory.OcneanuConwayTorus
