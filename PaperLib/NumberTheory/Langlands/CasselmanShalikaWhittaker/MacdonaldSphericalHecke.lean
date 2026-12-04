module

public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.RootFactor
public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.UnramifiedWhittakerFormula
public import PaperLib.RepresentationTheory.HeckeAlgebra.SatakeGL
public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.MirabolicKirillov
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Basis
import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Defs
import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.KostkaFoulkes
import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Macdonald Spherical Functions, Unramified Hecke Operators, and Whittaker Models

This module develops the unramified spherical Hecke algebra evaluation, Macdonald's spherical
function formula, and the foundational unramified Whittaker model for $\mathrm{GL}_n$ over
non-Archimedean local fields and general commutative rings, proved under standard Lean axioms.

## Main declarations

* `laurentEval`, `satakeEval`, `sphericalSchurOp`, `sphericalDoubleCoset`,
  `iwahoriSphericalHecke_satakeSchur_eigenvalue`: Satake evaluation, Bernstein–Schur spherical
  operators, double-coset Hecke operators, and minuscule column partitions `(1^r)`.
* `borelHalfWeight`, `glBorelModularChar_diagUnit_zpow`, `macdonaldSphericalFunction`,
  `macdonaldSphericalFunction_hallLittlewood_eq`, `localFieldSphericalAvg`,
  `macdonaldSphericalFunction_localField`: canonical torus/compact bridges, Macdonald's spherical
  Hecke/Hall–Littlewood formula, Weyl symmetrization, and $K_0$-orbit averaging.
* `IsConductorOneAddChar`, `IsUnramifiedWhittakerFun`,
  `unramifiedWhittaker_eq_zero_of_not_antitone`, `unipotent_diagGL_mul_compact_eq_imp`,
  `genericUnipotentChar_eq_of_diagGL_mul_eq`, `unipotentCompactWhittaker`,
  `gindikinKarpelevichFactor`, `demazureLusztigOp_satakeEval_intertwiner`,
  `csPositiveRootFactor`: Whittaker vanishing, non-vacuity, Gindikin–Karpelevich factors, and
  Demazure–Lusztig symmetry.
-/

public section

namespace NumberTheory.CasselmanHasseKrasner

open PaperLib

open HeckeAlgebra HeckeAlgebra.AffineGL HeckeAlgebra.FiniteGL
open AddMonoidAlgebra (single)
open ValuativeRel TauCeti.BraidGroup
open scoped NNReal

/-! ### 1. Satake Evaluation, Spherical Schur Operators, and Minuscule Column Partitions -/

section SatakeEvaluation

/-- Evaluation `R`-algebra homomorphism on Laurent polynomials at Satake parameters
`z : Fin n → Sˣ` for an `R`-algebra `S`, sending $X^\mu \mapsto \prod_i z_i^{\mu_i}$. -/
noncomputable def laurentEval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (z : Fin n → Sˣ) : AddMonoidAlgebra R (Fin n → ℤ) →ₐ[R] S :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId R S)
    ({ toFun := fun μ ↦ ∏ i : Fin n, ((z i ^ (Multiplicative.toAdd μ i) : Sˣ) : S)
       map_one' := by simp
       map_mul' := fun μ ν ↦ by
         simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib] } :
      Multiplicative (Fin n → ℤ) →* S)
    (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of a single Laurent monomial `single μ c` under `laurentEval z`. -/
@[simp, grind =]
theorem laurentEval_single {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (z : Fin n → Sˣ) (μ : Fin n → ℤ) (c : R) :
    laurentEval z (single μ c) = algebraMap R S c * ∏ i : Fin n, ((z i ^ μ i : Sˣ) : S) := by
  simp [laurentEval]

/-- `laurentEval z` on `mvToLaurent R n p` agrees with `MvPolynomial.eval` after scalar map. -/
@[simp, grind =]
theorem laurentEval_mvToLaurent {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (z : Fin n → Sˣ) (p : MvPolynomial (Fin n) R) :
    laurentEval z (mvToLaurent R n p) =
      MvPolynomial.eval (fun i ↦ (z i : S)) (MvPolynomial.map (algebraMap R S) p) := by
  have h : (laurentEval (R := R) z).toRingHom.comp (mvToLaurent R n).toRingHom =
      (MvPolynomial.eval fun i ↦ (z i : S)).comp (MvPolynomial.map (algebraMap R S)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvToLaurent_X,
      laurentEval_single, map_one, one_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
    simp
  exact RingHom.congr_fun h p

/-- Self-ring specialization of `laurentEval_mvToLaurent` when `S = R`. -/
theorem laurentEval_mvToLaurent_self {R : Type*} [CommRing R] {n : ℕ}
    (z : Fin n → Rˣ) (p : MvPolynomial (Fin n) R) :
    laurentEval z (mvToLaurent R n p) = MvPolynomial.eval (fun i ↦ (z i : R)) p := by
  rw [laurentEval_mvToLaurent, show algebraMap R R = RingHom.id R from rfl, MvPolynomial.map_id]

/-- Equivariance of `laurentEval` under `permActLaurent`. -/
@[simp, grind =]
theorem laurentEval_permActLaurent {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (z : Fin n → Sˣ) (w : Equiv.Perm (Fin n)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    laurentEval z (permActLaurent R w f) = laurentEval (z ∘ w) f := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ c g _ _ ih =>
    simp only [map_add, permActLaurent_single, laurentEval_single, ih]; congr 2
    rw [← Equiv.prod_comp w]; exact Finset.prod_congr rfl fun j _ ↦ by simp [permActWeight_apply]

/-- Unramified Satake evaluation homomorphism `SphericalHecke t n hu →ₐ[R] S` at `z`. -/
noncomputable def satakeEval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n)) (z : Fin n → Sˣ) :
    SphericalHecke t n hu →ₐ[R] S :=
  (laurentEval z).comp ((symmetricLaurent R n).val.comp (satakeAlgEquiv t n hu).toAlgHom)

/-- Definitional unfolding of `satakeEval`. -/
theorem satakeEval_def {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n)) (z : Fin n → Sˣ) :
    satakeEval (R := R) t n hu z =
      (laurentEval z).comp ((symmetricLaurent R n).val.comp (satakeAlgEquiv t n hu).toAlgHom) :=
  by rfl

/-- Application formula for `satakeEval`. -/
@[simp, grind =]
theorem satakeEval_apply {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n)) (z : Fin n → Sˣ)
    (f : SphericalHecke t n hu) :
    satakeEval t n hu z f = laurentEval z (satakeAlgEquiv t n hu f).1 := by rfl

/-- Evaluating the inverse Satake transform of `g ∈ symmetricLaurent R n` at `z`. -/
theorem satakeEval_satakeAlgEquiv_symm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n)) (z : Fin n → Sˣ)
    (g : symmetricLaurent R n) :
    satakeEval t n hu z ((satakeAlgEquiv t n hu).symm g) = laurentEval z g.1 := by simp

/-- Weyl invariance of `satakeEval` under permutation of Satake parameters. -/
theorem satakeEval_comp_perm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : Rˣ) (n : ℕ) (hu : IsUnit (poincarePolyUniv t n)) (z : Fin n → Sˣ)
    (w : Equiv.Perm (Fin n)) (f : SphericalHecke t n hu) :
    satakeEval t n hu (z ∘ w) f = satakeEval t n hu z f := by
  rw [satakeEval_apply, satakeEval_apply, ← laurentEval_permActLaurent,
    mem_symmetricLaurent_iff.mp (satakeAlgEquiv t n hu f).2 w]

/-- Bernstein–Schur spherical Hecke element attached to `μ : YoungDiagram` whose Satake
transform is `diagramSchurPoly n R μ`. -/
noncomputable def sphericalSchurOp {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (μ : YoungDiagram) :
    SphericalHecke (q⁻¹) n hu :=
  (satakeAlgEquiv (q⁻¹) n hu).symm ⟨mvToLaurent R n (TauCeti.diagramSchurPoly n R μ),
    mem_symmetricLaurent_iff.mpr fun w ↦ by
      rw [permActLaurent_mvToLaurent, TauCeti.isSymmetric_diagramSchurPoly n R μ w]⟩

/-- Definitional formula for `sphericalSchurOp`. -/
theorem sphericalSchurOp_def {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (μ : YoungDiagram) :
    sphericalSchurOp q hu μ =
      (satakeAlgEquiv (q⁻¹) n hu).symm ⟨mvToLaurent R n (TauCeti.diagramSchurPoly n R μ),
        mem_symmetricLaurent_iff.mpr fun w ↦ by
          rw [permActLaurent_mvToLaurent, TauCeti.isSymmetric_diagramSchurPoly n R μ w]⟩ :=
  by rfl

/-- Satake transform of `sphericalSchurOp q hu μ`. -/
theorem satakeAlgEquiv_sphericalSchurOp {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (μ : YoungDiagram) :
    (satakeAlgEquiv (q⁻¹) n hu (sphericalSchurOp q hu μ) : AddMonoidAlgebra R (Fin n → ℤ)) =
      mvToLaurent R n (TauCeti.diagramSchurPoly n R μ) := by
  rw [sphericalSchurOp_def, AlgEquiv.apply_symm_apply]

/-- Satake eigenvalue of `sphericalSchurOp q hu μ` at `z`. -/
theorem satakeEval_sphericalSchurOp {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (z : Fin n → Rˣ) (μ : YoungDiagram) :
    satakeEval (q⁻¹) n hu z (sphericalSchurOp q hu μ) =
      MvPolynomial.eval (fun i ↦ (z i : R)) (TauCeti.diagramSchurPoly n R μ) := by
  rw [sphericalSchurOp_def, satakeEval_satakeAlgEquiv_symm, laurentEval_mvToLaurent_self]

/-- Normalized double-coset spherical Hecke element `e_0 * X^λ * e_0`. -/
noncomputable def sphericalDoubleCoset {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (lam : Fin n → ℤ) :
    SphericalHecke (q⁻¹) n hu where
  val := satakeIdempotent (q⁻¹) n hu * Xpow (q⁻¹) lam * satakeIdempotent (q⁻¹) n hu
  prop := by simp only [← mul_assoc, satakeIdempotent_mul_self]; simp only [mul_assoc,
    satakeIdempotent_mul_self]

/-- Underlying affine Hecke algebra element of `sphericalDoubleCoset`. -/
theorem sphericalDoubleCoset_val {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (lam : Fin n → ℤ) :
    (sphericalDoubleCoset q hu lam).val =
      satakeIdempotent (q⁻¹) n hu * Xpow (q⁻¹) lam * satakeIdempotent (q⁻¹) n hu := by rfl

/-- Satake transform of `sphericalDoubleCoset q hu lam` for antitone `lam : Fin n → ℤ`. -/
theorem satakeAlgEquiv_sphericalDoubleCoset_of_antitone {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    (satakeAlgEquiv (q⁻¹) n hu (sphericalDoubleCoset q hu lam) :
        AddMonoidAlgebra R (Fin n → ℤ)) =
      ((↑hu.unit⁻¹ : R) * poincarePoly (q⁻¹) (stabilizerGenSet lam)) •
        hallLittlewoodLaurent (q⁻¹) lam := by
  rw [coe_satakeAlgEquiv_apply, sphericalDoubleCoset_val]
  have hval : satakeIdempotent (q⁻¹) n hu * Xpow (q⁻¹) lam * satakeIdempotent (q⁻¹) n hu =
      ((↑hu.unit⁻¹ : R) * poincarePoly (q⁻¹) (stabilizerGenSet lam)) •
        (ofLaurent (q⁻¹) (hallLittlewoodLaurent (q⁻¹) lam) * satakeIdempotent (q⁻¹) n hu) := by
    rw [satakeIdempotent_def, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      ← poincarePoly_smul_hallLittlewoodLaurent_mul_oneZero (t := q⁻¹) lam hlam,
      smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [hval, map_smul, polyProj_ofLaurent_mul, polyProj_satakeIdempotent, mul_one]

/-- Satake eigenvalue of `sphericalDoubleCoset q hu (fun i ↦ (μ.rowLen i : ℤ))`. -/
theorem satakeEval_sphericalDoubleCoset {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (z : Fin n → Rˣ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    satakeEval (q⁻¹) n hu z (sphericalDoubleCoset q hu (fun i : Fin n ↦ (μ.rowLen i : ℤ))) =
      ((↑hu.unit⁻¹ : R) *
          poincarePoly (q⁻¹) (stabilizerGenSet (fun i : Fin n ↦ (μ.rowLen i : ℤ)))) *
        MvPolynomial.eval (fun i ↦ (z i : R))
          (TauCeti.hallLittlewoodP R n μ ((q⁻¹ : Rˣ) : R)) := by
  have hanti : Antitone (fun i : Fin n ↦ (μ.rowLen i : ℤ)) :=
    fun _ _ h ↦ Int.ofNat_le.mpr (μ.rowLen_anti _ _ h)
  rw [satakeEval_apply, satakeAlgEquiv_sphericalDoubleCoset_of_antitone q hu hanti,
    hallLittlewoodLaurent_rowLen_eq_mvPoly_hallLittlewoodP hμ, map_smul,
    laurentEval_mvToLaurent_self, smul_eq_mul]

private lemma ones_parts_sort (r : ℕ) :
    (TauCeti.Nat.Partition.ones r).parts.sort (· ≥ ·) = List.replicate r 1 :=
  List.eq_replicate_iff.mpr
    ⟨by rw [Multiset.length_sort, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate],
     fun _ ha ↦ ((Multiset.mem_replicate).mp (by
       simpa [TauCeti.Nat.Partition.ones_parts] using (Multiset.mem_sort _).mp ha)).2⟩

/-- The column partition `(1^r)` is minimal in the dominance order on `r.Partition`. -/
theorem dominates_ones_iff {r : ℕ} {ν : r.Partition} :
    (TauCeti.Nat.Partition.ones r).Dominates ν ↔ ν = TauCeti.Nat.Partition.ones r := by
  refine ⟨fun hdom ↦ Nat.Partition.sort_parts_injective ?_,
    fun h ↦ h ▸ Nat.Partition.dominates_refl _⟩
  have h1 := Nat.Partition.dominates_iff.mp hdom 1
  have hsort := Multiset.pairwise_sort ν.parts (· ≥ ·)
  have hall : ∀ a ∈ ν.parts.sort (· ≥ ·), a = 1 := fun a ha ↦ by
    have hpos := ν.parts_pos ((Multiset.mem_sort _).mp ha)
    cases hs : ν.parts.sort (· ≥ ·) with
    | nil => simp [hs] at ha
    | cons m l =>
      have ham : a ≤ m := (List.mem_cons.mp (hs ▸ ha)).elim (·.le)
        (fun hl ↦ (List.pairwise_cons.mp (hs ▸ hsort)).1 a hl)
      rw [hs, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
        ones_parts_sort] at h1
      have htake : (List.take 1 (List.replicate r 1)).sum ≤ 1 := by cases r <;> simp
      omega
  have hsum := Nat.Partition.sum_sort_parts ν
  have hlen : (ν.parts.sort (· ≥ ·)).length = r := by
    have : (ν.parts.sort (· ≥ ·)).sum = (ν.parts.sort (· ≥ ·)).length := by
      simpa using List.sum_eq_length_nsmul _ 1 hall
    omega
  change ν.parts.sort (· ≥ ·) = (TauCeti.Nat.Partition.ones r).parts.sort (· ≥ ·)
  rw [ones_parts_sort, List.eq_replicate_iff]; exact ⟨hlen, hall⟩

/-- For `(1^r)` (`r ≤ n`), `hallLittlewoodP` equals `schurPoly` for ALL `t : R`. -/
theorem hallLittlewoodP_ones_eq_schurPoly (R : Type*) [CommRing R] {n r : ℕ} (hr : r ≤ n)
    (t : R) :
    TauCeti.hallLittlewoodP R n (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) t =
      TauCeti.schurPoly (Fin n) R (TauCeti.Nat.Partition.ones r) := by
  let μ₀ := TauCeti.Nat.Partition.ones r
  let μ : {ξ : r.Partition // ξ.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨μ₀, by simpa [μ₀, TauCeti.Nat.Partition.ones_parts] using hr⟩
  suffices h : (⟨TauCeti.hallLittlewoodP R n (YoungDiagram.ofPartition μ₀) t,
      TauCeti.hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ₀ t⟩ :
      TauCeti.symmetricHomogeneousSubmodule (Fin n) R r) = TauCeti.schurPolyBasis (Fin n) R r μ by
    simpa [TauCeti.coe_schurPolyBasis] using congrArg Subtype.val h
  refine (TauCeti.schurPolyBasis (Fin n) R r).repr.injective (Finsupp.ext fun ν ↦ ?_)
  rw [Module.Basis.repr_self, Finsupp.single_apply]; by_cases hν : μ = ν
  · subst hν; rw [ite_eq_left rfl]; exact TauCeti.schurPolyBasis_repr_hallLittlewoodP_self μ t
  · rw [ite_eq_right (fun h ↦ absurd h hν)]
    exact TauCeti.schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates μ ν t
      (fun hdom ↦ hν (Subtype.ext (dominates_ones_iff.mp hdom).symm))

private theorem ofPartition_ones_eq_singleCol (r : ℕ) :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r) = TauCeti.singleCol r := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have hget := congrArg (fun l : List ℕ ↦ l.getD i 0)
    ((YoungDiagram.rowLens_ofPartition_eq_sort_parts _).trans (ones_parts_sort r))
  rw [YoungDiagram.getD_rowLens] at hget; rw [hget, TauCeti.rowLen_singleCol]
  by_cases hi : i < r <;> simp [hi]

/-- For `r ≤ n` and any `t : R`, `hallLittlewoodP`, `schurPoly`, and `esymm` coincide on `(1^r)`. -/
theorem hallLittlewoodP_ones_eq_esymm (R : Type*) [CommRing R] {n r : ℕ} (hr : r ≤ n) (t : R) :
    TauCeti.hallLittlewoodP R n (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) t =
      MvPolynomial.esymm (Fin n) R r ∧
      TauCeti.schurPoly (Fin n) R (TauCeti.Nat.Partition.ones r) =
        MvPolynomial.esymm (Fin n) R r := by
  have h2 : TauCeti.hallLittlewoodP R n
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) t =
      MvPolynomial.esymm (Fin n) R r := by
    rw [ofPartition_ones_eq_singleCol, TauCeti.hallLittlewoodP_singleCol]
  exact ⟨h2, (hallLittlewoodP_ones_eq_schurPoly R hr t).symm.trans h2⟩

/-- **Spherical Hecke–Satake Schur Eigenvalue Theorem**: relates `SphericalHecke` and
`satakeAlgEquiv` to `satakeEval` on `sphericalSchurOp`, `sphericalDoubleCoset`, and `(1^r)`. -/
theorem iwahoriSphericalHecke_satakeSchur_eigenvalue {S : Type*} [CommRing S] {n : ℕ}
    (q : Sˣ) (hu : IsUnit (poincarePolyUniv (q⁻¹) n)) (z : Fin n → Sˣ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {r : ℕ} (hr : r ≤ n) (t : S) :
    satakeEval (q⁻¹) n hu z (sphericalSchurOp q hu μ) =
        MvPolynomial.eval (fun i ↦ (z i : S)) (TauCeti.diagramSchurPoly n S μ) ∧
      satakeEval (q⁻¹) n hu z (sphericalDoubleCoset q hu (fun i ↦ (μ.rowLen i : ℤ))) =
        ((↑hu.unit⁻¹ : S) *
            poincarePoly (q⁻¹) (stabilizerGenSet (fun i : Fin n ↦ (μ.rowLen i : ℤ)))) *
          MvPolynomial.eval (fun i ↦ (z i : S))
            (TauCeti.hallLittlewoodP S n μ ((q⁻¹ : Sˣ) : S)) ∧
      (TauCeti.hallLittlewoodP S n (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) t =
          TauCeti.schurPoly (Fin n) S (TauCeti.Nat.Partition.ones r) ∧
        TauCeti.schurPoly (Fin n) S (TauCeti.Nat.Partition.ones r) =
          MvPolynomial.esymm (Fin n) S r) ∧
      TauCeti.hallLittlewoodP S n (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) 0 =
        MvPolynomial.esymm (Fin n) S r :=
  ⟨satakeEval_sphericalSchurOp q hu z μ, satakeEval_sphericalDoubleCoset q hu z hμ,
    ⟨hallLittlewoodP_ones_eq_schurPoly S hr t, (hallLittlewoodP_ones_eq_esymm S hr t).2⟩,
    (hallLittlewoodP_ones_eq_esymm S hr 0).1⟩

end SatakeEvaluation

/-! ### 2. Canonical Torus/Compact Bridges, Macdonald Spherical Function, and $K_0$-Averaging -/

section MacdonaldSpherical

/-- `TauCeti.diagGL` at uniformizer powers agrees with `Matrix.GeneralLinearGroup.cartanDiag`. -/
theorem diagGL_zpow_eq_cartanDiag {F : Type*} [Field F] {n : ℕ} (ϖ : Fˣ) (μ : Fin n → ℤ) :
    TauCeti.diagGL (fun i ↦ ϖ ^ μ i) =
      Matrix.GeneralLinearGroup.cartanDiag ϖ (Multiplicative.ofAdd μ) := by
  ext i j
  rw [TauCeti.diagGL_coe, Matrix.GeneralLinearGroup.coe_cartanDiag]
  simp [Matrix.diagonal_apply]

/-- Borel modular half-exponent $\langle 2\rho, \mu \rangle = \sum_{i < j} (\mu_i - \mu_j)$. -/
def borelHalfWeight {n : ℕ} (μ : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (μ i - μ j)

/-- Definitional sum formula for `borelHalfWeight`. -/
theorem borelHalfWeight_def {n : ℕ} (μ : Fin n → ℤ) :
    borelHalfWeight μ = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (μ i - μ j) := by rfl

/-- Constant shifts leave `borelHalfWeight` invariant. -/
theorem borelHalfWeight_add_const {n : ℕ} (μ : Fin n → ℤ) (k : ℤ) :
    borelHalfWeight (fun i ↦ μ i + k) = borelHalfWeight μ := by simp [borelHalfWeight_def]

/-- `borelHalfWeight μ` is nonnegative for every antitone weight `μ`. -/
theorem borelHalfWeight_nonneg_of_antitone {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ) :
    0 ≤ borelHalfWeight μ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ hj ↦
    sub_nonneg.mpr (hμ (Finset.mem_Ioi.mp hj).le)

/-- `borelHalfWeight` expressed as $\sum_{k=0}^{n-1} (n - 1 - 2k) \mu_k$. -/
theorem borelHalfWeight_eq_sum_rho {n : ℕ} (μ : Fin n → ℤ) :
    borelHalfWeight μ = ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * μ k := by
  rw [borelHalfWeight_def]; simp only [Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, μ i) =
      ∑ k : Fin n, ((n : ℤ) - 1 - (k : ℤ)) * μ k := Finset.sum_congr rfl fun i _ ↦ by
    have hn : 1 ≤ n := by have := i.isLt; omega
    rw [Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub hn]
    push_cast; ring
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, μ j) = ∑ k : Fin n, (k : ℤ) * μ k := by
    have h1' : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, μ j) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then μ j else 0 := Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_filter (· > i) μ).symm ▸ Finset.sum_congr (by ext; simp) (fun _ _ ↦ rfl)
    have h2' : (∑ j : Fin n, ∑ _i ∈ Finset.Iio j, μ j) =
        ∑ j : Fin n, ∑ i : Fin n, if i < j then μ j else 0 := Finset.sum_congr rfl fun j _ ↦
      (Finset.sum_filter (· < j) (fun _ ↦ μ j)).symm ▸ Finset.sum_congr (by ext; simp)
        (fun _ _ ↦ rfl)
    rw [h1', Finset.sum_comm, ← h2']
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma prod_zpow_eq {R ι : Type*} [Field R] {a : R} (ha : a ≠ 0) (s : Finset ι)
    (f : ι → ℤ) : (∏ k ∈ s, a ^ f k) = a ^ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Exact evaluation of `JacquetShalika.glBorelModularChar` on `fun i ↦ ϖ ^ μ i`. -/
theorem glBorelModularChar_diagUnit_zpow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (μ : Fin n → ℤ) :
    (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ μ i) : ℝ) =
      (Nat.card 𝓀[F] : ℝ) ^ (-borelHalfWeight μ) := by
  rw [JacquetShalika.glBorelModularChar_def]; simp_rw [NNReal.coe_prod]
  have hterm (i j : Fin n) :
      (((TauCeti.normalizedAbsoluteValue F
          (((ϖ ^ μ i : Fˣ) : F) / ((ϖ ^ μ j : Fˣ) : F)) : ℚ≥0) : ℝ≥0) : ℝ) =
        (Nat.card 𝓀[F] : ℝ) ^ (-(μ i - μ j)) := by
    have hcoe : ((ϖ ^ μ i : Fˣ) : F) / ((ϖ ^ μ j : Fˣ) : F) = ((ϖ ^ (μ i - μ j) : Fˣ) : F) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg, Units.val_mul, Units.val_inv_eq_inv_val,
        div_eq_mul_inv]
    rw [hcoe, TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd]
    push_cast; rfl
  have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (((TauCeti.normalizedAbsoluteValue F
          (((ϖ ^ μ i : Fˣ) : F) / ((ϖ ^ μ j : Fˣ) : F)) : ℚ≥0) : ℝ≥0) : ℝ)) =
      ∏ i : Fin n, (Nat.card 𝓀[F] : ℝ) ^ (∑ j ∈ Finset.Ioi i, -(μ i - μ j)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [show Finset.univ.filter (fun j : Fin n ↦ i < j) = Finset.Ioi i from by ext j; simp,
        ← prod_zpow_eq hq0]
      exact Finset.prod_congr rfl fun j _ ↦ hterm i j
  rw [hprod, prod_zpow_eq hq0, borelHalfWeight_def]
  congr 1; simp_rw [Finset.sum_neg_distrib]

/-- Bridge equating `Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ μ i))` in `ℂ`
with `CasselmanShalika.modularHalfChar F n (Multiplicative.ofAdd μ)`. -/
theorem sqrt_glBorelModularChar_diagUnit_zpow_eq_modularHalfChar {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (μ : Fin n → ℤ) :
    (Real.sqrt (JacquetShalika.glBorelModularChar F (fun i ↦ ϖ ^ μ i) : ℝ) : ℂ) =
      (CasselmanShalika.modularHalfChar F n (Multiplicative.ofAdd μ) : ℂ) := by
  rw [glBorelModularChar_diagUnit_zpow hϖ, CasselmanShalika.modularHalfChar_apply]
  have hpos : (0 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) := Nat.cast_nonneg _
  have hsum : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd (Multiplicative.ofAdd μ) i -
          Multiplicative.toAdd (Multiplicative.ofAdd μ) j)) = borelHalfWeight μ := by
    rw [borelHalfWeight_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show Finset.univ.filter (i < ·) = Finset.Ioi i from by ext; simp]; simp
  rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos,
    ← Complex.ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos]
  congr 2; ring

/-- Nonvanishing of `poincarePolyUniv ((Nat.card 𝓀[F] : ℂ)⁻¹) n` over `ℂ`. -/
theorem poincarePolyUniv_inv_natCard_residueField_ne_zero (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    poincarePolyUniv (Units.mk0 (Nat.card 𝓀[F] : ℂ)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))⁻¹ n ≠ 0 := by
  rw [poincarePolyUniv_eq_qFactorial, QAnalogue.qFactorial_def]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  have hreal : (0 : ℝ) < QAnalogue.qInt (Nat.card 𝓀[F] : ℝ)⁻¹ (k + 1) := by
    rw [QAnalogue.qInt_def]
    exact Finset.sum_pos (fun i _ ↦ pow_pos (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) i)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hcast : QAnalogue.qInt ((Units.mk0 (Nat.card 𝓀[F] : ℂ)
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))⁻¹ : ℂˣ).1 (k + 1) =
      ((QAnalogue.qInt (Nat.card 𝓀[F] : ℝ)⁻¹ (k + 1) : ℝ) : ℂ) := by
    rw [QAnalogue.qInt_def, QAnalogue.qInt_def]; push_cast; rfl
  rw [hcast]; exact Complex.ofReal_ne_zero.mpr hreal.ne'

/-- **Macdonald spherical function** $\Phi_z(\varpi^\mu)$ defined via the Satake evaluation of
the normalized double-coset spherical Hecke operator `sphericalDoubleCoset (qSqrt ^ 2) hu μ`. -/
noncomputable def macdonaldSphericalFunction {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n))
    (z : Fin n → Rˣ) (μ : YoungDiagram) : R :=
  ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : Rˣ) : R) *
    satakeEval ((qSqrt ^ 2)⁻¹) n hu z
      (sphericalDoubleCoset (qSqrt ^ 2) hu (fun i : Fin n ↦ (μ.rowLen i : ℤ)))

/-- Definitional unfolding of `macdonaldSphericalFunction`. -/
theorem macdonaldSphericalFunction_def {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n))
    (z : Fin n → Rˣ) (μ : YoungDiagram) :
    macdonaldSphericalFunction qSqrt hu z μ =
      ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : Rˣ) : R) *
        satakeEval ((qSqrt ^ 2)⁻¹) n hu z
          (sphericalDoubleCoset (qSqrt ^ 2) hu (fun i : Fin n ↦ (μ.rowLen i : ℤ))) := by rfl

/-- Explicit Hall–Littlewood expression derived for `macdonaldSphericalFunction`. -/
theorem macdonaldSphericalFunction_eq_hallLittlewood {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n))
    (z : Fin n → Rˣ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    macdonaldSphericalFunction qSqrt hu z μ =
      ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : Rˣ) : R) *
        (((↑hu.unit⁻¹ : R) *
            poincarePoly ((qSqrt ^ 2)⁻¹) (stabilizerGenSet (fun i : Fin n ↦ (μ.rowLen i : ℤ)))) *
          MvPolynomial.eval (fun i : Fin n ↦ (z i : R))
            (TauCeti.hallLittlewoodP R n μ (((qSqrt ^ 2)⁻¹ : Rˣ) : R))) := by
  rw [macdonaldSphericalFunction_def, satakeEval_sphericalDoubleCoset (qSqrt ^ 2) hu z hμ]

/-- **Macdonald spherical function formula**: Hall–Littlewood expression and cleared-denominator
Weyl-group symmetrization identity over any commutative ring `R`. -/
theorem macdonaldSphericalFunction_hallLittlewood_eq {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n))
    (z : Fin n → Rˣ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (macdonaldSphericalFunction qSqrt hu z μ =
        ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : Rˣ) : R) *
          (((↑hu.unit⁻¹ : R) *
              poincarePoly ((qSqrt ^ 2)⁻¹)
                (stabilizerGenSet (fun i : Fin n ↦ (μ.rowLen i : ℤ)))) *
            MvPolynomial.eval (fun i : Fin n ↦ (z i : R))
              (TauCeti.hallLittlewoodP R n μ (((qSqrt ^ 2)⁻¹ : Rˣ) : R)))) ∧
      (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n *
          MvPolynomial.eval (fun i : Fin n ↦ (z i : R))
            (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) *
          macdonaldSphericalFunction qSqrt hu z μ =
        ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : Rˣ) : R) *
          ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : ℤ) •
            ((∏ i : Fin n, (z (w i) : R) ^ μ.rowLen i) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                ((z (w i) : R) - (((qSqrt ^ 2)⁻¹ : Rˣ) : R) * (z (w j) : R)))) := by
  refine ⟨macdonaldSphericalFunction_eq_hallLittlewood qSqrt hu z hμ, ?_⟩
  have hpoinc : poincarePoly ((qSqrt ^ 2)⁻¹)
        (stabilizerGenSet (fun i : Fin n ↦ (μ.rowLen i : ℤ))) =
      TauCeti.hlMultiplicity R n μ (((qSqrt ^ 2)⁻¹ : Rˣ) : R) := by
    have hp := poincarePoly_stabilizerGenSet_eq_hlMultiplicity ((qSqrt ^ 2)⁻¹)
      (fun i : Fin n ↦ μ.rowLen i) (fun _ _ h ↦ μ.rowLen_anti _ _ h)
    rwa [YoungDiagram.ofRowLensFin_rowLen μ hμ] at hp
  have hhl := congrArg (MvPolynomial.eval (fun i : Fin n ↦ (z i : R)))
    (TauCeti.hlMultiplicity_mul_alternant_mul_hallLittlewoodP R hμ (((qSqrt ^ 2)⁻¹ : Rˣ) : R))
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, TauCeti.hlSymmetrizer_def,
    TauCeti.skewSymmetrize_def, map_sum] at hhl
  have hrhs : (∑ w : Equiv.Perm (Fin n), MvPolynomial.eval (fun i : Fin n ↦ (z i : R))
        (Equiv.Perm.sign w • MvPolynomial.rename w
          ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ μ.rowLen i) *
            TauCeti.hlKernel n (((qSqrt ^ 2)⁻¹ : Rˣ) : R)))) =
      ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : ℤ) •
        ((∏ i : Fin n, (z (w i) : R) ^ μ.rowLen i) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((z (w i) : R) - (((qSqrt ^ 2)⁻¹ : Rˣ) : R) * (z (w j) : R))) :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [Units.smul_def, map_zsmul, MvPolynomial.eval_rename, map_mul, map_prod,
        TauCeti.hlKernel_def, map_prod]
      congr 2 <;> exact Finset.prod_congr rfl fun i _ ↦ by simp [Function.comp_def]
  rw [macdonaldSphericalFunction_eq_hallLittlewood qSqrt hu z hμ, hpoinc]
  have hcalc : poincarePolyUniv ((qSqrt ^ 2)⁻¹) n * (↑hu.unit⁻¹ : R) = 1 := by simp
  linear_combination (norm := ring)
    ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : Rˣ) : R) *
      (MvPolynomial.eval (fun i ↦ (z i : R))
        (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) *
        TauCeti.hlMultiplicity R n μ (((qSqrt ^ 2)⁻¹ : Rˣ) : R) *
        MvPolynomial.eval (fun i ↦ (z i : R))
          (TauCeti.hallLittlewoodP R n μ (((qSqrt ^ 2)⁻¹ : Rˣ) : R)) * hcalc + hhl.trans hrhs)

/-- Local-field spherical $K_0$-orbit average of the canonical unramified spherical vector
`CasselmanShalika.sphericalVector F n z` over left cosets in `K₀ g K₀ / K₀`. -/
noncomputable def localFieldSphericalAvg (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (z : Fin n → ℂˣ)
    (g : GL (Fin n) F) : ℂ :=
  ((HeckeCoset.smulOrbit (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
      ⟨g, Submonoid.mem_top g⟩ 1).card : ℂ)⁻¹ *
    (CasselmanShalika.heckeAction
      (HeckeCosetModule.single ℂ
        (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩) 1)
      ⟨(CasselmanShalika.sphericalVector F n z).1,
        CasselmanShalika.sphericalVector_mem_rightKInvariant F n z⟩).1 1

/-- Definitional formula for `localFieldSphericalAvg`. -/
theorem localFieldSphericalAvg_def (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (z : Fin n → ℂˣ)
    (g : GL (Fin n) F) :
    localFieldSphericalAvg F n z g =
      ((HeckeCoset.smulOrbit (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
          ⟨g, Submonoid.mem_top g⟩ 1).card : ℂ)⁻¹ *
        (CasselmanShalika.heckeAction
          (HeckeCosetModule.single ℂ
            (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
              (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
              ⟨g, Submonoid.mem_top g⟩) 1)
          ⟨(CasselmanShalika.sphericalVector F n z).1,
            CasselmanShalika.sphericalVector_mem_rightKInvariant F n z⟩).1 1 := by rfl

/-- `K₀`-biinvariance of `localFieldSphericalAvg F n z` on
`Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]`. -/
theorem localFieldSphericalAvg_biinvariant (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (z : Fin n → ℂˣ)
    {k₁ k₂ : GL (Fin n) F}
    (hk₁ : k₁ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
    (hk₂ : k₂ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
    (g : GL (Fin n) F) :
    localFieldSphericalAvg F n z (k₁ * g * k₂) = localFieldSphericalAvg F n z g := by
  let K₀ := Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]
  have hmk : HeckeCoset.mk K₀ K₀ ⟨k₁ * g * k₂, Submonoid.mem_top _⟩ =
      HeckeCoset.mk K₀ K₀ ⟨g, Submonoid.mem_top g⟩ :=
    HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩)
  have horb := HeckeCoset.smulOrbit_congr_left (1 : (⊤ : Submonoid (GL (Fin n) F))) hmk
  rw [localFieldSphericalAvg_def, localFieldSphericalAvg_def, horb, hmk]

/-- Evaluation of `localFieldSphericalAvg F n z g` via the Satake character `glSatakeChar F z`. -/
theorem localFieldSphericalAvg_eq_glSatakeChar (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (z : Fin n → ℂˣ)
    (g : GL (Fin n) F) :
    localFieldSphericalAvg F n z g =
      ((HeckeCoset.smulOrbit (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
          ⟨g, Submonoid.mem_top g⟩ 1).card : ℂ)⁻¹ *
        CasselmanShalika.glSatakeChar F z
          (HeckeCosetModule.single ℂ
            (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
              (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
              ⟨g, Submonoid.mem_top g⟩) 1) := by
  rw [localFieldSphericalAvg_def, CasselmanShalika.heckeAction_sphericalVector]
  simp [Pi.smul_apply, smul_eq_mul, CasselmanShalika.sphericalVector_one]

private lemma invCount_insert_last_map {n : ℕ} (S : Finset (Fin n)) :
    CasselmanShalika.invCount (insert (Fin.last n) (S.map Fin.castSuccEmb)) =
      CasselmanShalika.invCount S := by
  rw [CasselmanShalika.invCount_def, CasselmanShalika.invCount_def]; symm
  refine Finset.card_bij (fun p _ ↦ (Fin.castSucc p.1, Fin.castSucc p.2)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
      (Fin.castSucc_injective n (congrArg Prod.snd h))) (fun p hp ↦ ?_)
  · obtain ⟨hlt, h1, h2⟩ := CasselmanShalika.mem_invPairs.mp hp
    refine CasselmanShalika.mem_invPairs.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt,
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p.1, h1, rfl⟩), fun hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hm with heq | hm'
    · exact Nat.ne_of_lt p.2.isLt (congrArg Fin.val heq)
    · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hm'
      exact h2 (Fin.castSucc_injective n hbeq ▸ hb)
  · obtain ⟨hlt, h1, h2⟩ := CasselmanShalika.mem_invPairs.mp hp
    have h2' : p.2 ≠ Fin.last n := fun heq ↦ h2 (heq ▸ Finset.mem_insert_self _ _)
    have h1' : p.1 ≠ Fin.last n := fun heq ↦ not_lt_of_ge (Fin.le_last p.2) (heq ▸ hlt)
    obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp ((Finset.mem_insert.mp h1).resolve_left h1')
    have hlt_n : (p.2 : ℕ) < n :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt) fun e ↦ h2' (Fin.ext e)
    exact ⟨(a, ⟨p.2.1, hlt_n⟩), CasselmanShalika.mem_invPairs.mpr ⟨Fin.lt_def.mpr
      ((congrArg Fin.val haeq).trans_lt (Fin.lt_def.mp hlt)), ha, fun hb ↦ h2
        (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨p.2.1, hlt_n⟩, hb, Fin.ext rfl⟩))⟩,
      Prod.ext haeq (Fin.ext rfl)⟩

private lemma invCount_map_castSucc {n : ℕ} (S : Finset (Fin n)) :
    CasselmanShalika.invCount (S.map Fin.castSuccEmb) = CasselmanShalika.invCount S + S.card := by
  classical
  rw [CasselmanShalika.invCount_def, ← Finset.card_filter_add_card_filter_not
      (s := CasselmanShalika.invPairs (S.map Fin.castSuccEmb)) (fun p ↦ p.2 ≠ Fin.last n),
    CasselmanShalika.invCount_def]; congr 1 <;> symm
  · refine Finset.card_bij (fun p _ ↦ (Fin.castSucc p.1, Fin.castSucc p.2)) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
        (Fin.castSucc_injective n (congrArg Prod.snd h))) (fun p hp ↦ ?_)
    · obtain ⟨hlt, h1, h2⟩ := CasselmanShalika.mem_invPairs.mp hp
      exact Finset.mem_filter.mpr ⟨CasselmanShalika.mem_invPairs.mpr
        ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, Finset.mem_map.mpr ⟨p.1, h1, rfl⟩, fun hm ↦ by
          obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hm
          exact h2 (Fin.castSucc_injective n hbeq ▸ hb)⟩,
        fun hl ↦ Nat.ne_of_lt p.2.isLt (congrArg Fin.val hl)⟩
    · obtain ⟨hinv, hj_ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hlt, h1, h2⟩ := CasselmanShalika.mem_invPairs.mp hinv
      have hj_lt : (p.2 : ℕ) < n :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt) fun e ↦ hj_ne (Fin.ext e)
      obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp h1
      exact ⟨(a, ⟨p.2.1, hj_lt⟩), CasselmanShalika.mem_invPairs.mpr ⟨Fin.lt_def.mpr
        ((congrArg Fin.val haeq).trans_lt (Fin.lt_def.mp hlt)), ha,
        fun hb ↦ h2 (Finset.mem_map.mpr ⟨⟨p.2.1, hj_lt⟩, hb, Fin.ext rfl⟩)⟩,
        Prod.ext haeq (Fin.ext rfl)⟩
  · refine Finset.card_bij (fun a _ ↦ (Fin.castSucc a, Fin.last n))
      (fun a ha ↦ Finset.mem_filter.mpr ⟨CasselmanShalika.mem_invPairs.mpr
        ⟨Fin.lt_def.mpr a.isLt, Finset.mem_map.mpr ⟨a, ha, rfl⟩, fun hm ↦ by
          obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hm
          exact Nat.ne_of_lt b.isLt (congrArg Fin.val hb)⟩, not_not.mpr rfl⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n (congrArg Prod.fst h)) (fun p hp ↦ ?_)
    obtain ⟨hinv, hl⟩ := Finset.mem_filter.mp hp; rw [not_not] at hl
    obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp (CasselmanShalika.mem_invPairs.mp hinv).2.1
    exact ⟨a, ha, Prod.ext haeq hl.symm⟩

private lemma preimageCastSucc_eq {n : ℕ} (T : Finset (Fin (n + 1))) :
    let S' := Finset.univ.filter fun a : Fin n ↦ Fin.castSucc a ∈ T
    (Fin.last n ∉ T → S'.map Fin.castSuccEmb = T) ∧
      (Fin.last n ∈ T → insert (Fin.last n) (S'.map Fin.castSuccEmb) = T) := by
  intro S'
  have hcast : ∀ x : Fin (n + 1), x ≠ Fin.last n → ∃ a : Fin n, Fin.castSucc a = x := fun x hx ↦
    ⟨⟨x.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) fun e ↦ hx (Fin.ext e)⟩, Fin.ext rfl⟩
  refine ⟨fun hnot ↦ ?_, fun hmem ↦ ?_⟩ <;> ext x <;> by_cases hx : x = Fin.last n
  · subst hx; simp [hnot]
  · obtain ⟨a, rfl⟩ := hcast x hx; simp [S']
  · subst hx; simp [hmem]
  · obtain ⟨a, rfl⟩ := hcast x hx
    simp [S', show Fin.castSucc a ≠ Fin.last n from
      fun e ↦ Nat.ne_of_lt a.isLt (congrArg Fin.val e)]

/-- Evaluation of the inversion-count generating polynomial $\sum_{|S|=r} q^{\mathrm{inv}(S)}$
on `Finset.powersetCard r Finset.univ` as the $q$-binomial coefficient `QAnalogue.qBinom q n r`. -/
theorem sum_pow_invCount_eq_qBinom {R : Type*} [CommSemiring R] (q : R) (n r : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, q ^ CasselmanShalika.invCount S =
      QAnalogue.qBinom q n r := by
  classical
  induction n generalizing r with
  | zero => cases r with
    | zero => simp [CasselmanShalika.invCount_def, CasselmanShalika.invPairs_def]
    | succ k =>
      have hempty : (Finset.univ : Finset (Fin 0)).powersetCard (k + 1) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
          have := (Finset.mem_powersetCard.mp hS).2
          have := Finset.card_le_univ S; simp_all
      rw [hempty, Finset.sum_empty, QAnalogue.qBinom_zero_left_succ]
  | succ n ih => cases r with
    | zero => simp [CasselmanShalika.invCount_def, CasselmanShalika.invPairs_def]
    | succ k =>
      rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1)) (Fin.last n ∈ ·),
        QAnalogue.qBinom_succ_succ]
      conv_rhs => rw [add_comm]
      have hnot_last : ∀ S : Finset (Fin n), Fin.last n ∉ S.map Fin.castSuccEmb :=
        fun S hm ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm; exact Nat.ne_of_lt a.isLt (congrArg Fin.val ha)
      congr 1
      · rw [← ih k]; symm
        refine Finset.sum_bij (fun S _ ↦ insert (Fin.last n) (S.map Fin.castSuccEmb))
          (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (hnot_last S), Finset.card_map,
              (Finset.mem_powersetCard.mp hS).2]⟩, Finset.mem_insert_self _ _⟩)
          (fun _ _ _ _ h ↦ by
            ext i; simpa [show Fin.castSucc i ≠ Fin.last n from
              fun e ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val e)] using
              congrArg (Fin.castSucc i ∈ ·) h)
          (fun T hT ↦ by
            obtain ⟨hT_pow, hlast⟩ := Finset.mem_filter.mp hT
            have heq := (preimageCastSucc_eq T).2 hlast
            have hc := congrArg Finset.card heq
            rw [Finset.card_insert_of_notMem (hnot_last _), Finset.card_map,
              (Finset.mem_powersetCard.mp hT_pow).2] at hc
            exact ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩, heq⟩)
          (fun S _ ↦ by rw [invCount_insert_last_map])
      · rw [← ih (k + 1), Finset.mul_sum]; symm
        refine Finset.sum_bij (fun S _ ↦ S.map Fin.castSuccEmb)
          (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2]⟩, hnot_last S⟩)
          (fun _ _ _ _ h ↦ by ext i; simpa using congrArg (Fin.castSucc i ∈ ·) h)
          (fun T hT ↦ by
            obtain ⟨hT_pow, hnot⟩ := Finset.mem_filter.mp hT
            have heq := (preimageCastSucc_eq T).1 hnot
            exact ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [← Finset.card_map Fin.castSuccEmb, heq,
                (Finset.mem_powersetCard.mp hT_pow).2]⟩, heq⟩)
          (fun S hS ↦ by
            rw [invCount_map_castSucc, (Finset.mem_powersetCard.mp hS).2, pow_add, pow_add]; ring)

/-- Cardinality of the left-coset orbit of the `r`-th fundamental spherical Hecke coset as
`QAnalogue.qBinom (Nat.card 𝓀[F]) n r`. -/
theorem card_smulOrbit_fundamentalHecke_eq_qBinom {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n r : ℕ} (hr : r ≤ n) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) :
    (HeckeCoset.smulOrbit (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
      ⟨Matrix.GeneralLinearGroup.cartanDiag ϖ (CasselmanShalika.fundamentalCoweight n r).val,
        Submonoid.mem_top _⟩ 1).card = QAnalogue.qBinom (Nat.card 𝓀[F]) n r := by
  rw [CasselmanShalika.card_smulOrbit_fundamentalHecke hr hϖ, sum_pow_invCount_eq_qBinom]

private lemma qBinom_inv_eq {R : Type*} [CommRing R] (q : Rˣ) :
    ∀ (n r : ℕ), r ≤ n →
      QAnalogue.qBinom ((q⁻¹ : Rˣ) : R) n r =
        ((q ^ (-((r * (n - r) : ℕ) : ℤ)) : Rˣ) : R) * QAnalogue.qBinom (q : R) n r := by
  intro n; induction n with
  | zero => intro r hr; obtain rfl : r = 0 := Nat.le_zero.mp hr; simp
  | succ n ih => intro r hr; cases r with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hr) with rfl | hklt
      · simp [QAnalogue.qBinom_self]
      · rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ',
          ih (k + 1) hklt, ih k (Nat.le_of_lt hklt), mul_add]
        have h1 : (((q⁻¹ : Rˣ) : R) ^ (k + 1)) *
              ((q ^ (-(((k + 1) * (n - (k + 1)) : ℕ) : ℤ)) : Rˣ) : R) =
            ((q ^ (-(((k + 1) * (n + 1 - (k + 1)) : ℕ) : ℤ)) : Rˣ) : R) := by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, inv_zpow, ← zpow_neg, ← Units.val_mul,
            ← zpow_add]
          congr 2; rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega]; push_cast; ring
        have h2 : ((q ^ (-((k * (n - k) : ℕ) : ℤ)) : Rˣ) : R) =
            ((q ^ (-(((k + 1) * (n + 1 - (k + 1)) : ℕ) : ℤ)) : Rˣ) : R) * ((q : R) ^ (n - k)) := by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
          congr 2; rw [show n + 1 - (k + 1) = n - k by omega]; push_cast; ring
        rw [← mul_assoc, h1, h2]; ring

private lemma card_filter_lt_eq {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  exact Finset.card_bij (fun i _ ↦ (i : ℕ))
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

private lemma borelHalfWeight_singleCol {n r : ℕ} (hr : r ≤ n) :
    borelHalfWeight (fun i : Fin n ↦ ((TauCeti.singleCol r).rowLen i : ℤ)) =
      ((r * (n - r) : ℕ) : ℤ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ (i : ℕ) < r
  have hnoninv : CasselmanShalika.nonInvCount S = 0 := by
    rw [CasselmanShalika.nonInvCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨hlt, ha, hb⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    dsimp only at hlt ha hb; exact absurd (Fin.lt_def.mp hlt) (by omega)
  have hinv : CasselmanShalika.invCount S = r * (n - r) := by
    have h := CasselmanShalika.invCount_add_nonInvCount S
    rwa [hnoninv, add_zero, card_filter_lt_eq hr] at h
  have hsum := CasselmanShalika.sum_sub_indicatorCoweight S
  rw [hinv, hnoninv, Nat.cast_zero, sub_zero] at hsum; rw [borelHalfWeight_def, ← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [CasselmanShalika.toAdd_indicatorCoweight, TauCeti.rowLen_singleCol, S,
    Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp

private lemma colLen_singleCol (r : ℕ) : (TauCeti.singleCol r).colLen 0 = r := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (r - 1, 0) ∈ TauCeti.singleCol r := YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [TauCeti.rowLen_singleCol]; simp [show r - 1 < r by omega])
    have := YoungDiagram.mem_iff_lt_colLen.mp hm; omega
  · have hm : (r, 0) ∈ TauCeti.singleCol r := YoungDiagram.mem_iff_lt_colLen.mpr hgt
    have := YoungDiagram.mem_iff_lt_rowLen.mp hm
    rw [TauCeti.rowLen_singleCol] at this; simp at this

private lemma hlMultiplicity_singleCol (R : Type*) [CommRing R] {n r : ℕ} (hr : r ≤ n) (t : R) :
    TauCeti.hlMultiplicity R n (TauCeti.singleCol r) t =
      QAnalogue.qFactorial t r * QAnalogue.qFactorial t (n - r) := by
  have hmult1 : TauCeti.hlPartMult n (TauCeti.singleCol r) 1 = r := by
    rw [TauCeti.hlPartMult_def, show (Finset.univ.filter fun i : Fin n ↦
        (TauCeti.singleCol r).rowLen i = 1) =
        Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.rowLen_singleCol]
      split_ifs <;> simp_all, card_filter_lt_eq hr]
  have hmult0 : TauCeti.hlPartMult n (TauCeti.singleCol r) 0 = n - r := by
    rw [TauCeti.hlPartMult_def, show (Finset.univ.filter fun i : Fin n ↦
        (TauCeti.singleCol r).rowLen i = 0) =
        (Finset.univ.filter fun i : Fin n ↦ (TauCeti.singleCol r).rowLen i = 1)ᶜ from by
      ext i; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        TauCeti.rowLen_singleCol]; split_ifs <;> simp,
      Finset.card_compl, Fintype.card_fin, ← TauCeti.hlPartMult_def, hmult1]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hrow0 : (TauCeti.singleCol 0).rowLen 0 = 0 := by rw [TauCeti.rowLen_singleCol]; simp
    rw [TauCeti.hlMultiplicity_def, hrow0, zero_add, Finset.prod_range_one, hmult0,
      QAnalogue.qFactorial_zero, one_mul]
  · have hrow0 : (TauCeti.singleCol r).rowLen 0 = 1 := by simp [TauCeti.rowLen_singleCol, hrpos]
    rw [TauCeti.hlMultiplicity_def, hrow0, show (1 + 1 : ℕ) = 2 from rfl,
      Finset.prod_range_succ, Finset.prod_range_one, hmult0, hmult1, mul_comm]

private lemma residueCard_qSqrt_sq (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    (Units.mk0 (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos)))) ^ 2 =
      Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne') :=
  Units.ext (by simp [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)])

/-- Equality of the local-field $K_0$-orbit average `localFieldSphericalAvg` and
`macdonaldSphericalFunction` on minuscule column weights `(1^r)` (`r ≤ n`). -/
theorem localFieldSphericalAvg_singleCol_eq_macdonaldSphericalFunction {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n r : ℕ} (hr : r ≤ n)
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (z : Fin n → ℂˣ) :
    let qSqrt : ℂˣ := Units.mk0 (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos)))
    let hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n) := by
      rw [residueCard_qSqrt_sq F]
      exact isUnit_iff_ne_zero.mpr (poincarePolyUniv_inv_natCard_residueField_ne_zero F n)
    let col := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)
    localFieldSphericalAvg F n z (TauCeti.diagGL (fun i : Fin n ↦ ϖ ^ (col.rowLen i : ℤ))) =
      macdonaldSphericalFunction qSqrt hu z col := by
  intro qSqrt hu col
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hcol : col = TauCeti.singleCol r := ofPartition_ones_eq_singleCol r
  have hsq : qSqrt ^ 2 = Units.mk0 q (Nat.cast_ne_zero.mpr Nat.card_pos.ne') :=
    residueCard_qSqrt_sq F
  have hlam : (Multiplicative.ofAdd (fun i : Fin n ↦ ((TauCeti.singleCol r).rowLen i : ℤ))) =
      (CasselmanShalika.fundamentalCoweight n r).val := by
    apply Multiplicative.toAdd.injective; ext i
    rw [toAdd_ofAdd, TauCeti.rowLen_singleCol, CasselmanShalika.toAdd_fundamentalCoweight]
    split_ifs <;> simp
  have hdiag : TauCeti.diagGL (fun i : Fin n ↦ ϖ ^ (col.rowLen i : ℤ)) =
      Matrix.GeneralLinearGroup.cartanDiag ϖ (CasselmanShalika.fundamentalCoweight n r).val := by
    rw [hcol, diagGL_zpow_eq_cartanDiag, hlam]
  rw [localFieldSphericalAvg_eq_glSatakeChar, hdiag,
    card_smulOrbit_fundamentalHecke_eq_qBinom hr hϖ, ← CasselmanShalika.fundamentalHeckeElem_def]
  have hqmap : ((QAnalogue.qBinom (Nat.card 𝓀[F]) n r : ℕ) : ℂ) = QAnalogue.qBinom q n r := by
    simpa [q] using QAnalogue.map_qBinom (Nat.castRingHom ℂ) (Nat.card 𝓀[F]) n r
  rw [hqmap, CasselmanShalika.satakeChar_fundamentalHecke z hr hϖ, hcol]
  have hμ : (TauCeti.singleCol r).colLen 0 ≤ n := by rwa [colLen_singleCol]
  rw [macdonaldSphericalFunction_eq_hallLittlewood qSqrt hu z hμ,
    borelHalfWeight_singleCol hr, TauCeti.hallLittlewoodP_singleCol]
  have hpoinc : poincarePoly ((qSqrt ^ 2)⁻¹)
        (stabilizerGenSet (fun i : Fin n ↦ ((TauCeti.singleCol r).rowLen i : ℤ))) =
      QAnalogue.qFactorial (((qSqrt ^ 2)⁻¹ : ℂˣ) : ℂ) r *
        QAnalogue.qFactorial (((qSqrt ^ 2)⁻¹ : ℂˣ) : ℂ) (n - r) := by
    have hp := poincarePoly_stabilizerGenSet_eq_hlMultiplicity ((qSqrt ^ 2)⁻¹)
      (fun i : Fin n ↦ (TauCeti.singleCol r).rowLen i)
      (fun _ _ h ↦ (TauCeti.singleCol r).rowLen_anti _ _ h)
    rwa [YoungDiagram.ofRowLensFin_rowLen _ hμ, hlMultiplicity_singleCol ℂ hr] at hp
  have hqinv : (((qSqrt ^ 2)⁻¹ : ℂˣ) : ℂ) = q⁻¹ := by rw [hsq]; simp
  have hinv : (↑hu.unit⁻¹ : ℂ) = (QAnalogue.qFactorial q⁻¹ n)⁻¹ := by
    have h1 : (↑hu.unit⁻¹ : ℂ) = (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n)⁻¹ :=
      mul_right_cancel₀ hu.ne_zero (by simp [inv_mul_cancel₀ hu.ne_zero])
    exact h1.trans (congrArg Inv.inv
      ((poincarePolyUniv_eq_qFactorial _ n).trans (congrArg (QAnalogue.qFactorial · n) hqinv)))
  have hfac_ne : ∀ m : ℕ, QAnalogue.qFactorial q⁻¹ m ≠ 0 := fun m ↦ by
    have h := poincarePolyUniv_inv_natCard_residueField_ne_zero F m
    rwa [poincarePolyUniv_eq_qFactorial] at h
  have hqbin_inv_ne : QAnalogue.qBinom q⁻¹ n r ≠ 0 := fun h0 ↦ by
    have hmul := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q⁻¹ hr
    rw [h0, zero_mul, zero_mul] at hmul; exact hfac_ne n hmul.symm
  have hbin_eq : (QAnalogue.qFactorial q⁻¹ n)⁻¹ *
      (QAnalogue.qFactorial q⁻¹ r * QAnalogue.qFactorial q⁻¹ (n - r)) =
      (QAnalogue.qBinom q⁻¹ n r)⁻¹ := by
    have h1 : (QAnalogue.qFactorial q⁻¹ r * QAnalogue.qFactorial q⁻¹ (n - r)) *
        QAnalogue.qBinom q⁻¹ n r = QAnalogue.qFactorial q⁻¹ n := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q⁻¹ hr
    exact (inv_mul_eq_iff_eq_mul₀ (hfac_ne n)).mpr
      ((eq_mul_inv_iff_mul_eq₀ hqbin_inv_ne).mpr h1)
  have hqb : QAnalogue.qBinom q⁻¹ n r =
      ((qSqrt ^ (-(2 * ((r * (n - r) : ℕ) : ℤ))) : ℂˣ) : ℂ) * QAnalogue.qBinom q n r := by
    have hb := qBinom_inv_eq (Units.mk0 q (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) n r hr
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← hsq] at hb
    rw [hb]; congr 2; rw [← zpow_natCast qSqrt 2, ← zpow_mul]; congr 1; ring
  have hz_eq : ((qSqrt ^ (-((r * (n - r) : ℕ) : ℤ)) : ℂˣ) : ℂ) *
      ((qSqrt ^ (-(2 * ((r * (n - r) : ℕ) : ℤ))) : ℂˣ) : ℂ)⁻¹ =
      (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r)) := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul,
      ← zpow_neg qSqrt (-(2 * ((r * (n - r) : ℕ) : ℤ))), ← zpow_add,
      show -((r * (n - r) : ℕ) : ℤ) + -(-(2 * ((r * (n - r) : ℕ) : ℤ))) =
        ((r * (n - r) : ℕ) : ℤ) by ring, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rw [hpoinc, hqinv, hinv]
  calc (QAnalogue.qBinom q n r)⁻¹ *
        ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (r * (n - r)) *
          MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r))
      = ((qSqrt ^ (-((r * (n - r) : ℕ) : ℤ)) : ℂˣ) : ℂ) * ((QAnalogue.qBinom q⁻¹ n r)⁻¹ *
          MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r)) := by
        rw [hqb, mul_inv, ← hz_eq]; ring
    _ = _ := by rw [← hbin_eq]

/-- Local-field specialization of `macdonaldSphericalFunction` to `IsNonarchimedeanLocalField F`,
relating `JacquetShalika.glBorelModularChar`, `satakeEval`, `TauCeti.hallLittlewoodP`, and the
`localFieldSphericalAvg` $K_0$-orbit average on minuscule weights `(1^r)`. -/
theorem macdonaldSphericalFunction_localField {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (z : Fin n → ℂˣ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let qSqrt : ℂˣ := Units.mk0 (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos)))
    let hu : IsUnit (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n) := by
      rw [residueCard_qSqrt_sq F]
      exact isUnit_iff_ne_zero.mpr (poincarePolyUniv_inv_natCard_residueField_ne_zero F n)
    macdonaldSphericalFunction qSqrt hu z μ =
      (Real.sqrt (JacquetShalika.glBorelModularChar F
          (fun i : Fin n ↦ ϖ ^ (μ.rowLen i : ℤ)) : ℝ) : ℂ) *
        (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n)⁻¹ *
        poincarePoly ((qSqrt ^ 2)⁻¹) (stabilizerGenSet (fun i : Fin n ↦ (μ.rowLen i : ℤ))) *
        MvPolynomial.eval (fun i ↦ (z i : ℂ)) (TauCeti.hallLittlewoodP ℂ n μ q⁻¹) ∧
    macdonaldSphericalFunction qSqrt hu z μ =
      (Real.sqrt (JacquetShalika.glBorelModularChar F
          (fun i : Fin n ↦ ϖ ^ (μ.rowLen i : ℤ)) : ℝ) : ℂ) *
        satakeEval ((qSqrt ^ 2)⁻¹) n hu z
          (sphericalDoubleCoset (qSqrt ^ 2) hu (fun i : Fin n ↦ (μ.rowLen i : ℤ))) ∧
    ∀ r ≤ n,
      let col := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)
      localFieldSphericalAvg F n z (TauCeti.diagGL (fun i : Fin n ↦ ϖ ^ (col.rowLen i : ℤ))) =
        macdonaldSphericalFunction qSqrt hu z col := by
  intro q qSqrt hu
  have hqinv : (((qSqrt ^ 2)⁻¹ : ℂˣ) : ℂ) = q⁻¹ := by rw [residueCard_qSqrt_sq F]; rfl
  have hdelta : (Real.sqrt (JacquetShalika.glBorelModularChar F
        (fun i : Fin n ↦ ϖ ^ (μ.rowLen i : ℤ)) : ℝ) : ℂ) =
      ((qSqrt ^ (-borelHalfWeight (fun i : Fin n ↦ (μ.rowLen i : ℤ))) : ℂˣ) : ℂ) := by
    rw [glBorelModularChar_diagUnit_zpow hϖ]
    have hpos : (0 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos]
    simp only [qSqrt, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.ofReal_zpow]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos]; congr 2; ring
  have hinv : (↑hu.unit⁻¹ : ℂ) = (poincarePolyUniv ((qSqrt ^ 2)⁻¹) n)⁻¹ :=
    mul_right_cancel₀ hu.ne_zero (by simp [inv_mul_cancel₀ hu.ne_zero])
  exact ⟨by
      rw [macdonaldSphericalFunction_eq_hallLittlewood qSqrt hu z hμ, hdelta, hqinv, hinv]; ring,
    by rw [macdonaldSphericalFunction_def, hdelta],
    fun r hr ↦ localFieldSphericalAvg_singleCol_eq_macdonaldSphericalFunction hr hϖ z⟩

end MacdonaldSpherical

/-! ### 3. Unramified Whittaker Model, Non-Dominant Vanishing, and Demazure–Lusztig Symmetry -/

section WhittakerModel

/-- Conductor-$\mathcal{O}_F$ additive character predicate: `ψ : AddChar F ℂˣ` is trivial on
$\mathcal{O}_F$ and nontrivial at some element of normalized valuation $-1$. -/
def IsConductorOneAddChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂˣ) : Prop :=
  (∀ x ∈ 𝒪[F], ψ x = 1) ∧
    ∃ y : Fˣ, (TauCeti.normalizedValuation F y).toAdd = -1 ∧ ψ (y : F) ≠ 1

/-- Definitional equality for `IsConductorOneAddChar`. -/
lemma isConductorOneAddChar_def (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂˣ) :
    IsConductorOneAddChar F ψ = ((∀ x ∈ 𝒪[F], ψ x = 1) ∧
      ∃ y : Fˣ, (TauCeti.normalizedValuation F y).toAdd = -1 ∧ ψ (y : F) ≠ 1) := by rfl

/-- Characterization of `IsConductorOneAddChar`. -/
@[simp, grind =]
lemma isConductorOneAddChar_iff (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂˣ) :
    IsConductorOneAddChar F ψ ↔ (∀ x ∈ 𝒪[F], ψ x = 1) ∧
      ∃ y : Fˣ, (TauCeti.normalizedValuation F y).toAdd = -1 ∧ ψ (y : F) ≠ 1 := Iff.rfl

/-- Every conductor-one additive character `ψ : AddChar F ℂˣ` yields an unramified additive
character `(Units.coeHom ℂ).compAddChar ψ : AddChar F ℂ`. -/
theorem IsConductorOneAddChar.isUnramifiedAddChar {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) :
    CasselmanShalika.IsUnramifiedAddChar F ((Units.coeHom ℂ).compAddChar ψ) := by
  rw [CasselmanShalika.isUnramifiedAddChar_iff]
  refine ⟨fun x hx ↦ by simp [hψ.1 x hx], ?_⟩
  obtain ⟨y, hy_val, hy_ne⟩ := hψ.2
  refine ⟨y, by rw [hy_val], fun heq ↦ hy_ne (Units.ext ?_)⟩
  simpa using heq

/-- Unramified Whittaker function predicate: `W : GL (Fin n) F → ℂ` is left
`(maxUnipotentSubgroup F n, genericUnipotentChar n ψ)`-equivariant and right
`Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]`-invariant. -/
def IsUnramifiedWhittakerFun (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) (ψ : AddChar F ℂˣ)
    (W : GL (Fin n) F → ℂ) : Prop :=
  (∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
      W ((u : GL (Fin n) F) * g) =
        ((AutomorphicForm.genericUnipotentChar n ψ u : ℂˣ) : ℂ) * W g) ∧
    (∀ (g : GL (Fin n) F), ∀ k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F],
      W (g * k) = W g)

/-- Definitional equality for `IsUnramifiedWhittakerFun`. -/
lemma isUnramifiedWhittakerFun_def (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (ψ : AddChar F ℂˣ) (W : GL (Fin n) F → ℂ) :
    IsUnramifiedWhittakerFun F n ψ W =
      ((∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
          W ((u : GL (Fin n) F) * g) =
            ((AutomorphicForm.genericUnipotentChar n ψ u : ℂˣ) : ℂ) * W g) ∧
        (∀ (g : GL (Fin n) F), ∀ k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F],
          W (g * k) = W g)) := by rfl

/-- Characterization of `IsUnramifiedWhittakerFun`. -/
@[simp, grind =]
lemma isUnramifiedWhittakerFun_iff (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (ψ : AddChar F ℂˣ) (W : GL (Fin n) F → ℂ) :
    IsUnramifiedWhittakerFun F n ψ W ↔
      (∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
          W ((u : GL (Fin n) F) * g) =
            ((AutomorphicForm.genericUnipotentChar n ψ u : ℂˣ) : ℂ) * W g) ∧
        (∀ (g : GL (Fin n) F), ∀ k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F],
          W (g * k) = W g) := Iff.rfl

/-- `IsUnramifiedWhittakerFun F n ψ W` is equivalent to `CasselmanShalika.IsSphericalWhittaker`
with respect to `(Units.coeHom ℂ).compAddChar ψ`. -/
theorem isUnramifiedWhittakerFun_iff_isSphericalWhittaker {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} {ψ : AddChar F ℂˣ} {W : GL (Fin n) F → ℂ} :
    IsUnramifiedWhittakerFun F n ψ W ↔
      CasselmanShalika.IsSphericalWhittaker ((Units.coeHom ℂ).compAddChar ψ) W := by
  rw [isUnramifiedWhittakerFun_iff, CasselmanShalika.isSphericalWhittaker_iff]
  refine and_congr_left fun _ ↦ ⟨fun hL u g ↦ ?_, fun hL u g ↦ ?_⟩
  · let u' : AutomorphicForm.maxUnipotentSubgroup F n :=
      ⟨u.1, by rw [CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2⟩
    simpa only [u', CasselmanShalika.genericUnipotentChar_apply,
      AutomorphicForm.genericUnipotentChar_apply, MonoidHom.compAddChar_apply,
      Function.comp_apply, Units.coeHom_apply] using hL u' g
  · let u' : TauCeti.upperUnitriangularGroup (Fin n) F :=
      ⟨u.1, by rw [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2⟩
    simpa only [u', CasselmanShalika.genericUnipotentChar_apply,
      AutomorphicForm.genericUnipotentChar_apply, MonoidHom.compAddChar_apply,
      Function.comp_apply, Units.coeHom_apply] using hL u' g

/-- Every `W` satisfying `IsUnramifiedWhittakerFun F n ψ W` lies in
`CasselmanShalika.rightKInvariantSubmodule F n`. -/
theorem IsUnramifiedWhittakerFun.mem_rightKInvariantSubmodule {F : Type*} [Field F]
    [ValuativeRel F] {n : ℕ} {ψ : AddChar F ℂˣ} {W : GL (Fin n) F → ℂ}
    (hW : IsUnramifiedWhittakerFun F n ψ W) :
    W ∈ CasselmanShalika.rightKInvariantSubmodule F n := by
  rw [CasselmanShalika.mem_rightKInvariantSubmodule_iff]
  exact (CasselmanShalika.isSphericalWhittaker_iff.mp
    (isUnramifiedWhittakerFun_iff_isSphericalWhittaker.mp hW)).2

/-- **Non-dominant vanishing of unramified Whittaker functions**:
`W (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) = 0` whenever `¬ Antitone lam`. -/
theorem unramifiedWhittaker_eq_zero_of_not_antitone {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {W : GL (Fin n) F → ℂ} (hW : IsUnramifiedWhittakerFun F n ψ W)
    {lam : Fin n → ℤ} (hlam : ¬ Antitone lam) :
    W (TauCeti.diagGL (fun i ↦ ϖ ^ lam i)) = 0 := by
  rw [diagGL_zpow_eq_cartanDiag]
  exact CasselmanShalika.sphericalWhittaker_cartanDiag_eq_zero_of_not_antitone hϖ
    hψ.isUnramifiedAddChar (isUnramifiedWhittakerFun_iff_isSphericalWhittaker.mp hW) hlam

private lemma diagInv_mul_unip_mul_diag_entry {F : Type*} [Field F] {n : ℕ}
    (u : AutomorphicForm.maxUnipotentSubgroup F n) (d₁ d₂ : Fin n → Fˣ) (i j : Fin n) :
    ((TauCeti.diagGL d₂)⁻¹ * (u : GL (Fin n) F) * TauCeti.diagGL d₁).val i j =
      (((d₂ i)⁻¹ : Fˣ) : F) * u.1.val i j * (d₁ j : F) := by
  have hinv : (TauCeti.diagGL d₂)⁻¹ = TauCeti.diagGL (fun r ↦ (d₂ r)⁻¹) :=
    (map_inv TauCeti.diagGL d₂).symm
  change ((TauCeti.diagGL d₂)⁻¹.val * u.1.val * (TauCeti.diagGL d₁).val) i j = _
  rw [hinv, Matrix.mul_apply,
    Finset.sum_eq_single j (fun r _ hrj ↦ by simp [TauCeti.diagGL_apply, hrj]) (by simp),
    Matrix.mul_apply,
    Finset.sum_eq_single i (fun r _ hri ↦ by simp [TauCeti.diagGL_apply, hri.symm]) (by simp)]
  simp [TauCeti.diagGL_apply]

/-- Uniqueness of the unramified Iwasawa torus weight and integral superdiagonal difference:
if $u_1 \mathrm{diag}(\varpi^{\lambda_1}) k_1 = u_2 \mathrm{diag}(\varpi^{\lambda_2}) k_2$ with
$u_1, u_2 \in N_n(F)$ and $k_1, k_2 \in K_n$, then $\lambda_1 = \lambda_2$, and whenever
$\lambda_1$ is antitone, the superdiagonal sum of $u_2^{-1} u_1$ lies in $\mathcal{O}_F$. -/
theorem unipotent_diagGL_mul_compact_eq_imp {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {u₁ u₂ : AutomorphicForm.maxUnipotentSubgroup F n} {lam₁ lam₂ : Fin n → ℤ}
    {k₁ k₂ : GL (Fin n) F}
    (hk₁ : k₁ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
    (hk₂ : k₂ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
    (heq : (u₁ : GL (Fin n) F) * TauCeti.diagGL (fun i ↦ ϖ ^ lam₁ i) * k₁ =
      (u₂ : GL (Fin n) F) * TauCeti.diagGL (fun i ↦ ϖ ^ lam₂ i) * k₂) :
    lam₁ = lam₂ ∧
      (Antitone lam₁ → AutomorphicForm.superdiagSum (u₂⁻¹ * u₁).1.val ∈ 𝒪[F]) := by
  let u := u₂⁻¹ * u₁; let k := k₂ * k₁⁻¹
  let d₁ := fun i ↦ ϖ ^ lam₁ i; let d₂ := fun i ↦ ϖ ^ lam₂ i
  have hconj : (TauCeti.diagGL d₂)⁻¹ * (u : GL (Fin n) F) * TauCeti.diagGL d₁ = k := by
    have h1 : (u : GL (Fin n) F) * TauCeti.diagGL d₁ = TauCeti.diagGL d₂ * k := by
      simpa [u, k, mul_assoc] using congrArg (fun x ↦ u₂.1⁻¹ * x * k₁⁻¹) heq
    rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel, one_mul]
  have hconj_inv : (TauCeti.diagGL d₁)⁻¹ * ((u⁻¹ : AutomorphicForm.maxUnipotentSubgroup F n) :
      GL (Fin n) F) * TauCeti.diagGL d₂ = k⁻¹ := by simpa [mul_assoc] using congrArg Inv.inv hconj
  have hmem_k := Matrix.GeneralLinearGroup.mem_integralSubgroup_iff.mp (mul_mem hk₂ (inv_mem hk₁))
  have hlam : lam₁ = lam₂ := funext fun i ↦ by
    have hu1 : u.1.val i i = 1 := by simpa using u.2.1 i i rfl
    have hu2 : (u⁻¹ : AutomorphicForm.maxUnipotentSubgroup F n).1.val i i = 1 := by
      simpa using (u⁻¹).2.1 i i rfl
    have h1 := diagInv_mul_unip_mul_diag_entry u d₁ d₂ i i; rw [hconj, hu1] at h1
    have h2 := diagInv_mul_unip_mul_diag_entry u⁻¹ d₂ d₁ i i; rw [hconj_inv, hu2] at h2
    have hmem1 : ((ϖ ^ (lam₁ i - lam₂ i) : Fˣ) : F) ∈ 𝒪[F] := by
      have hm := hmem_k.1 i i; change k.val i i ∈ 𝒪[F] at hm; rw [h1] at hm
      simpa [d₁, d₂, sub_eq_add_neg, zpow_add, zpow_neg, mul_comm] using hm
    have hmem2 : ((ϖ ^ (lam₂ i - lam₁ i) : Fˣ) : F) ∈ 𝒪[F] := by
      have hm := hmem_k.2 i i; change (k⁻¹).val i i ∈ 𝒪[F] at hm; rw [h2] at hm
      simpa [d₁, d₂, sub_eq_add_neg, zpow_add, zpow_neg, mul_comm] using hm
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd] at hmem1 hmem2; omega
  refine ⟨hlam, fun hanti ↦ ?_⟩; subst hlam; rw [AutomorphicForm.superdiagSum_def]
  refine sum_mem fun i _ ↦ sum_mem fun j hj ↦ ?_
  have hji : j.1 = i.1 + 1 := (Finset.mem_filter.mp hj).2
  have hent := (congrArg (fun M : GL (Fin n) F ↦ M.val i j) hconj).symm.trans
    (diagInv_mul_unip_mul_diag_entry u d₁ d₁ i j)
  have hu_eq : u.1.val i j = ((ϖ ^ (lam₁ i - lam₁ j) : Fˣ) : F) * k.val i j := by
    rw [hent]; simp only [d₁, sub_eq_add_neg, zpow_add₀ ϖ.ne_zero, zpow_neg,
      Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]; field_simp [ϖ.ne_zero]
  have hpow_mem : ((ϖ ^ (lam₁ i - lam₁ j) : Fˣ) : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd]
    exact sub_nonneg.mpr (hanti (Fin.le_def.mpr (by omega)))
  rw [hu_eq]; exact mul_mem hpow_mem (hmem_k.1 i j)

/-- Compatibility of the generic unipotent character with Iwasawa decompositions at an
antitone torus weight: if $\psi$ is trivial on $\mathcal{O}_F$, $\lambda_1$ is antitone, and
$u_1 \mathrm{diag}(\varpi^{\lambda_1}) k_1 = u_2 \mathrm{diag}(\varpi^{\lambda_2}) k_2$, then
$\lambda_1 = \lambda_2$ and $\psi_N(u_1) = \psi_N(u_2)$. -/
theorem genericUnipotentChar_eq_of_diagGL_mul_eq {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : ∀ x ∈ 𝒪[F], ψ x = 1) {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {u₁ u₂ : AutomorphicForm.maxUnipotentSubgroup F n} {lam₁ lam₂ : Fin n → ℤ}
    {k₁ k₂ : GL (Fin n) F}
    (hk₁ : k₁ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
    (hk₂ : k₂ ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F])
    (hanti : Antitone lam₁)
    (heq : (u₁ : GL (Fin n) F) * TauCeti.diagGL (fun i ↦ ϖ ^ lam₁ i) * k₁ =
      (u₂ : GL (Fin n) F) * TauCeti.diagGL (fun i ↦ ϖ ^ lam₂ i) * k₂) :
    lam₁ = lam₂ ∧
      AutomorphicForm.genericUnipotentChar n ψ u₁ =
        AutomorphicForm.genericUnipotentChar n ψ u₂ := by
  obtain ⟨rfl, hu⟩ := unipotent_diagGL_mul_compact_eq_imp hϖ hk₁ hk₂ heq; refine ⟨rfl, ?_⟩
  have h1 : AutomorphicForm.genericUnipotentChar n ψ (u₂⁻¹ * u₁) = 1 := by
    rw [AutomorphicForm.genericUnipotentChar_apply]; exact hψ _ (hu hanti)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1.symm

/-- Non-vacuous unramified Whittaker function supported on $N_n(F) K_n$. -/
noncomputable def unipotentCompactWhittaker (F : Type*) [Field F] [ValuativeRel F]
    (n : ℕ) (ψ : AddChar F ℂˣ) (g : GL (Fin n) F) : ℂ :=
  @dite _ (∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : GL (Fin n) F),
      k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧ g = u.1 * k)
    (Classical.propDecidable _)
    (fun h ↦ ((AutomorphicForm.genericUnipotentChar n ψ (Classical.choose h) : ℂˣ) : ℂ))
    (fun _ ↦ 0)

/-- Definitional formula for `unipotentCompactWhittaker`. -/
lemma unipotentCompactWhittaker_def (F : Type*) [Field F] [ValuativeRel F]
    (n : ℕ) (ψ : AddChar F ℂˣ) (g : GL (Fin n) F) :
    unipotentCompactWhittaker F n ψ g =
      @dite _ (∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : GL (Fin n) F),
          k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧ g = u.1 * k)
        (Classical.propDecidable _)
        (fun h ↦ ((AutomorphicForm.genericUnipotentChar n ψ (Classical.choose h) : ℂˣ) : ℂ))
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `unipotentCompactWhittaker` on $u k \in N_n(F) K_n$. -/
theorem unipotentCompactWhittaker_apply_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) (u : AutomorphicForm.maxUnipotentSubgroup F n)
    {k : GL (Fin n) F} (hk : k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) :
    unipotentCompactWhittaker F n ψ (u.1 * k) =
      ((AutomorphicForm.genericUnipotentChar n ψ u : ℂˣ) : ℂ) := by
  classical
  have hex : ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F n) (k' : GL (Fin n) F),
      k' ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧ u.1 * k = u'.1 * k' :=
    ⟨u, k, hk, rfl⟩
  rw [unipotentCompactWhittaker_def, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨k', hk', hk'eq⟩ := Classical.choose_spec hex
  have hd : TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (0 : ℤ)) = 1 := by simp
  have heq : ((Classical.choose hex : AutomorphicForm.maxUnipotentSubgroup F n) : GL (Fin n) F) *
        TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (0 : ℤ)) * k' =
      (u : GL (Fin n) F) * TauCeti.diagGL (fun _ : Fin n ↦ ϖ ^ (0 : ℤ)) * k := by
    rw [hd, mul_one, mul_one]; exact hk'eq.symm
  convert congrArg Units.val
    (genericUnipotentChar_eq_of_diagGL_mul_eq hψ.1 hϖ hk' hk (fun _ _ _ ↦ le_rfl) heq).2

/-- Evaluation of `unipotentCompactWhittaker` at the identity $I_n$. -/
theorem unipotentCompactWhittaker_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) :
    unipotentCompactWhittaker F n ψ 1 = 1 := by
  simpa using unipotentCompactWhittaker_apply_mul hψ
    (1 : AutomorphicForm.maxUnipotentSubgroup F n) (one_mem _)

/-- `unipotentCompactWhittaker` satisfies `IsUnramifiedWhittakerFun`. -/
theorem unipotentCompactWhittaker_isUnramifiedWhittakerFun {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂˣ}
    (hψ : IsConductorOneAddChar F ψ) :
    IsUnramifiedWhittakerFun F n ψ (unipotentCompactWhittaker F n ψ) := by
  classical
  let P (x : GL (Fin n) F) := ∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : GL (Fin n) F),
    k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧ x = u.1 * k
  refine ⟨fun u₀ g ↦ ?_, fun g k₀ hk₀ ↦ ?_⟩
  · by_cases hg : P g
    · obtain ⟨u, k, hk, rfl⟩ := hg
      rw [← mul_assoc, ← Subgroup.coe_mul, unipotentCompactWhittaker_apply_mul hψ _ hk,
        unipotentCompactWhittaker_apply_mul hψ u hk, map_mul, Units.val_mul]
    · have hnot : ¬P (u₀.1 * g) := fun ⟨u', k', hk', h⟩ ↦ hg ⟨u₀⁻¹ * u', k', hk', by
        rw [show g = u₀.1⁻¹ * (u₀.1 * g) by simp, h]; simp [mul_assoc]⟩
      rw [unipotentCompactWhittaker_def, unipotentCompactWhittaker_def,
        dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hg),
        mul_zero]
  · by_cases hg : P g
    · obtain ⟨u, k, hk, rfl⟩ := hg
      rw [mul_assoc, unipotentCompactWhittaker_apply_mul hψ u (mul_mem hk hk₀),
        unipotentCompactWhittaker_apply_mul hψ u hk]
    · have hnot : ¬P (g * k₀) := fun ⟨u', k', hk', h⟩ ↦ hg ⟨u', k' * k₀⁻¹,
        mul_mem hk' (inv_mem hk₀), by rw [show g = (g * k₀) * k₀⁻¹ by simp, h]; simp [mul_assoc]⟩
      rw [unipotentCompactWhittaker_def, unipotentCompactWhittaker_def,
        dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hg)]

/-- Evaluation $z^\alpha = \prod_{i=0}^{n-1} z_i^{\alpha_i}$ at `z : Fin n → Rˣ`. -/
def evalWeight {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ) (α : Fin n → ℤ) : R :=
  ∏ i : Fin n, ((z i ^ α i : Rˣ) : R)

/-- Definitional formula for `evalWeight`. -/
lemma evalWeight_def {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ) (α : Fin n → ℤ) :
    evalWeight z α = ∏ i : Fin n, ((z i ^ α i : Rˣ) : R) := by rfl

/-- `laurentEval z` on `single α 1` equals `evalWeight z α`. -/
lemma laurentEval_single_one {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ) (α : Fin n → ℤ) :
    laurentEval z (single α (1 : R)) = evalWeight z α := by simp [evalWeight_def]

/-- Evaluation of `evalWeight z` on `simpleRoot i`. -/
@[simp, grind =]
theorem evalWeight_simpleRoot {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → Rˣ)
    (i : Fin (n - 1)) :
    evalWeight z (simpleRoot i) = (z (strand i) : R) * (((z (strandSucc i))⁻¹ : Rˣ) : R) := by
  rw [evalWeight_def, simpleRoot_def]; have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (strand i)),
    ← Finset.mul_prod_erase (Finset.univ.erase (strand i)) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.prod_eq_one fun j hj ↦ by
      have hj' := Finset.mem_erase.mp hj; have hj1 := Finset.mem_erase.mp hj'.2
      simp [Pi.single_eq_of_ne hj1.1, Pi.single_eq_of_ne hj'.1],
    mul_one]
  simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

/-- Left symmetric-group action on Satake parameters `(w • z)_i = z_{w⁻¹ i}`. -/
def permActParam {R : Type*} {n : ℕ} (w : Equiv.Perm (Fin n)) (z : Fin n → R) : Fin n → R :=
  fun i ↦ z (w⁻¹ i)

/-- Definitional formula for `permActParam`. -/
lemma permActParam_def {R : Type*} {n : ℕ} (w : Equiv.Perm (Fin n)) (z : Fin n → R) :
    permActParam w z = fun i ↦ z (w⁻¹ i) := by rfl

/-- Evaluation of `permActParam`. -/
@[simp, grind =]
lemma permActParam_apply {R : Type*} {n : ℕ} (w : Equiv.Perm (Fin n)) (z : Fin n → R)
    (i : Fin n) : permActParam w z i = z (w⁻¹ i) := by rfl

/-- On a simple transposition `transposition i`, `permActParam` swaps `z` via
`z ∘ transposition i`. -/
@[simp, grind =]
lemma permActParam_transposition {R : Type*} {n : ℕ} (i : Fin (n - 1)) (z : Fin n → R) :
    permActParam (transposition i) z = z ∘ transposition i := by
  ext j; simp [permActParam_apply, inv_eq_of_mul_eq_one_right (transposition_mul_self i)]

/-- Identity action for `permActParam`. -/
@[simp, grind =]
lemma permActParam_one {R : Type*} {n : ℕ} (z : Fin n → R) : permActParam 1 z = z := by ext i; simp

/-- Composition law for `permActParam`. -/
theorem permActParam_mul {R : Type*} {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) (z : Fin n → R) :
    permActParam (w₁ * w₂) z = permActParam w₁ (permActParam w₂ z) := by
  ext i; simp [mul_inv_rev]

/-- Single-root **Gindikin–Karpelevich factor**
$c(q, \alpha, z) = (1 - q^{-1} z^\alpha) / (1 - z^\alpha)$. -/
noncomputable def gindikinKarpelevichFactor {K : Type*} [Field K] {n : ℕ}
    (q : Kˣ) (α : Fin n → ℤ) (z : Fin n → Kˣ) : K :=
  (1 - ((q⁻¹ : Kˣ) : K) * evalWeight z α) / (1 - evalWeight z α)

/-- Definitional formula for `gindikinKarpelevichFactor`. -/
lemma gindikinKarpelevichFactor_def {K : Type*} [Field K] {n : ℕ}
    (q : Kˣ) (α : Fin n → ℤ) (z : Fin n → Kˣ) :
    gindikinKarpelevichFactor q α z =
      (1 - ((q⁻¹ : Kˣ) : K) * evalWeight z α) / (1 - evalWeight z α) := by rfl

/-- Exact bridge to `PaperLib.AutomorphicForm.gindikinKarpelevichFactor` over `ℂ`. -/
theorem gindikinKarpelevichFactor_eq_automorphicForm {n : ℕ}
    (q : ℂˣ) (α : Fin n → ℤ) (z : Fin n → ℂˣ) :
    gindikinKarpelevichFactor q α z =
      PaperLib.AutomorphicForm.gindikinKarpelevichFactor ({α} : Finset (Fin n → ℤ))
        (q : ℂ) (evalWeight z) := by
  rw [gindikinKarpelevichFactor_def,
    PaperLib.AutomorphicForm.gindikinKarpelevichFactor_singleton]
  simp

/-- **Demazure–Lusztig intertwiner identity**: relates `laurentEval z (demazureLusztigOp q⁻¹ i f)`
to `gindikinKarpelevichFactor q (simpleRoot i) z * laurentEval (s_i • z) f` plus residue. -/
theorem demazureLusztigOp_satakeEval_intertwiner {K : Type*} [Field K] {n : ℕ}
    (q : Kˣ) (i : Fin (n - 1)) {z : Fin n → Kˣ} (hz : evalWeight z (simpleRoot i) ≠ 1)
    (f : AddMonoidAlgebra K (Fin n → ℤ)) :
    laurentEval z (demazureLusztigOp (q⁻¹) i f) =
      gindikinKarpelevichFactor q (simpleRoot i) z *
          laurentEval (permActParam (transposition i) z) f +
        ((((q⁻¹ : Kˣ) : K) - 1) / (1 - evalWeight z (simpleRoot i))) * laurentEval z f := by
  have h1 := congrArg (laurentEval z) (one_sub_simpleRoot_mul_demazureLusztigOp (R := K) (q⁻¹) i f)
  simp only [map_mul, map_sub, map_one, map_add, map_smul, smul_eq_mul, laurentEval_single_one,
    laurentEval_permActLaurent] at h1
  rw [← permActParam_transposition i z] at h1
  have hden : 1 - evalWeight z (simpleRoot i) ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [gindikinKarpelevichFactor_def]
  calc laurentEval z (demazureLusztigOp q⁻¹ i f)
      = ((1 - evalWeight z (simpleRoot i)) *
          laurentEval z (demazureLusztigOp q⁻¹ i f)) / (1 - evalWeight z (simpleRoot i)) := by
          field_simp [hden]
    _ = _ := by rw [h1]; field_simp [hden]; ring

/-- Casselman–Shalika positive-root Euler factor
$\prod_{0 \le i < j < n} (1 - q^{-1} z_i / z_j)$. -/
def csPositiveRootFactor {R : Type*} [CommRing R] {n : ℕ} (q : Rˣ) (z : Fin n → Rˣ) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - ((q⁻¹ : Rˣ) : R) * (z i : R) * (((z j)⁻¹ : Rˣ) : R))

/-- Definitional formula for `csPositiveRootFactor`. -/
lemma csPositiveRootFactor_def {R : Type*} [CommRing R] {n : ℕ} (q : Rˣ) (z : Fin n → Rˣ) :
    csPositiveRootFactor q z =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 - ((q⁻¹ : Rˣ) : R) * (z i : R) * (((z j)⁻¹ : Rˣ) : R)) := by rfl

/-- Simple-transposition equivariance relation for `csPositiveRootFactor`. -/
theorem csPositiveRootFactor_transposition_relation {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) (z : Fin n → Rˣ) (i : Fin (n - 1)) :
    (1 - ((q⁻¹ : Rˣ) : R) * (z (strand i) : R) * (((z (strandSucc i))⁻¹ : Rˣ) : R)) *
        csPositiveRootFactor q (permActParam (transposition i) z) =
      (1 - ((q⁻¹ : Rˣ) : R) * (z (strandSucc i) : R) * (((z (strand i))⁻¹ : Rˣ) : R)) *
        csPositiveRootFactor q z := by
  classical
  let s := transposition i; let p₀ : Fin n × Fin n := (strand i, strandSucc i)
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let f (x : Fin n → Rˣ) (p : Fin n × Fin n) : R :=
    1 - ((q⁻¹ : Rˣ) : R) * (x p.1 : R) * (((x p.2)⁻¹ : Rˣ) : R)
  have hprod_eq (x : Fin n → Rˣ) : csPositiveRootFactor q x = ∏ p ∈ S, f x p := by
    rw [csPositiveRootFactor_def, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [← Finset.prod_filter]; congr 1; ext b; simp
  have hp₀ : p₀ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)⟩
  have hmap : ∀ p ∈ S.erase p₀, (s p.1, s p.2) ∈ S.erase p₀ := fun p hp ↦ by
    obtain ⟨hp_ne, hp_f⟩ := Finset.mem_erase.mp hp; have hp_lt := (Finset.mem_filter.mp hp_f).2
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · have h1 : p.1 = strandSucc i := by
        simpa [s, p₀, transposition_eq_swap] using congrArg s (congrArg Prod.fst h)
      have h2 : p.2 = strand i := by
        simpa [s, p₀, transposition_eq_swap] using congrArg s (congrArg Prod.snd h)
      exact absurd (h1 ▸ h2 ▸ hp_lt)
        (not_lt.mpr (Fin.le_def.mpr (by rw [val_strand, val_strandSucc]; omega)))
    · by_contra hge
      obtain ⟨h1, h2⟩ := eq_strand_of_transposition_lt hp_lt
        (lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hp_lt.ne (s.injective heq).symm)
      exact hp_ne (Prod.ext h1 h2)
  have hs_idem (a : Fin n) : s (s a) = a := by
    rw [← Equiv.Perm.mul_apply]; simp [s, transposition_mul_self]
  have hcompl : (∏ p ∈ S.erase p₀, f (permActParam s z) p) = ∏ p ∈ S.erase p₀, f z p :=
    (Finset.prod_bij (fun p _ ↦ (s p.1, s p.2)) hmap
      (fun _ _ _ _ h ↦ Prod.ext (s.injective (congrArg Prod.fst h))
        (s.injective (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨(s p.1, s p.2), hmap p hp, by ext <;> simp [hs_idem]⟩)
      (fun p _ ↦ by simp [f, s, hs_idem])).symm
  rw [hprod_eq, hprod_eq, ← Finset.mul_prod_erase S _ hp₀, ← Finset.mul_prod_erase S _ hp₀, hcompl]
  simp [f, p₀, transposition_eq_swap]; ring

/-- Weyl-group invariance of a symmetric Satake evaluation quotient via `demazureLusztigOp`. -/
theorem symmetricLaurent_satakeEval_perm_invariant {R : Type*} [CommRing R] {n : ℕ}
    (q : Rˣ) {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : ∀ i : Fin (n - 1), demazureLusztigOp (q⁻¹) i f = ((q⁻¹ : Rˣ) : R) • f)
    (z : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) :
    laurentEval (permActParam w z) f = laurentEval z f := by
  have hsymm : f ∈ symmetricLaurent R n :=
    (mem_symmetricLaurent_iff_demazureLusztigOp (q⁻¹)).mpr hf
  rw [show permActParam w z = z ∘ ⇑w⁻¹ from rfl, ← laurentEval_permActLaurent,
    mem_symmetricLaurent_iff.mp hsymm w⁻¹]

end WhittakerModel

end NumberTheory.CasselmanHasseKrasner
