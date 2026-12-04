module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Linear Algebra and Perturbation Lemmas for Takens' Embedding Theorem

Finite-dimensional real linear algebra, polynomial perturbation, cyclic covector, and
shift-difference surjectivity lemmas supporting Takens' delay-coordinate embedding theorem,
accompanying
(`\label{sec:takens-linear-algebra}`).

## Main declarations

* `Dynamics.IsElementaryEnd`: predicate for a continuous real endomorphism whose first `N`
  iterates have no eigenvalue `1` and whose characteristic polynomial is separable.
* `Dynamics.isElementaryEnd_conj`: conjugation invariance of `Dynamics.IsElementaryEnd`.
* `Dynamics.isOpen_setOf_isElementaryEnd`: openness of the elementary endomorphism locus.
* `Dynamics.exists_small_linear_perturbation_isElementaryEnd`: density of elementary
  multiplicative perturbations of an invertible endomorphism.
* `Dynamics.exists_cyclic_covector_of_separable_charpoly`: existence of a cyclic covector
  for an endomorphism with separable characteristic polynomial.
* `Dynamics.exists_periodic_orbit_jet_perturbation`: simultaneous small perturbation of
  covectors along a periodic orbit making all shifted delay-jet maps injective.
* `Dynamics.exists_rightInverse_shiftDiff`: explicit linear right inverse for the finite
  shift-difference operator on `ℝⁿ`.

## Axioms

All results are proved under standard Lean axioms with no `sorry`.
-/

public section

open Matrix Polynomial Set Topology

namespace Dynamics

section ElementaryEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous linear endomorphism `A : E →L[ℝ] E` is `N`-elementary if `A ^ m - id` is
bijective for every `1 ≤ m ≤ N` and the characteristic polynomial of `A` is separable. -/
def IsElementaryEnd (N : ℕ) (A : E →L[ℝ] E) : Prop :=
  (∀ m : ℕ, 1 ≤ m → m ≤ N → Function.Bijective (A ^ m - ContinuousLinearMap.id ℝ E)) ∧
    (LinearMap.charpoly A.toLinearMap).Separable

/-- Characterization of `Dynamics.IsElementaryEnd`. -/
@[simp]
theorem isElementaryEnd_def (N : ℕ) (A : E →L[ℝ] E) :
    IsElementaryEnd N A ↔
      (∀ m : ℕ, 1 ≤ m → m ≤ N → Function.Bijective (A ^ m - ContinuousLinearMap.id ℝ E)) ∧
        (LinearMap.charpoly A.toLinearMap).Separable :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
private theorem clm_conj_pow
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃L[ℝ] E') (A : E →L[ℝ] E) (m : ℕ) :
    ((e.toContinuousLinearMap.comp A).comp e.symm.toContinuousLinearMap) ^ m =
      (e.toContinuousLinearMap.comp (A ^ m)).comp e.symm.toContinuousLinearMap := by
  induction m with
  | zero =>
    ext x
    simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    ext x
    simp

private theorem clm_charpoly_conj
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : E ≃L[ℝ] E') (A : E →L[ℝ] E) :
    LinearMap.charpoly
        ((e.toContinuousLinearMap.comp A).comp e.symm.toContinuousLinearMap).toLinearMap =
      LinearMap.charpoly A.toLinearMap := by
  set b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  set b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E' := b.map e.toLinearEquiv
  rw [← LinearMap.charpoly_toMatrix _ b', ← LinearMap.charpoly_toMatrix A.toLinearMap b]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, b']

/-- `Dynamics.IsElementaryEnd` is invariant under conjugation by a continuous linear
equivalence. -/
theorem isElementaryEnd_conj
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : E ≃L[ℝ] E') (N : ℕ) (A : E →L[ℝ] E) :
    IsElementaryEnd N ((e.toContinuousLinearMap.comp A).comp e.symm.toContinuousLinearMap) ↔
      IsElementaryEnd N A := by
  simp only [isElementaryEnd_def, clm_charpoly_conj]
  refine and_congr_left fun _ ↦ forall_congr' fun m ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hsub :
      ((e.toContinuousLinearMap.comp A).comp e.symm.toContinuousLinearMap) ^ m -
        ContinuousLinearMap.id ℝ E' =
      (e.toContinuousLinearMap.comp (A ^ m - ContinuousLinearMap.id ℝ E)).comp
        e.symm.toContinuousLinearMap := by
    rw [clm_conj_pow]
    ext x
    simp
  rw [hsub]
  change Function.Bijective (e ∘ (A ^ m - ContinuousLinearMap.id ℝ E) ∘ e.symm) ↔ _
  constructor
  · intro h
    have h1 := (e.symm.bijective.comp h).comp e.bijective
    convert h1 using 1
    ext x
    simp
  · intro h
    exact (e.bijective.comp h).comp e.symm.bijective

private theorem bijective_iff_det_ne_zero (T : E →L[ℝ] E) :
    Function.Bijective T ↔ LinearMap.det T.toLinearMap ≠ 0 := by
  constructor
  · intro hbij
    let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective T.toLinearMap hbij
    exact (LinearEquiv.isUnit_det' e).ne_zero
  · intro hdet
    let e : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero T.toLinearMap hdet
    exact e.bijective

private theorem derivative_natDegree_of_monic_pos {p : ℝ[X]} (hp : p.Monic)
    (hpos : 0 < p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, hp.coeff_natDegree, one_mul]
    positivity
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

private theorem separable_iff_sylvester_det_ne_zero {d : ℕ} (hd : 0 < d) {p : ℝ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = d) :
    p.Separable ↔ (Polynomial.sylvester p p.derivative d (d - 1)).det ≠ 0 := by
  have hdeg' : p.derivative.natDegree = d - 1 := by
    rw [← hdeg]
    exact derivative_natDegree_of_monic_pos hp (hdeg ▸ hd)
  rw [Polynomial.separable_def, ← Polynomial.isUnit_resultant_iff_isCoprime hp,
    isUnit_iff_ne_zero, Polynomial.resultant, hdeg, hdeg']

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_coeff_mul {α : Type*} [TopologicalSpace α] {f g : α → ℝ[X]}
    (hf : ∀ k, Continuous (fun a ↦ (f a).coeff k))
    (hg : ∀ k, Continuous (fun a ↦ (g a).coeff k)) (k : ℕ) :
    Continuous (fun a ↦ (f a * g a).coeff k) := by
  simp_rw [Polynomial.coeff_mul]
  exact continuous_finset_sum_real _ _ fun p _ ↦ (hf p.1).mul (hg p.2)

private theorem continuous_coeff_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ[X]) (hf : ∀ i ∈ s, ∀ k, Continuous (fun a ↦ (f i a).coeff k)) :
    ∀ k, Continuous (fun a ↦ (∏ i ∈ s, f i a).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    refine continuous_coeff_mul (hf a (Finset.mem_insert_self a s)) ?_ k
    exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_charpoly_coeff {d : ℕ} (k : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.charpoly.coeff k) := by
  have hchar : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      M.charpoly.coeff k =
        ∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin d, M.charmatrix (σ i) i).coeff k := by
    intro M
    rw [Matrix.charpoly, Matrix.det_apply]
    have hsum :
        (∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ∏ i : Fin d, M.charmatrix (σ i) i).coeff k =
        ∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ • ∏ i : Fin d, M.charmatrix (σ i) i).coeff k :=
      map_sum (Polynomial.lcoeff ℝ k) _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  simp_rw [hchar]
  refine continuous_finset_sum_real _ _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_coeff_prod Finset.univ
    (fun i (M : Matrix (Fin d) (Fin d) ℝ) ↦ M.charmatrix (σ i) i) ?_ k
  intro i _ j
  have hcent : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (M.charmatrix (σ i) i).coeff j =
        (if σ i = i then (Polynomial.X : ℝ[X]).coeff j else 0) -
          (if j = 0 then M (σ i) i else 0) := by
    intro M
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
    by_cases h : σ i = i <;> simp [Matrix.diagonal, h]
  simp_rw [hcent]
  refine continuous_const.sub ?_
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    exact (continuous_apply i).comp (continuous_apply (σ i))
  · simp only [hj, ↓reduceIte]
    exact continuous_const

private theorem continuous_toMatrix (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    Continuous (fun A : E →L[ℝ] E ↦ LinearMap.toMatrix b b A.toLinearMap) := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E))
  exact L.continuous_of_finiteDimensional

/-- The set of `N`-elementary continuous linear endomorphisms is open in `E →L[ℝ] E`. -/
theorem isOpen_setOf_isElementaryEnd (N : ℕ) :
    IsOpen {A : E →L[ℝ] E | IsElementaryEnd N A} := by
  set d := Module.finrank ℝ E
  set b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  have heq :
      {A : E →L[ℝ] E | IsElementaryEnd N A} =
        (⋂ m ∈ Finset.Icc 1 N,
          {A : E →L[ℝ] E | Function.Bijective (A ^ m - ContinuousLinearMap.id ℝ E)}) ∩
        {A : E →L[ℝ] E | (LinearMap.charpoly A.toLinearMap).Separable} := by
    ext A
    simp only [mem_ofPred_eq, isElementaryEnd_def, mem_inter_iff, mem_iInter, Finset.mem_Icc]
    tauto
  rw [heq]
  refine IsOpen.inter ?_ ?_
  · refine isOpen_biInter_finset fun m _ ↦ ?_
    have hset :
        {A : E →L[ℝ] E | Function.Bijective (A ^ m - ContinuousLinearMap.id ℝ E)} =
          (fun A : E →L[ℝ] E ↦
            ((LinearMap.toMatrix b b A.toLinearMap) ^ m - 1).det) ⁻¹' {0}ᶜ := by
      ext A
      simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff,
        bijective_iff_det_ne_zero]
      rw [← LinearMap.det_toMatrix b]
      have htm :
          LinearMap.toMatrix b b (A ^ m - ContinuousLinearMap.id ℝ E).toLinearMap =
            (LinearMap.toMatrix b b A.toLinearMap) ^ m - 1 := by
        rw [ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.toLinearMap_pow,
          ← LinearMap.toMatrix_pow, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]
      rw [htm]
    rw [hset]
    refine isOpen_compl_singleton.preimage ?_
    have hcont : Continuous (fun A : E →L[ℝ] E ↦ (LinearMap.toMatrix b b A.toLinearMap) ^ m - 1) :=
      ((continuous_toMatrix b).pow m).sub continuous_const
    exact hcont.matrix_det
  · by_cases hd : d = 0
    · have huniv :
          {A : E →L[ℝ] E | (LinearMap.charpoly A.toLinearMap).Separable} = Set.univ := by
        ext A
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        have hdeg : (LinearMap.charpoly A.toLinearMap).natDegree = 0 := by
          rw [LinearMap.charpoly_natDegree]
          exact hd
        have h1 : LinearMap.charpoly A.toLinearMap = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) hdeg
        rw [h1]
        exact Polynomial.separable_one
      rw [huniv]
      exact isOpen_univ
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hset :
          {A : E →L[ℝ] E | (LinearMap.charpoly A.toLinearMap).Separable} =
            (fun A : E →L[ℝ] E ↦
              (Polynomial.sylvester (LinearMap.toMatrix b b A.toLinearMap).charpoly
                (LinearMap.toMatrix b b A.toLinearMap).charpoly.derivative d (d - 1)).det) ⁻¹'
              {0}ᶜ := by
        ext A
        simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
        rw [LinearMap.charpoly_toMatrix A.toLinearMap b]
        exact separable_iff_sylvester_det_ne_zero hdpos (LinearMap.charpoly_monic _)
          (LinearMap.charpoly_natDegree _)
      rw [hset]
      refine isOpen_compl_singleton.preimage ?_
      have hcont_sylv : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦
          Polynomial.sylvester M.charpoly M.charpoly.derivative d (d - 1)) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        unfold Polynomial.sylvester
        dsimp only [Matrix.of_apply, Fin.addCases]
        split_ifs
        · simp_rw [Polynomial.coeff_derivative]
          exact (continuous_charpoly_coeff _).mul continuous_const
        · exact continuous_const
        · simpa using continuous_charpoly_coeff _
        · simpa using continuous_const
      exact (hcont_sylv.comp (continuous_toMatrix b)).matrix_det

private theorem exists_pos_lt_eval_ne_zero {Q : ℝ[X]} (hQ : Q ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ Q.eval t ≠ 0 := by
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hfin : {t : ℝ | Q.eval t = 0}.Finite := by
    refine (Q.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot]
    exact ht
  obtain ⟨t, ht_mem, ht_not⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨t, ht_mem.1, ht_mem.2, ht_not⟩

/-- Any invertible continuous linear endomorphism on a finite-dimensional real normed space
admits an arbitrarily small multiplicative perturbation that is `N`-elementary. -/
theorem exists_small_linear_perturbation_isElementaryEnd
    (A : E →L[ℝ] E) (hA : Function.Bijective A) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : E →L[ℝ] E, ‖L‖ < ε ∧
      IsElementaryEnd N ((ContinuousLinearMap.id ℝ E + L).comp A) := by
  set d := Module.finrank ℝ E
  by_cases hd : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨0, by simpa using hε, ?_⟩
    rw [isElementaryEnd_def]
    refine ⟨fun m _ _ ↦ Function.bijective_of_subsingleton _, ?_⟩
    have hdeg : (LinearMap.charpoly
        ((ContinuousLinearMap.id ℝ E + 0).comp A).toLinearMap).natDegree = 0 := by
      rw [LinearMap.charpoly_natDegree]
      exact hd
    rw [Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) hdeg]
    exact Polynomial.separable_one
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    set b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
    set M_A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b A.toLinearMap
    set diagVals : Fin d → ℝ := fun i ↦ ((i.1 + 2 : ℕ) : ℝ)
    set M_D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal diagVals
    set D : E →L[ℝ] E := (Matrix.toLin b b M_D).toContinuousLinearMap
    set M_poly : Matrix (Fin d) (Fin d) ℝ[X] :=
      Matrix.of fun i j ↦ (1 - X) * C (M_A i j) + X * C (M_D i j)
    have hM_eval : ∀ t : ℝ,
        M_poly.map (Polynomial.evalRingHom t) = (1 - t) • M_A + t • M_D := by
      intro t
      ext i j
      simp [M_poly]
      ring
    set P_m : ℕ → ℝ[X] := fun m ↦ (M_poly ^ m - 1).det
    set P_sep : ℝ[X] :=
      (Polynomial.sylvester M_poly.charpoly M_poly.charpoly.derivative d (d - 1)).det
    set Q : ℝ[X] := P_sep * ∏ m ∈ Finset.Icc 1 N, P_m m
    have hPm_eval : ∀ (m : ℕ) (t : ℝ),
        (P_m m).eval t = (((1 - t) • M_A + t • M_D) ^ m - 1).det := by
      intro m t
      change (Polynomial.evalRingHom t) (M_poly ^ m - 1).det = _
      rw [RingHom.map_det]
      congr 1
      change (M_poly ^ m - 1).map (Polynomial.evalRingHom t) = _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
        ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hM_eval]
    have hPsep_eval : ∀ t : ℝ,
        P_sep.eval t =
          (Polynomial.sylvester ((1 - t) • M_A + t • M_D).charpoly
            ((1 - t) • M_A + t • M_D).charpoly.derivative d (d - 1)).det := by
      intro t
      change (Polynomial.evalRingHom t)
        (Polynomial.sylvester M_poly.charpoly M_poly.charpoly.derivative d (d - 1)).det = _
      rw [RingHom.map_det, ← Polynomial.sylvester_map_map,
        ← Matrix.charpoly_map, ← Polynomial.derivative_map, ← Matrix.charpoly_map, hM_eval]
    have hQ1 : Q.eval 1 ≠ 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      refine mul_ne_zero ?_ ?_
      · rw [hPsep_eval 1]
        have h1 : (1 - (1 : ℝ)) • M_A + (1 : ℝ) • M_D = M_D := by simp
        rw [h1]
        have hsepD : M_D.charpoly.Separable := by
          rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
          intro i j hij
          dsimp only [diagVals] at hij
          have : (i.1 + 2 : ℕ) = j.1 + 2 := by exact_mod_cast hij
          exact Fin.ext (by omega)
        have hmonD : M_D.charpoly.Monic := by
          rw [Matrix.charpoly_diagonal]
          exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
        have hdegD : M_D.charpoly.natDegree = d := by
          rw [Matrix.charpoly_diagonal, Polynomial.natDegree_prod_of_monic _ _
            fun i _ ↦ Polynomial.monic_X_sub_C _]
          simp
        exact (separable_iff_sylvester_det_ne_zero hdpos hmonD hdegD).mp hsepD
      · refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [hPm_eval m 1]
        have h1 : (1 - (1 : ℝ)) • M_A + (1 : ℝ) • M_D = M_D := by simp
        rw [h1]
        have hdiag : M_D ^ m - 1 = Matrix.diagonal (fun i ↦ diagVals i ^ m - 1) := by
          rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
          rfl
        rw [hdiag, Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        have hge : (2 : ℝ) ≤ diagVals i := by
          change (2 : ℝ) ≤ ((i.1 + 2 : ℕ) : ℝ)
          exact_mod_cast (by omega : 2 ≤ i.1 + 2)
        have hpow : (2 : ℝ) ≤ diagVals i ^ m := by
          calc (2 : ℝ) = 2 ^ 1 := by ring
            _ ≤ diagVals i ^ 1 := by simpa using hge
            _ ≤ diagVals i ^ m := pow_le_pow_right₀ (by linarith) hm.1
        linarith
    have hQne : Q ≠ 0 := fun h0 ↦ hQ1 (by simp [h0])
    let eA : E ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv
    set K : E →L[ℝ] E := D.comp eA.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
    set δ : ℝ := ε / (‖K‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨t, ht0, htδ, hQt⟩ := exists_pos_lt_eval_ne_zero hQne hδ
    refine ⟨t • K, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖K‖ < δ * (‖K‖ + 1) := by
            have h1 : t * ‖K‖ ≤ t * (‖K‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
            have h2 : t * (‖K‖ + 1) < δ * (‖K‖ + 1) :=
              mul_lt_mul_of_pos_right htδ (by positivity)
            linarith
        _ = ε := div_mul_cancel₀ ε (by positivity)
    · have hB : (ContinuousLinearMap.id ℝ E + t • K).comp A = (1 - t) • A + t • D := by
        ext x
        have heA : eA.symm (A x) = x := by
          change (LinearEquiv.ofBijective A.toLinearMap hA).symm (A x) = x
          exact (LinearEquiv.ofBijective A.toLinearMap hA).symm_apply_apply x
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.id_apply, smul_apply,
          sub_apply, K, ContinuousLinearEquiv.coe_coe, heA, sub_smul,
          one_smul, smul_sub]
        abel
      rw [hB, isElementaryEnd_def]
      have htmB : LinearMap.toMatrix b b ((1 - t) • A + t • D).toLinearMap =
          (1 - t) • M_A + t • M_D := by
        simp [M_A, D]
      rw [Polynomial.eval_mul, Polynomial.eval_prod] at hQt
      have hPsep_t : P_sep.eval t ≠ 0 := left_ne_zero_of_mul hQt
      have hPm_t : ∀ m ∈ Finset.Icc 1 N, (P_m m).eval t ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hQt)
      refine ⟨fun m hm1 hmN ↦ ?_, ?_⟩
      · rw [bijective_iff_det_ne_zero, ← LinearMap.det_toMatrix b]
        have htm : LinearMap.toMatrix b b
            (((1 - t) • A + t • D) ^ m - ContinuousLinearMap.id ℝ E).toLinearMap =
            ((1 - t) • M_A + t • M_D) ^ m - 1 := by
          rw [ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.toLinearMap_pow,
            ← LinearMap.toMatrix_pow, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id, htmB]
        rw [htm, ← hPm_eval m t]
        exact hPm_t m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)
      · rw [← LinearMap.charpoly_toMatrix _ b, htmB]
        have hmon : ((1 - t) • M_A + t • M_D).charpoly.Monic := by
          rw [← htmB, LinearMap.charpoly_toMatrix _ b]
          exact LinearMap.charpoly_monic _
        have hdeg : ((1 - t) • M_A + t • M_D).charpoly.natDegree = d := by
          rw [← htmB, LinearMap.charpoly_toMatrix _ b]
          exact LinearMap.charpoly_natDegree _
        rw [separable_iff_sylvester_det_ne_zero hdpos hmon hdeg, ← hPsep_eval t]
        exact hPsep_t

end ElementaryEnd

section CyclicCovector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_notMem_finset_submodule {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (S : ι → Submodule ℝ V) (hS : ∀ i ∈ s, S i ≠ ⊤) :
    ∃ x : V, ∀ i ∈ s, x ∉ S i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    by_cases hxa : x ∈ S a
    · have hane : S a ≠ ⊤ := hS a (Finset.mem_insert_self a s)
      obtain ⟨y, hy⟩ : ∃ y : V, y ∉ S a := by
        by_contra h
        push Not at h
        exact hane (eq_top_iff.mpr fun v _ ↦ h v)
      have hbad : {t : ℝ | t = 0 ∨ ∃ i ∈ s, x + t • y ∈ S i}.Finite := by
        have hbad_eq : {t : ℝ | t = 0 ∨ ∃ i ∈ s, x + t • y ∈ S i} =
            {0} ∪ ⋃ i ∈ s, {t : ℝ | x + t • y ∈ S i} := by
          ext t
          simp
        rw [hbad_eq]
        refine (Set.finite_singleton 0).union ?_
        refine s.finite_toSet.biUnion fun i hi ↦ ?_
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
        by_contra hne
        have hsub : (t₁ - t₂) • y ∈ S i := by
          have := (S i).sub_mem ht₁ ht₂
          simpa [sub_smul] using this
        have hyi : y ∈ S i := by
          have := (S i).smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hxi : x ∈ S i := by
          have := (S i).sub_mem ht₁ ((S i).smul_mem t₁ hyi)
          simpa using this
        exact hx i hi hxi
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      simp only [mem_sdiff, mem_univ, mem_ofPred_eq, true_and, not_or, not_exists, not_and] at ht
      refine ⟨x + t • y, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hi_eq | his
      · rw [hi_eq]
        intro hmem
        have hty : t • y ∈ S a := by
          have := (S a).sub_mem hmem hxa
          simpa using this
        have hya : y ∈ S a := by
          have := (S a).smul_mem t⁻¹ hty
          rwa [smul_smul, inv_mul_cancel₀ ht.1, one_smul] at this
        exact hy hya
      · exact ht.2 i his
    · refine ⟨x, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hxa
      · exact hx i his

/-- Every continuous linear endomorphism on a finite-dimensional real normed space whose
characteristic polynomial is separable admits a cyclic covector. -/
theorem exists_cyclic_covector_of_separable_charpoly
    (A : E →L[ℝ] E) (hsep : (LinearMap.charpoly A.toLinearMap).Separable) :
    ∃ w : E →L[ℝ] ℝ,
      ∀ v : E, (∀ k : Fin (Module.finrank ℝ E), w ((A ^ k.1) v) = 0) → v = 0 := by
  classical
  set d := Module.finrank ℝ E
  set b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  set M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b A.toLinearMap
  set M_C : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
  have hchar_C : M_C.charpoly = (LinearMap.charpoly A.toLinearMap).map (algebraMap ℝ ℂ) := by
    rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix A.toLinearMap b]
  have hsep_C : M_C.charpoly.Separable := by
    rw [hchar_C]
    exact hsep.map
  have hsplit_C : M_C.charpoly.Splits := IsAlgClosed.splits _
  have hdeg_C : M_C.charpoly.natDegree = d := by
    rw [hchar_C, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      LinearMap.charpoly_natDegree]
  have hnodup : M_C.charpoly.roots.Nodup := Polynomial.nodup_roots hsep_C
  have hcard : M_C.charpoly.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      (Polynomial.Splits.natDegree_eq_card_roots hsplit_C).symm, hdeg_C]
  let e_roots : Fin d ≃ M_C.charpoly.roots.toFinset :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let lam : Fin d → ℂ := fun i ↦ (e_roots i).1
  have hlam_inj : Function.Injective lam := Subtype.val_injective.comp e_roots.injective
  have hlam_root : ∀ i : Fin d, M_C.charpoly.eval (lam i) = 0 := by
    intro i
    have hmem : lam i ∈ M_C.charpoly.roots := Multiset.mem_toFinset.mp (e_roots i).2
    exact (Polynomial.mem_roots hsep_C.ne_zero).mp hmem
  have heig : ∀ i : Fin d, ∃ u : Fin d → ℂ, u ≠ 0 ∧ M_C *ᵥ u = lam i • u := by
    intro i
    have hdet : (Matrix.scalar (Fin d) (lam i) - M_C).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hlam_root i
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨u, hu0, ?_⟩
    have hsub : (Matrix.scalar (Fin d) (lam i)) *ᵥ u - M_C *ᵥ u = 0 := by
      rwa [Matrix.sub_mulVec] at hu
    have hsc : (Matrix.scalar (Fin d) (lam i)) *ᵥ u = lam i • u := by
      ext j
      simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hsc] at hsub
    exact (sub_eq_zero.mp hsub).symm
  choose u hu0 hueig using heig
  have hli : LinearIndependent ℂ u := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M_C) lam hlam_inj u fun i ↦ ?_
    rw [Module.End.hasEigenvector_iff]
    refine ⟨?_, hu0 i⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hueig i
  have hspan : Submodule.span ℂ (Set.range u) = ⊤ := by
    by_cases hd : d = 0
    · refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x = 0 := by
        ext i
        exact absurd i.2 (by omega)
      rw [hx]
      exact Submodule.zero_mem _
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      have hcard_eq : Fintype.card (Fin d) = Module.finrank ℂ (Fin d → ℂ) := by simp
      exact LinearIndependent.span_eq_top_of_card_eq_finrank hli hcard_eq
  let bu : Module.Basis (Fin d) ℂ (Fin d → ℂ) := Module.Basis.mk hli hspan.ge
  let S : Fin d → Submodule ℝ (Fin d → ℝ) := fun i ↦
    LinearMap.ker
      ({ toFun := fun w ↦ ∑ j : Fin d, (w j : ℂ) * u i j
         map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun c w ↦ by
           simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
             Complex.real_smul, Finset.mul_sum, mul_assoc] } : (Fin d → ℝ) →ₗ[ℝ] ℂ)
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin d)), S i ≠ ⊤ := by
    intro i _ htop
    have hex : ∃ j : Fin d, u i j ≠ 0 := Function.ne_iff.mp (hu0 i)
    obtain ⟨j₀, hj₀⟩ := hex
    have hmem : Pi.single j₀ (1 : ℝ) ∈ S i := by rw [htop]; trivial
    simp only [S, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk] at hmem
    have hsum :
        (∑ j : Fin d, (((Pi.single j₀ (1 : ℝ) : Fin d → ℝ) j : ℝ) : ℂ) * u i j) = u i j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    exact hj₀ (hsum ▸ hmem)
  obtain ⟨w_vec, hw_vec⟩ := exists_notMem_finset_submodule Finset.univ S hS
  let c : Fin d → ℂ := fun i ↦ ∑ j : Fin d, (w_vec j : ℂ) * u i j
  have hc : ∀ i : Fin d, c i ≠ 0 := by
    intro i
    have hi := hw_vec i (Finset.mem_univ i)
    simpa [S, c] using hi
  let w_lin : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ j : Fin d, w_vec j * b.repr v j
      map_add' := fun v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [mul_left_comm, Finset.mul_sum] }
  refine ⟨w_lin.toContinuousLinearMap, fun v hv ↦ ?_⟩
  let v_R : Fin d → ℝ := b.repr v
  let v_C : Fin d → ℂ := fun j ↦ (v_R j : ℂ)
  let α : Fin d → ℂ := bu.repr v_C
  have hv_C : v_C = ∑ i : Fin d, α i • u i := by
    have h := (bu.sum_repr v_C).symm
    simpa [bu, α] using h
  have hpow_u : ∀ (k : ℕ) (i : Fin d), (M_C ^ k) *ᵥ u i = (lam i) ^ k • u i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hueig i, smul_smul, pow_succ]
  have hpow_v : ∀ k : ℕ, (fun j ↦ (b.repr ((A ^ k) v) j : ℂ)) = (M_C ^ k) *ᵥ v_C := by
    intro k
    have hreal : (b.repr ((A ^ k) v) : Fin d → ℝ) = (M ^ k) *ᵥ v_R := by
      rw [LinearMap.toMatrix_pow, ← ContinuousLinearMap.toLinearMap_pow,
        LinearMap.toMatrix_mulVec_repr b b ((A ^ k).toLinearMap) v]
      rfl
    ext j
    have h1 := congr_fun hreal j
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    have hpow_map : (M ^ k).map (algebraMap ℝ ℂ) = M_C ^ k := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hent : ((M ^ k) j l : ℂ) = (M_C ^ k) j l := by
      rw [← hpow_map]
      rfl
    rw [hent]
  have hvand : (Matrix.vandermonde lam)ᵀ *ᵥ (fun i ↦ α i * c i) = 0 := by
    ext k
    have hk : (w_lin ((A ^ k.1) v) : ℂ) = 0 := by
      have := hv k
      simpa [LinearMap.coe_toContinuousLinearMap'] using congrArg (algebraMap ℝ ℂ) this
    simp only [w_lin, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sum, Complex.ofReal_mul] at hk
    have hpow_k := hpow_v k.1
    have hstep1 :
        ∑ j : Fin d, (w_vec j : ℂ) * ((M_C ^ k.1) *ᵥ v_C) j = 0 := by
      simpa [← hpow_k] using hk
    have hstep2 :
        (M_C ^ k.1) *ᵥ v_C = ∑ i : Fin d, (α i * (lam i) ^ k.1) • u i := by
      rw [hv_C, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hpow_u, smul_smul]
    rw [hstep2] at hstep1
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    calc ∑ i : Fin d, lam i ^ k.1 * (α i * c i)
        = ∑ i : Fin d, (α i * lam i ^ k.1) * (∑ j : Fin d, (w_vec j : ℂ) * u i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ by simp [c]; ring
      _ = ∑ i : Fin d, ∑ j : Fin d, (w_vec j : ℂ) * ((α i * lam i ^ k.1) * u i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, ∑ i : Fin d, (w_vec j : ℂ) * ((α i * lam i ^ k.1) * u i j) :=
          Finset.sum_comm
      _ = ∑ j : Fin d, (w_vec j : ℂ) * (∑ i : Fin d, (α i * lam i ^ k.1) • u i) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_apply, Finset.mul_sum]
          simp
      _ = 0 := hstep1
  have hdet_v : ((Matrix.vandermonde lam)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hlam_inj
  have hαc : (fun i ↦ α i * c i) = 0 := by
    by_contra hne
    exact hdet_v (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hvand⟩)
  have hα : α = 0 := by
    ext i
    have hi : α i * c i = 0 := congr_fun hαc i
    exact (mul_eq_zero.mp hi).resolve_right (hc i)
  have hvC0 : v_C = 0 := by simp [hv_C, hα]
  have hvR0 : b.repr v = 0 := by
    ext j
    have hj : (b.repr v j : ℂ) = 0 := congr_fun hvC0 j
    exact Complex.ofReal_eq_zero.mp hj
  exact b.repr.injective (by simpa using hvR0)

end CyclicCovector

section PeriodicOrbitPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem exists_submatrix_det_ne_zero_of_injective {d n : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (T : E →ₗ[ℝ] (Fin n → ℝ)) (hT : Function.Injective T) :
    ∃ ι : Fin d → Fin n, (Matrix.of fun k i ↦ T (b i) (ι k)).det ≠ 0 := by
  classical
  let rows : Fin n → (Fin d → ℝ) := fun j i ↦ T (b i) j
  have hspan : Submodule.span ℝ (Set.range rows) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let x : Fin d → ℝ := fun i ↦ φ (Pi.single i 1)
    have hφ_eq : ∀ y : Fin d → ℝ, φ y = ∑ i : Fin d, y i * x i := by
      intro y
      have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hx0 : x ≠ 0 := by
      intro hx
      apply hφ0
      ext y
      exact congr_fun hx y
    let v : E := ∑ i : Fin d, x i • b i
    have hTv : T v = 0 := by
      ext j
      have hj : rows j ∈ LinearMap.ker φ :=
        hφker (Submodule.subset_span (Set.mem_range_self j))
      rw [LinearMap.mem_ker, hφ_eq] at hj
      simp only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      simpa [rows, mul_comm] using hj
    have hv0 : v = 0 := hT (by rwa [map_zero])
    have hx0' : x = 0 := by
      ext i
      have := congr_arg (fun z ↦ b.repr z i) hv0
      simpa [v, Finsupp.single_apply] using this
    exact hx0 hx0'
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℝ (Set.range rows)
  have hI_top : Submodule.span ℝ I = ⊤ := by rw [hI_span, hspan]
  have : Fintype I := Set.Finite.fintype (Set.finite_range rows |>.subset hI_sub)
  let bI : Module.Basis I ℝ (Fin d → ℝ) :=
    Module.Basis.mk hI_li (by simpa [Subtype.range_coe] using hI_top.ge)
  have hcard : Fintype.card I = d := by
    have := Module.finrank_eq_card_basis bI
    simpa using this.symm
  let eI : Fin d ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hpick : ∀ k : Fin d, ∃ j : Fin n, rows j = (eI k).1 := fun k ↦ hI_sub (eI k).2
  choose ι hι using hpick
  refine ⟨ι, ?_⟩
  let b' : Module.Basis (Fin d) ℝ (Fin d → ℝ) := bI.reindex eI.symm
  have hdet : (Pi.basisFun ℝ (Fin d)).det b' ≠ 0 :=
    (Module.Basis.isUnit_det (Pi.basisFun ℝ (Fin d)) b').ne_zero
  rw [Pi.basisFun_det_apply] at hdet
  convert hdet using 2
  ext k i
  simp [b', bI, ← hι k, rows]

omit [FiniteDimensional ℝ E] in
private theorem injective_of_submatrix_det_ne_zero {d n : ℕ}
    (b : Module.Basis (Fin d) ℝ E) (T : E →ₗ[ℝ] (Fin n → ℝ))
    (ι : Fin d → Fin n) (hdet : (Matrix.of fun k i ↦ T (b i) (ι k)).det ≠ 0) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let x : Fin d → ℝ := b.repr v
  have hmul : (Matrix.of fun k i ↦ T (b i) (ι k)) *ᵥ x = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hv_eq : v = ∑ i : Fin d, x i • b i := (b.sum_repr v).symm
    have hTv : T v (ι k) = 0 := congr_fun hv (ι k)
    rw [hv_eq, map_sum] at hTv
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hTv
    simpa [mul_comm] using hTv
  have hx0 : x = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hne, hmul⟩)
  exact b.repr.injective (by simpa [x] using hx0)

private def orbitJetMap {p n : ℕ} (hp : 1 ≤ p) (A : E →L[ℝ] E)
    (r : Fin p) (ℓ : Fin p → (E →L[ℝ] ℝ)) : E →ₗ[ℝ] (Fin n → ℝ) where
  toFun v j := ℓ ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩ ((A ^ ((j.1 + r.1) / p)) v)
  map_add' v₁ v₂ := by ext j; simp
  map_smul' c v := by ext j; simp

private theorem exists_single_r_injective {p n : ℕ} (hp : 1 ≤ p)
    (hn : Module.finrank ℝ E ≤ n) (A : E →L[ℝ] E)
    (hsep : (LinearMap.charpoly A.toLinearMap).Separable) (r : Fin p) :
    ∃ η : Fin p → (E →L[ℝ] ℝ), Function.Injective (orbitJetMap (n := n) hp A r η) := by
  set d := Module.finrank ℝ E
  by_cases hd : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨0, Function.injective_of_subsingleton _⟩
  · have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero hd) hn
    obtain ⟨w, hw⟩ := exists_cyclic_covector_of_separable_charpoly A hsep
    let q : Fin p → ℕ := fun u ↦ (n + (p - 1 - u.1)) / p
    have hq_iff : ∀ (u : Fin p) (a : ℕ), a < q u ↔ p * a + u.1 < n := by
      intro u a
      have hu : u.1 ≤ p - 1 := by omega
      have h1 : a < (n + (p - 1 - u.1)) / p ↔ a + 1 ≤ (n + (p - 1 - u.1)) / p := by omega
      rw [h1, Nat.le_div_iff_mul_le (by omega)]
      have hmul : (a + 1) * p = p * a + p := by ring
      omega
    have hq_sum : ∑ u : Fin p, q u = n := by
      let f : (Σ u : Fin p, Fin (q u)) → Fin n := fun ⟨u, a⟩ ↦
        ⟨p * a.1 + u.1, (hq_iff u a.1).mp a.2⟩
      let g : Fin n → (Σ u : Fin p, Fin (q u)) := fun j ↦
        ⟨⟨j.1 % p, Nat.mod_lt _ hp⟩, ⟨j.1 / p, (hq_iff _ _).mpr (by
          dsimp only
          have := Nat.div_add_mod j.1 p
          omega)⟩⟩
      have hfg : Function.LeftInverse g f := by
        rintro ⟨u, a⟩
        have hmod : (p * a.1 + u.1) % p = u.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
        have hdiv : (p * a.1 + u.1) / p = a.1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt u.2, add_zero]
        refine Sigma.ext ?_ ?_
        · ext
          exact hmod
        · refine (Fin.heq_ext_iff ?_).mpr ?_
          · congr 1
            ext
            exact hmod
          · exact hdiv
      have hgf : Function.RightInverse g f := by
        intro j
        ext
        dsimp [f, g]
        exact Nat.div_add_mod j.1 p
      have hcard := Fintype.card_congr (Equiv.mk f g hfg hgf)
      simpa using hcard
    let prefixSum : ℕ → ℕ := fun m ↦ ∑ u ∈ Finset.univ.filter (fun u : Fin p ↦ u.1 < m), q u
    have hprefix_zero : prefixSum 0 = 0 := by simp [prefixSum]
    have hprefix_succ : ∀ (m : ℕ) (hm : m < p),
        prefixSum (m + 1) = prefixSum m + q ⟨m, hm⟩ := by
      intro m hm
      simp only [prefixSum]
      have hfilt :
          Finset.univ.filter (fun u : Fin p ↦ u.1 < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun u : Fin p ↦ u.1 < m)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · ring
      · simp
    have hprefix_p : prefixSum p = n := by
      simp [prefixSum, hq_sum]
    have hq0_pos : 1 ≤ q ⟨0, hp⟩ := by
      have : 0 < q ⟨0, hp⟩ := (hq_iff ⟨0, hp⟩ 0).mpr (by simpa using hn_pos)
      omega
    have hprefix_pos : ∀ (u : Fin p), 0 < u.1 → 1 ≤ prefixSum u.1 := by
      intro u hu
      have hmem : ⟨0, hp⟩ ∈ Finset.univ.filter (fun v : Fin p ↦ v.1 < u.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hu
      exact le_trans hq0_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
    let δ : Fin p → Fin p := fun s ↦ ⟨(s.1 + p - r.1) % p, Nat.mod_lt _ hp⟩
    let ms : Fin p → ℕ := fun s ↦ if r.1 ≤ s.1 then 0 else 1
    let offset : Fin p → ℕ := fun s ↦ prefixSum (δ s).1 - ms s
    have hms_le : ∀ s : Fin p, ms s ≤ prefixSum (δ s).1 := by
      intro s
      by_cases hrs : r.1 ≤ s.1
      · simp only [ms, hrs, ↓reduceIte, Nat.zero_le]
      · simp only [ms, hrs, ↓reduceIte]
        have hδ_pos : 0 < (δ s).1 := by
          dsimp [δ]
          have : s.1 + p - r.1 < p := by omega
          rw [Nat.mod_eq_of_lt this]
          omega
        exact hprefix_pos (δ s) hδ_pos
    let η : Fin p → (E →L[ℝ] ℝ) := fun s ↦ w.comp (A ^ offset s)
    refine ⟨η, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine hw v fun k ↦ ?_
    have hk_lt : k.1 < n := lt_of_lt_of_le k.2 hn
    have hblock : ∃ u : Fin p, prefixSum u.1 ≤ k.1 ∧ k.1 < prefixSum u.1 + q u := by
      have hex : ∃ m : ℕ, m < p ∧ prefixSum m ≤ k.1 ∧ k.1 < prefixSum (m + 1) := by
        have hS : (Finset.filter (fun m ↦ prefixSum m ≤ k.1) (Finset.range (p + 1))).Nonempty :=
          ⟨0, by simp [hprefix_zero]⟩
        let m := (Finset.filter (fun m ↦ prefixSum m ≤ k.1) (Finset.range (p + 1))).max' hS
        have hm_mem := Finset.max'_mem _ hS
        simp only [Finset.mem_filter, Finset.mem_range] at hm_mem
        have hm_lt : m < p := by
          by_contra hge
          have hmp : m = p := by omega
          have hm_le : prefixSum m ≤ k.1 := hm_mem.2
          rw [hmp, hprefix_p] at hm_le
          omega
        have hm1_gt : k.1 < prefixSum (m + 1) := by
          by_contra hle
          push Not at hle
          have hmem1 : m + 1 ∈
              Finset.filter (fun m ↦ prefixSum m ≤ k.1) (Finset.range (p + 1)) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hle⟩
          have hle_max := Finset.le_max' _ _ hmem1
          omega
        exact ⟨m, hm_lt, hm_mem.2, hm1_gt⟩
      obtain ⟨m, hm_lt, h1, h2⟩ := hex
      rw [hprefix_succ m hm_lt] at h2
      exact ⟨⟨m, hm_lt⟩, h1, h2⟩
    obtain ⟨u, hu1, hu2⟩ := hblock
    let a : ℕ := k.1 - prefixSum u.1
    have ha_lt : a < q u := by omega
    let j_val : ℕ := p * a + u.1
    have hj_lt : j_val < n := (hq_iff u a).mp ha_lt
    let j : Fin n := ⟨j_val, hj_lt⟩
    let s : Fin p := ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩
    have hδs : δ s = u := by
      ext
      dsimp [δ, s, j, j_val]
      have h1 : (p * a + u.1 + r.1) % p = (u.1 + r.1) % p := by
        rw [add_assoc, Nat.mul_add_mod]
      rw [h1]
      by_cases hur : u.1 + r.1 < p
      · rw [Nat.mod_eq_of_lt hur]
        have : u.1 + r.1 + p - r.1 = p + u.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt u.2]
      · have h2 : (u.1 + r.1) % p = u.1 + r.1 - p := by
          have : u.1 + r.1 = p + (u.1 + r.1 - p) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2]
        have : u.1 + r.1 - p + p - r.1 = u.1 := by omega
        rw [this, Nat.mod_eq_of_lt u.2]
    have hdiv : (j.1 + r.1) / p = ms s + a := by
      have hs_val : s.1 = (u.1 + r.1) % p := by
        dsimp [s, j, j_val]
        rw [add_assoc, Nat.mul_add_mod]
      dsimp [ms]
      rw [hs_val]
      dsimp [j, j_val]
      by_cases hur : u.1 + r.1 < p
      · have hmod : (u.1 + r.1) % p = u.1 + r.1 := Nat.mod_eq_of_lt hur
        have hrs : r.1 ≤ (u.1 + r.1) % p := by omega
        simp only [hrs, ↓reduceIte, zero_add]
        rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hur, add_zero]
      · have hmod : (u.1 + r.1) % p = u.1 + r.1 - p := by
          have : u.1 + r.1 = p + (u.1 + r.1 - p) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hrs : ¬ r.1 ≤ (u.1 + r.1) % p := by omega
        simp only [hrs, ↓reduceIte]
        have hrew : p * a + u.1 + r.1 = p * (a + 1) + (u.1 + r.1 - p) := by
          have : p * (a + 1) = p * a + p := by ring
          omega
        rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        omega
    have hvj : η s ((A ^ ((j.1 + r.1) / p)) v) = 0 := congr_fun hv j
    have hexp : offset s + (j.1 + r.1) / p = k.1 := by
      rw [hdiv]
      dsimp [offset]
      have hle := hms_le s
      rw [hδs] at hle ⊢
      omega
    have hcomp : η s ((A ^ ((j.1 + r.1) / p)) v) = w ((A ^ k.1) v) := by
      simp only [η, ContinuousLinearMap.comp_apply]
      rw [← mul_apply_eq_comp, ← pow_add, hexp]
    rwa [hcomp] at hvj

/-- Given a finite-dimensional real endomorphism `A` with separable characteristic polynomial,
an initial family of covectors `ℓ₀ : Fin p → (E →L[ℝ] ℝ)`, and `n ≥ dim E`, there exists an
arbitrarily small perturbation `η` such that every cyclic shift of the `n`-step periodic-orbit
delay-jet map for `ℓ₀ + η` is injective. -/
theorem exists_periodic_orbit_jet_perturbation
    {p n : ℕ} (hp : 1 ≤ p) (hn : Module.finrank ℝ E ≤ n)
    (A : E →L[ℝ] E) (hsep : (LinearMap.charpoly A.toLinearMap).Separable)
    (ℓ₀ : Fin p → (E →L[ℝ] ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Fin p → (E →L[ℝ] ℝ), (∀ r, ‖η r‖ < ε) ∧
      ∀ (r : Fin p) (v : E),
        (∀ j : Fin n,
          (ℓ₀ ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩ + η ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩)
            ((A ^ ((j.1 + r.1) / p)) v) = 0) → v = 0 := by
  classical
  set d := Module.finrank ℝ E
  set b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  have hsingle : ∀ r : Fin p, ∃ (ηr : Fin p → (E →L[ℝ] ℝ)) (ιr : Fin d → Fin n),
      (Matrix.of fun k i ↦ orbitJetMap hp A r ηr (b i) (ιr k)).det ≠ 0 := by
    intro r
    obtain ⟨ηr, hinj⟩ := exists_single_r_injective hp hn A hsep r
    obtain ⟨ιr, hdet⟩ := exists_submatrix_det_ne_zero_of_injective b (orbitJetMap hp A r ηr) hinj
    exact ⟨ηr, ιr, hdet⟩
  choose η_single ι hdet_single using hsingle
  let P : Fin p → (Fin p → (E →L[ℝ] ℝ)) → ℝ := fun r η ↦
    (Matrix.of fun k i ↦ orbitJetMap hp A r η (b i) (ι r k)).det
  let segPoly : Fin p → (Fin p → (E →L[ℝ] ℝ)) → (Fin p → (E →L[ℝ] ℝ)) → ℝ[X] :=
    fun r u v ↦
      (Matrix.of fun k i ↦
        (1 - X) * C (orbitJetMap hp A r u (b i) (ι r k)) +
          X * C (orbitJetMap hp A r v (b i) (ι r k))).det
  have hseg_eval : ∀ (r : Fin p) (u v : Fin p → (E →L[ℝ] ℝ)) (t : ℝ),
      (segPoly r u v).eval t = P r ((1 - t) • u + t • v) := by
    intro r u v t
    change (Polynomial.evalRingHom t) (segPoly r u v) = _
    simp only [segPoly, P]
    rw [RingHom.map_det]
    congr 1
    ext k i
    simp [orbitJetMap]
    ring
  have hsimul : ∀ S : Finset (Fin p), ∃ η : Fin p → (E →L[ℝ] ℝ), ∀ r ∈ S, P r η ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert r₀ S hr₀ ih =>
      obtain ⟨u, hu⟩ := ih
      let v := η_single r₀
      let H : ℝ[X] := segPoly r₀ u v * ∏ r ∈ S, segPoly r u v
      have hHne : H ≠ 0 := by
        refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
        · intro h0
          have h1 : (segPoly r₀ u v).eval 1 = 0 := by simp [h0]
          rw [hseg_eval] at h1
          have h1' : (1 - (1 : ℝ)) • u + (1 : ℝ) • v = v := by simp
          rw [h1'] at h1
          exact hdet_single r₀ h1
        · intro h0
          have h0' : (segPoly r u v).eval 0 = 0 := by simp [h0]
          rw [hseg_eval] at h0'
          have h0'' : (1 - (0 : ℝ)) • u + (0 : ℝ) • v = u := by simp
          rw [h0''] at h0'
          exact hu r hr h0'
      obtain ⟨t, _, _, hHt⟩ := exists_pos_lt_eval_ne_zero hHne one_pos
      refine ⟨(1 - t) • u + t • v, fun r hr ↦ ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_prod] at hHt
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · rw [← hseg_eval]
        exact left_ne_zero_of_mul hHt
      · rw [← hseg_eval]
        exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hHt) r hrS
  obtain ⟨η_star, hη_star⟩ := hsimul Finset.univ
  let K : ℝ[X] := ∏ r : Fin p, segPoly r ℓ₀ η_star
  have hKne : K ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ h0 ↦ ?_
    have h1 : (segPoly r ℓ₀ η_star).eval 1 = 0 := by simp [h0]
    rw [hseg_eval] at h1
    have h1' : (1 - (1 : ℝ)) • ℓ₀ + (1 : ℝ) • η_star = η_star := by simp
    rw [h1'] at h1
    exact hη_star r (Finset.mem_univ r) h1
  let M_norm : ℝ := ∑ r : Fin p, ‖η_star r‖
  have hM_nonneg : 0 ≤ M_norm := Finset.sum_nonneg fun r _ ↦ norm_nonneg _
  let δ : ℝ := min (1 / 2) (ε / (2 * (M_norm + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨s, hs0, hsδ, hKs⟩ := exists_pos_lt_eval_ne_zero hKne hδ
  have hs_half : s < 1 / 2 := lt_of_lt_of_le hsδ (min_le_left _ _)
  have h1ms_pos : 0 < 1 - s := by linarith
  have h1ms_ge : 1 / 2 ≤ 1 - s := by linarith
  let t : ℝ := s / (1 - s)
  have ht_pos : 0 < t := div_pos hs0 h1ms_pos
  have ht_le : t ≤ 2 * s := by
    rw [div_le_iff₀ h1ms_pos]
    nlinarith
  refine ⟨t • η_star, ?_, ?_⟩
  · intro r
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hnr : ‖η_star r‖ ≤ M_norm :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (η_star i)) (Finset.mem_univ r)
    have hs_eps : s < ε / (2 * (M_norm + 1)) := lt_of_lt_of_le hsδ (min_le_right _ _)
    calc t * ‖η_star r‖ ≤ (2 * s) * ‖η_star r‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ ≤ (2 * s) * (M_norm + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = s * (2 * (M_norm + 1)) := by ring
      _ < (ε / (2 * (M_norm + 1))) * (2 * (M_norm + 1)) :=
          mul_lt_mul_of_pos_right hs_eps (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · intro r v hv
    rw [Polynomial.eval_prod] at hKs
    have hPr : P r ((1 - s) • ℓ₀ + s • η_star) ≠ 0 := by
      rw [← hseg_eval]
      exact Finset.prod_ne_zero_iff.mp hKs r (Finset.mem_univ r)
    have hinj : Function.Injective (orbitJetMap hp A r ((1 - s) • ℓ₀ + s • η_star)) :=
      injective_of_submatrix_det_ne_zero b _ (ι r) hPr
    have hzero : orbitJetMap (n := n) hp A r ((1 - s) • ℓ₀ + s • η_star) v = 0 := by
      ext j
      simp only [orbitJetMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
        add_apply, smul_apply, smul_eq_mul, Pi.zero_apply]
      have hvj := hv j
      simp only [Pi.smul_apply, add_apply, smul_apply, smul_eq_mul] at hvj
      have hmul : (1 - s) * (ℓ₀ ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩ ((A ^ ((j.1 + r.1) / p)) v) +
          t * η_star ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩ ((A ^ ((j.1 + r.1) / p)) v)) = 0 := by
        rw [hvj, mul_zero]
      have ht_cancel : (1 - s) * t = s := mul_div_cancel₀ s h1ms_pos.ne'
      linear_combination hmul -
        η_star ⟨(j.1 + r.1) % p, Nat.mod_lt _ hp⟩ ((A ^ ((j.1 + r.1) / p)) v) * ht_cancel
    exact hinj (by rwa [map_zero])

end PeriodicOrbitPerturbation

section ShiftDifference

/-- The finite shift-difference map `x ↦ (x_j - x_{j + r})_{j < n}` admits a linear right
inverse `R : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + r) → ℝ)` whenever `1 ≤ r`. -/
theorem exists_rightInverse_shiftDiff (n r : ℕ) (hr : 1 ≤ r) :
    ∃ R : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + r) → ℝ),
      ∀ (b : Fin n → ℝ) (j : Fin n),
        R b ⟨j.1, by omega⟩ - R b ⟨j.1 + r, by omega⟩ = b j := by
  let extB : (Fin n → ℝ) → ℕ → ℝ := fun b m ↦ if h : m < n then b ⟨m, h⟩ else 0
  let R : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + r) → ℝ) :=
    { toFun := fun b k ↦ -∑ q ∈ Finset.range (k.1 / r), extB b (k.1 % r + q * r)
      map_add' := fun b₁ b₂ ↦ by
        ext k
        simp only [Pi.add_apply, ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases h : k.1 % r + q * r < n <;> simp [extB, h]
      map_smul' := fun c b ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases h : k.1 % r + q * r < n <;> simp [extB, h] }
  refine ⟨R, fun b j ↦ ?_⟩
  simp only [R, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Nat.add_div_right j.1 (by omega), Nat.add_mod_right, Finset.sum_range_succ]
  have hmod : j.1 % r + j.1 / r * r = j.1 := by
    have := Nat.div_add_mod j.1 r
    nlinarith
  rw [hmod]
  have hext : extB b j.1 = b j := dite_eq_left j.2
  rw [hext]
  ring

end ShiftDifference

end Dynamics
