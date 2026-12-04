module

public import PaperLib.Optimization.Convex.StateSpace.CompositeCopy
public import PaperLib.Optimization.Convex.StateSpace.Barycenter
public import PaperLib.Optimization.Convex.StateSpace.ExchangeableSimplex

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.OuterMeasure.AE

/-!
# Multipartite and Bipartite GPT De Finetti Representation Theorems

Partial-trace operators and the multipartite and bipartite de Finetti representation theorems for
exchangeable, marginal-compatible state sequences on general compact convex state spaces:

1. **Single-Step Partial Trace**: `PaperLib.Optimization.StateSpace.partialTraceSucc`.
2. **Multipartite and Bipartite GPT De Finetti Theorems**:
   `PaperLib.Optimization.StateSpace.exists_representingMeasure_multipartite` and
   `PaperLib.Optimization.StateSpace.exists_representingMeasure_bipartite` (together with their
   Bochner integral corollaries `eq_integral_tprodEvalState_multipartite` and
   `eq_integral_tprodEvalState_bipartite`), representing any normalized, positive, permutation-
   invariant, partial-trace-compatible sequence of composite states as a mixture of independent
   product evaluation states over a Borel probability measure.

## Main definitions

- `PaperLib.Optimization.StateSpace.partialTraceSucc`: single-step partial trace evaluating the
  last tensor factor at `AffineFun.unitEffect K`.

## Main results

- `PaperLib.Optimization.StateSpace.partialTraceSucc_tprod`: action on elementary product tensors.
- `PaperLib.Optimization.StateSpace.exists_representingMeasure_multipartite`,
  `PaperLib.Optimization.StateSpace.eq_integral_tprodEvalState_multipartite`: multipartite GPT de
  Finetti representation and Bochner integral corollary.
- `PaperLib.Optimization.StateSpace.exists_representingMeasure_bipartite`,
  `PaperLib.Optimization.StateSpace.eq_integral_tprodEvalState_bipartite`: bipartite GPT de Finetti
  representation and Bochner integral corollary.

## References

- Erik M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Springer-Verlag, Berlin, 1971,
  DOI `10.1007/978-3-642-65009-3`.
- Robert R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics 1757,
  Springer-Verlag, Berlin, 2001, DOI `10.1007/b76887`.
- Isaac Namioka and Robert R. Phelps, "Tensor products of compact convex sets", *Pacific Journal
  of Mathematics* 31 (1969), 469–480, DOI `10.2140/pjm.1969.31.469`.
- Persi Diaconis and David Freedman, "Finite Exchangeable Sequences", *The Annals of Probability*
  8 (1980), 745–764, DOI `10.1214/aop/1176994663`.
- Carlton M. Caves, Christopher A. Fuchs, and Rüdiger Schack, "Unknown quantum states: The
  quantum de Finetti representation", *Journal of Mathematical Physics* 43 (2002), 4537–4559,
  DOI `10.1063/1.1494475`.
- Jonathan Barrett and Matthew Leifer, "The de Finetti theorem for test spaces", *New Journal of
  Physics* 11 (2009), 033024, DOI `10.1088/1367-2630/11/3/033024`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace PaperLib.Optimization.StateSpace

/-! ### Partial trace and GPT de Finetti representation theorems -/

section DeFinettiRepresentation

section PartialTrace
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

private lemma update_last_castSucc {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (u : Fin (n + 1) → α) (x : α) :
    (fun r : Fin n ↦ Function.update u (Fin.last n) x r.castSucc) = fun r ↦ u r.castSucc :=
  funext fun r ↦ Function.update_of_ne (Fin.castSucc_ne_last r) _ _

private lemma update_castSucc_castSucc {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (u : Fin (n + 1) → α) (i : Fin n) (x : α) :
    (fun r : Fin n ↦ Function.update u i.castSucc x r.castSucc) =
      Function.update (fun r : Fin n ↦ u r.castSucc) i x :=
  funext fun r ↦ by
    by_cases hr : r = i
    · subst hr; simp [Function.update_self]
    · rw [Function.update_of_ne hr, Function.update_of_ne (Fin.castSucc_inj.ne.mpr hr)]

private noncomputable def partialTraceSuccMultilinear (K : StateSpace X) (n : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n + 1) ↦ StrongDual ℝ (AffineFun K))
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) where
  toFun u := (u (Fin.last n) (AffineFun.unitEffect K)) • (⨂ₜ[ℝ] (r : Fin n), u r.castSucc)
  map_update_add' u r₀ v w := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) r₀
    · simp only [Function.update_self, add_apply, add_smul, update_last_castSucc]
    · have hne : ∀ x, Function.update u i.castSucc x (Fin.last n) = u (Fin.last n) :=
        fun x ↦ Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _
      simp only [hne, update_castSucc_castSucc, (PiTensorProduct.tprod ℝ).map_update_add, smul_add]
  map_update_smul' u r₀ c v := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) r₀
    · simp only [Function.update_self, smul_apply, smul_eq_mul, smul_smul, RingHom.id_apply,
        update_last_castSucc]
    · have hne : ∀ x, Function.update u i.castSucc x (Fin.last n) = u (Fin.last n) :=
        fun x ↦ Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _
      simp only [hne, update_castSucc_castSucc, (PiTensorProduct.tprod ℝ).map_update_smul,
        RingHom.id_apply]
      rw [smul_comm]

/-- Single-step partial trace `⨂^{n+1} A(K)^* →ₗ[ℝ] ⨂^n A(K)^*` evaluating the last tensor
factor at `AffineFun.unitEffect K`. -/
noncomputable def partialTraceSucc (K : StateSpace X) (n : ℕ) :
    (⨂[ℝ] (_ : Fin (n + 1)), StrongDual ℝ (AffineFun K)) →ₗ[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) :=
  PiTensorProduct.lift (partialTraceSuccMultilinear K n)

/-- Action of `PaperLib.Optimization.StateSpace.partialTraceSucc` on elementary product tensors. -/
@[simp]
theorem partialTraceSucc_tprod (K : StateSpace X) (n : ℕ)
    (u : Fin (n + 1) → StrongDual ℝ (AffineFun K)) :
    partialTraceSucc K n (⨂ₜ[ℝ] r, u r) =
      (u (Fin.last n) (AffineFun.unitEffect K)) • (⨂ₜ[ℝ] (r : Fin n), u r.castSucc) := by
  change PiTensorProduct.lift (partialTraceSuccMultilinear K n) (⨂ₜ[ℝ] r, u r) = _
  rw [PiTensorProduct.lift.tprod]; rfl

end PartialTrace

section MultipartitePairingHelpers
variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]

private lemma multipartite_eq_of_tprod_tprod {m n : ℕ} {M : Fin m → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)] {F : Type*}
    [AddCommMonoid F] [Module ℝ F]
    (L₁ L₂ : (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), M i) →ₗ[ℝ] F)
    (h : ∀ u : ∀ i : Fin m, Fin n → M i,
      L₁ (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r) = L₂ (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, u i r))
    (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), M i) : L₁ z = L₂ z := by
  classical
  refine z.induction_on (fun c v ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
  simp only [map_smul]; congr 1
  have hind : ∀ (k : ℕ) (s : Finset (Fin m)), (Finset.univ \ s).card = k →
      ∀ v : ∀ i : Fin m, ⨂[ℝ] (_ : Fin n), M i,
      (∀ i ∈ s, ∃ u : Fin n → M i, v i = ⨂ₜ[ℝ] r, u r) →
      L₁ (⨂ₜ[ℝ] i, v i) = L₂ (⨂ₜ[ℝ] i, v i) := by
    intro k; induction k with
    | zero =>
      intro s hcard v hv
      have hs : s = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ s)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
      choose u hu using fun i ↦ hv i (hs ▸ Finset.mem_univ i)
      simp only [hu]; exact h u
    | succ k ih =>
      intro s hcard v hv
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
      have hi₀_not : i₀ ∉ s := (Finset.mem_sdiff.mp hi₀).2
      have hv_base : ∀ v₀ : ⨂[ℝ] (_ : Fin n), M i₀,
          (∃ u₀ : Fin n → M i₀, v₀ = ⨂ₜ[ℝ] r, u₀ r) →
          L₁ (⨂ₜ[ℝ] i, Function.update v i₀ v₀ i) = L₂ (⨂ₜ[ℝ] i, Function.update v i₀ v₀ i) :=
        fun v₀ hv₀ ↦ ih (insert i₀ s) (by
          have hsdiff : Finset.univ \ insert i₀ s = (Finset.univ \ s).erase i₀ := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hsdiff, Finset.card_erase_of_mem hi₀, hcard, Nat.add_sub_cancel])
          (Function.update v i₀ v₀) fun i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | his
            · simpa using hv₀
            · rw [Function.update_of_ne (by rintro rfl; exact hi₀_not his)]; exact hv i his
      have hv_all : ∀ w : ⨂[ℝ] (_ : Fin n), M i₀,
          L₁ (⨂ₜ[ℝ] i, Function.update v i₀ w i) = L₂ (⨂ₜ[ℝ] i, Function.update v i₀ w i) :=
        fun w ↦ w.induction_on
          (fun r u₀ ↦ by
            have hsmul : (⨂ₜ[ℝ] i, Function.update v i₀ (r • ⨂ₜ[ℝ] x, u₀ x) i) =
                r • (⨂ₜ[ℝ] i, Function.update v i₀ (⨂ₜ[ℝ] x, u₀ x) i) :=
              (PiTensorProduct.tprod ℝ).map_update_smul v i₀ r (⨂ₜ[ℝ] x, u₀ x)
            rw [hsmul, map_smul, map_smul]
            exact congrArg (r • ·) (hv_base _ ⟨u₀, rfl⟩))
          (fun _ _ hx hy ↦ by
            rw [(PiTensorProduct.tprod ℝ).map_update_add, map_add, map_add, hx, hy])
      simpa [Function.update_eq_self] using hv_all (v i₀)
  exact hind _ ∅ rfl v fun _ hmem ↦ absurd hmem (Finset.notMem_empty _)

private lemma multipartiteCopyPairing_permAction (K : ∀ i : Fin m, StateSpace (X i))
    (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n))
    (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
    (f : ∀ i : Fin m, Fin n → AffineFun (K i)) :
    multipartiteCopyPairing K n (multipartitePermAction K n σ z) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
      multipartiteCopyPairing K n z (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i (σ i r)) := by
  refine z.induction_on (fun c v ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, multipartitePermAction_tprod,
    multipartiteCopyPairing_tprod]
  exact congrArg (c * ·) (Finset.prod_congr rfl fun i _ ↦
    piTensorDualPairing_permAction (K i) n (σ i) (v i) (f i))

private lemma multipartiteCopyPairing_marginalMap (K : ∀ i : Fin m, StateSpace (X i))
    {k n : ℕ} (hkn : k ≤ n)
    (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
    (f : ∀ i : Fin m, Fin k → AffineFun (K i)) :
    multipartiteCopyPairing K k (multipartiteMarginal K hkn z) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
      multipartiteCopyPairing K n z
        (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (r : Fin n),
          if hr : r.1 < k then f i ⟨r.1, hr⟩ else AffineFun.unitEffect (K i)) := by
  refine multipartite_eq_of_tprod_tprod
    (((multipartiteCopyPairing K k).flip (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r)).comp
      (multipartiteMarginal K hkn))
    ((multipartiteCopyPairing K n).flip (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (r : Fin n),
      if hr : r.1 < k then f i ⟨r.1, hr⟩ else AffineFun.unitEffect (K i)))
    (fun u ↦ ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, multipartiteMarginal_tprod_tprod,
    multipartiteCopyPairing_tprod]
  exact Finset.prod_congr rfl fun i _ ↦ piTensorDualPairing_marginalMap (K i) hkn _ (f i)

end MultipartitePairingHelpers

section BasisAndTwoTensorHelpers

private lemma compactSpace_stateSpace {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (K : StateSpace Y) : CompactSpace K :=
  isCompact_iff_compactSpace.mp K.isCompact'

private lemma secondCountable_stateSpace {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [FiniteDimensional ℝ Y] [T2Space Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (K : StateSpace Y) : SecondCountableTopology K := by
  have : SecondCountableTopology Y :=
    (Module.finBasis ℝ Y).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  exact (Topology.IsInducing.subtypeVal (t := (K : Set Y))).secondCountableTopology

private noncomputable def coeStrongDualEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E :=
  (LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℝ)
    ⟨ContinuousLinearMap.coe_injective,
      fun l ↦ ⟨⟨l, l.continuous_of_finiteDimensional⟩, rfl⟩⟩).symm

private noncomputable def dualBasisStrongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) : Module.Basis ι ℝ (StrongDual ℝ E) :=
  b.dualBasis.map (coeStrongDualEquiv E)

private lemma dualBasisStrongDual_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (j k : ι) :
    dualBasisStrongDual b j (b k) = if j = k then 1 else 0 := by
  have h1 : (coeStrongDualEquiv E).symm (dualBasisStrongDual b j) = b.dualBasis j :=
    (coeStrongDualEquiv E).symm_apply_apply (b.dualBasis j)
  have h2 : dualBasisStrongDual b j (b k) = b.dualBasis j (b k) :=
    congrFun (congrArg DFunLike.coe h1) (b k)
  rw [h2, Module.Basis.dualBasis_apply_self]; exact if_congr eq_comm rfl rfl

private lemma repr_piTensor_dualBasisStrongDual {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (K : StateSpace X) {n d : ℕ} (b : Module.Basis (Fin d) ℝ (AffineFun K))
    (z : ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K)) (q : Fin n → Fin d) :
    (Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual b).repr z q =
      piTensorDualPairing (fun _ : Fin n ↦ K) z (⨂ₜ[ℝ] r, b (q r)) := by
  refine z.induction_on (fun c u ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ by simp [hx₁, hx₂])
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    Basis.piTensorProduct_repr_tprod_apply, piTensorDualPairing_tprod_tprod]
  congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hev := congrArg (fun φ : StrongDual ℝ (AffineFun K) ↦ φ (b (q r)))
    ((dualBasisStrongDual b).sum_repr (u r))
  rw [sum_apply] at hev
  simpa only [smul_apply, smul_eq_mul, dualBasisStrongDual_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hev

private def pairDep {M : Fin 2 → Type*} (a : M 0) (b : M 1) : ∀ i : Fin 2, M i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private lemma pairDep_update_left {M : Fin 2 → Type*} (a x : M 0) (b : M 1) :
    pairDep x b = Function.update (pairDep a b) 0 x := by ext i; fin_cases i <;> rfl

private lemma pairDep_update_right {M : Fin 2 → Type*} (a : M 0) (b x : M 1) :
    pairDep a x = Function.update (pairDep a b) 1 x := by ext i; fin_cases i <;> rfl

private noncomputable def finTwoTensorEquiv (M : Fin 2 → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] :
    (M 0 ⊗[ℝ] M 1) ≃ₗ[ℝ] ⨂[ℝ] (i : Fin 2), M i :=
  let tprod := (PiTensorProduct.tprod ℝ : (∀ i : Fin 2, M i) →ₘₗ[ℝ] ⨂[ℝ] (i : Fin 2), M i)
  let bilin : M 0 →ₗ[ℝ] M 1 →ₗ[ℝ] ⨂[ℝ] (i : Fin 2), M i := LinearMap.mk₂ ℝ
    (fun a b ↦ tprod (pairDep a b))
    (fun a₁ a₂ b ↦ by rw [pairDep_update_left a₁ (a₁ + a₂) b, tprod.map_update_add,
      ← pairDep_update_left, ← pairDep_update_left])
    (fun r a b ↦ by rw [pairDep_update_left a (r • a) b, tprod.map_update_smul, RingHom.id_apply,
      ← pairDep_update_left])
    (fun a b₁ b₂ ↦ by rw [pairDep_update_right a b₁ (b₁ + b₂), tprod.map_update_add,
      ← pairDep_update_right, ← pairDep_update_right])
    (fun r a b ↦ by rw [pairDep_update_right a b (r • b), tprod.map_update_smul, RingHom.id_apply,
      ← pairDep_update_right])
  let ml : MultilinearMap (RingHom.id ℝ) M (M 0 ⊗[ℝ] M 1) :=
    { toFun := fun u ↦ u 0 ⊗ₜ[ℝ] u 1
      map_update_add' := fun _ i _ _ ↦ by
        fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
      map_update_smul' := fun _ i _ _ ↦ by
        fin_cases i <;> simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul] }
  { toFun := TensorProduct.lift bilin
    map_add' := map_add _, map_smul' := map_smul _, invFun := PiTensorProduct.lift ml
    left_inv := fun x ↦ x.inductionOn
      (fun a b ↦ (PiTensorProduct.lift.tprod (pairDep a b)).trans rfl)
      (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    right_inv := fun z ↦ z.induction_on
      (fun c u ↦ by
        rw [map_smul, map_smul, PiTensorProduct.lift.tprod]
        change c • TensorProduct.lift bilin (u 0 ⊗ₜ u 1) = _
        rw [TensorProduct.lift.tmul]; change c • tprod (pairDep (u 0) (u 1)) = _
        congr 2; funext i; fin_cases i <;> rfl)
      (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]) }

private lemma finTwoTensorEquiv_tmul (M : Fin 2 → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] (a : M 0) (b : M 1) :
    finTwoTensorEquiv M (a ⊗ₜ[ℝ] b) = (PiTensorProduct.tprod ℝ) (pairDep a b) := by
  change TensorProduct.lift _ (a ⊗ₜ[ℝ] b) = _; rw [TensorProduct.lift.tmul]; rfl

end BasisAndTwoTensorHelpers

section MultipartiteDeFinettiHelpers

section CylWeights
variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
  (K : ∀ i : Fin m, StateSpace (X i)) (d : Fin m → ℕ)
  (b : ∀ i : Fin m, Module.Basis (Fin (d i)) ℝ (AffineFun (K i)))

private noncomputable def multCylWeight
    (y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
    (n : ℕ) (α : Fin n → ∀ i : Fin m, Fin (d i)) : ℝ :=
  multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (α r i))

private lemma multCylWeight_nonneg (hb_pos : ∀ i j, b i j ∈ AffineFun.posEffectCone (K i))
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n)
    (n : ℕ) (α : Fin n → ∀ i : Fin m, Fin (d i)) : 0 ≤ multCylWeight K d b y n α :=
  (hy_mem n).2 (fun i r ↦ b i (α r i)) (fun i r ↦ hb_pos i (α r i))

private lemma multCylWeight_sum (hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i))
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n) (n : ℕ) :
    ∑ α : Fin n → ∀ i : Fin m, Fin (d i), multCylWeight K d b y n α = 1 := by
  have hsum_i : ∀ i : Fin m, ∑ β : Fin n → Fin (d i), (⨂ₜ[ℝ] r, b i (β r)) =
      ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (K i) := fun i ↦ by
    have hms := (PiTensorProduct.tprod ℝ : (Fin n → AffineFun (K i)) →ₘₗ[ℝ]
      ⨂[ℝ] (_ : Fin n), AffineFun (K i)).map_sum_finset (fun _ j ↦ b i j) (fun _ ↦ Finset.univ)
    simpa [hb_sum i, Fintype.piFinset_univ] using hms.symm
  have hsum_all : ∑ α : Fin n → ∀ i : Fin m, Fin (d i), (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (α r i)) =
      ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (K i) := by
    have hms := (PiTensorProduct.tprod ℝ :
      (∀ i : Fin m, ⨂[ℝ] (_ : Fin n), AffineFun (K i)) →ₘₗ[ℝ]
        ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), AffineFun (K i)).map_sum_finset
          (fun i (β : Fin n → Fin (d i)) ↦ ⨂ₜ[ℝ] r, b i (β r)) (fun _ ↦ Finset.univ)
    rw [show (fun i ↦ ∑ β : Fin n → Fin (d i), ⨂ₜ[ℝ] r, b i (β r)) =
      fun i ↦ ⨂ₜ[ℝ] (_ : Fin n), AffineFun.unitEffect (K i) from funext hsum_i,
      Fintype.piFinset_univ] at hms
    let e_comm : (Fin n → ∀ i : Fin m, Fin (d i)) ≃ (∀ i : Fin m, Fin n → Fin (d i)) :=
      Equiv.piComm fun _ : Fin n ↦ fun i : Fin m ↦ Fin (d i)
    exact (Equiv.sum_comp e_comm
      (fun β : (∀ i : Fin m, Fin n → Fin (d i)) ↦ ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (β i r))).trans hms.symm
  dsimp [multCylWeight]; rw [← map_sum, hsum_all, (hy_mem n).1]

private lemma multCylWeight_perm
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_perm : ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      multipartitePermAction K n σ (y n) = y n)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (α : Fin n → ∀ i : Fin m, Fin (d i)) :
    multCylWeight K d b y n (α ∘ σ) = multCylWeight K d b y n α := by
  have h := multipartiteCopyPairing_permAction K n (fun _ ↦ σ⁻¹) (y n)
    (fun i r ↦ b i (α (σ r) i))
  rw [hy_perm] at h
  simpa [multCylWeight] using h

private lemma multCylWeight_snoc
    (hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i))
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), multipartiteMarginal K hkn (y n) = y k)
    (n : ℕ) (α : Fin n → ∀ i : Fin m, Fin (d i)) :
    ∑ a : (∀ i : Fin m, Fin (d i)), multCylWeight K d b y (n + 1) (Fin.snoc α a) =
      multCylWeight K d b y n α := by
  dsimp [multCylWeight]; rw [← map_sum]
  let f_snoc : ∀ i : Fin m, Fin (n + 1) → AffineFun (K i) :=
    fun i ↦ Fin.snoc (fun r ↦ b i (α r i)) (AffineFun.unitEffect (K i))
  let g : ∀ i : Fin m, Fin (d i) → ⨂[ℝ] (_ : Fin (n + 1)), AffineFun (K i) :=
    fun i j ↦ ⨂ₜ[ℝ] r, Function.update (f_snoc i) (Fin.last n) (b i j) r
  have hg_sum : ∀ i : Fin m, ∑ j : Fin (d i), g i j = ⨂ₜ[ℝ] r, f_snoc i r := fun i ↦ by
    rw [← (PiTensorProduct.tprod ℝ).map_update_sum Finset.univ (Fin.last n) (b i) (f_snoc i),
      hb_sum i]
    congr 1; ext r
    exact Fin.lastCases (by simp [f_snoc])
      (fun k ↦ by rw [Function.update_of_ne (Fin.castSucc_ne_last k)]) r
  have hms := (PiTensorProduct.tprod ℝ :
    (∀ i : Fin m, ⨂[ℝ] (_ : Fin (n + 1)), AffineFun (K i)) →ₘₗ[ℝ]
      ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin (n + 1)), AffineFun (K i)).map_sum_finset g
        (fun _ ↦ Finset.univ)
  rw [show (fun i ↦ ∑ j, g i j) = fun i ↦ ⨂ₜ[ℝ] r, f_snoc i r from funext hg_sum,
    Fintype.piFinset_univ] at hms
  have hsnoc_sum : (∑ a : (∀ i : Fin m, Fin (d i)),
      ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (r : Fin (n + 1)), b i ((Fin.snoc α a : Fin (n + 1) → _) r i)) =
      ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f_snoc i r := by
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hms.symm
    congr 1; ext i; congr 1; ext r
    exact Fin.lastCases (by simp [f_snoc])
      (fun k ↦ by rw [Function.update_of_ne (Fin.castSucc_ne_last k)]; simp [f_snoc]) r
  rw [hsnoc_sum, ← hy_marg n.le_succ, multipartiteCopyPairing_marginalMap]
  congr 2

end CylWeights

section ProbMarg
variable {m : ℕ} {d : Fin m → ℕ} [MeasurableSpace (∀ i, Fin (d i))]

private noncomputable def probMarg
    (q : ProbabilityMeasure (∀ i, Fin (d i))) (i : Fin m) (j : Fin (d i)) : ℝ :=
  ((q : Measure (∀ i, Fin (d i))) {a | a i = j}).toReal

private lemma probMarg_nonneg
    (q : ProbabilityMeasure (∀ i, Fin (d i))) (i : Fin m) (j : Fin (d i)) :
    0 ≤ probMarg q i j := ENNReal.toReal_nonneg

variable [TopologicalSpace (∀ i, Fin (d i))] [DiscreteTopology (∀ i, Fin (d i))]
  [BorelSpace (∀ i, Fin (d i))]

private lemma probMarg_measurable (i : Fin m) (j : Fin (d i)) :
    Measurable fun q : ProbabilityMeasure (∀ i, Fin (d i)) ↦ probMarg q i j :=
  ((Measure.measurable_coe
    (MeasurableSet.of_discrete (s := ({a : ∀ k, Fin (d k) | a i = j} : Set _)))).comp
    measurable_subtype_coe).ennreal_toReal

private lemma probMarg_sum (q : ProbabilityMeasure (∀ i, Fin (d i))) (i : Fin m) :
    ∑ j : Fin (d i), probMarg q i j = 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d i)))
      (fun j ↦ {a : ∀ k, Fin (d k) | a i = j}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ ha1 ha2 ↦ hne (ha1.symm.trans ha2)
  have hmeas_sum := measure_biUnion_finset (μ := (q : Measure (∀ k, Fin (d k)))) hdisj
    fun j _ ↦ MeasurableSet.of_discrete (s := {a : ∀ k, Fin (d k) | a i = j})
  rw [show (⋃ j ∈ (Finset.univ : Finset (Fin (d i))),
    {a : ∀ k, Fin (d k) | a i = j}) = Set.univ by ext a; simp, measure_univ] at hmeas_sum
  have h1 := congrArg ENNReal.toReal hmeas_sum
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)] at h1
  exact h1.symm

private lemma probMarg_eq_sum_singleton
    (q : ProbabilityMeasure (∀ i, Fin (d i))) (i : Fin m) (j : Fin (d i)) :
    probMarg q i j = ∑ a ∈ Finset.univ.filter (fun a : ∀ k, Fin (d k) ↦ a i = j),
      ((q : Measure (∀ k, Fin (d k))) {a}).toReal := by
  have hset : ({a : ∀ k, Fin (d k) | a i = j} : Set _) =
      ⋃ a ∈ Finset.univ.filter (fun a : ∀ k, Fin (d k) ↦ a i = j), {a} := by ext a; simp
  change ((q : Measure (∀ k, Fin (d k))) {a | a i = j}).toReal = _
  rw [hset, measure_biUnion_finset (μ := (q : Measure (∀ k, Fin (d k))))
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ MeasurableSet.singleton _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]

private lemma integrable_probMarg_prod
    (π : ProbabilityMeasure (ProbabilityMeasure (∀ i, Fin (d i))))
    {ι : Type*} [Fintype ι] (idx : ι → Σ i : Fin m, Fin (d i)) :
    Integrable (fun q : ProbabilityMeasure (∀ i, Fin (d i)) ↦
      ∏ r : ι, probMarg q (idx r).1 (idx r).2)
      (π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))) := by
  refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦
    (probMarg_measurable (idx r).1 (idx r).2).aestronglyMeasurable) 1 (.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ probMarg_nonneg q _ _)]
  exact Finset.prod_le_one₀ (fun r _ ↦ probMarg_nonneg q _ _) fun r _ ↦
    probMarg_sum q (idx r).1 ▸
      Finset.single_le_sum (fun k _ ↦ probMarg_nonneg q (idx r).1 k) (Finset.mem_univ _)

end ProbMarg

section MargMom
variable {m : ℕ} {X : Fin m → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
  [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
  [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
  (K : ∀ i : Fin m, StateSpace (X i)) (d : Fin m → ℕ)
  (b : ∀ i : Fin m, Module.Basis (Fin (d i)) ℝ (AffineFun (K i)))

private noncomputable def margStateLin [MeasurableSpace (∀ i, Fin (d i))]
    (i : Fin m) (q : ProbabilityMeasure (∀ i, Fin (d i))) : StrongDual ℝ (AffineFun (K i)) :=
  let lin : AffineFun (K i) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ j : Fin (d i), (b i).repr f j * probMarg q i j
      map_add' := fun f g ↦ by simp_rw [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  ⟨lin, lin.continuous_of_finiteDimensional⟩

variable [TopologicalSpace (∀ i, Fin (d i))] [DiscreteTopology (∀ i, Fin (d i))]
  [MeasurableSpace (∀ i, Fin (d i))] [BorelSpace (∀ i, Fin (d i))]

private lemma margStateLin_measurable (i : Fin m) :
    @Measurable (ProbabilityMeasure (∀ i, Fin (d i))) (StrongDual ℝ (AffineFun (K i)))
      inferInstance (borel (StrongDual ℝ (AffineFun (K i)))) (margStateLin K d b i) := by
  let instMeasSD : MeasurableSpace (StrongDual ℝ (AffineFun (K i))) := borel _
  have : BorelSpace (StrongDual ℝ (AffineFun (K i))) := ⟨rfl⟩
  let toCLM : (Fin (d i) → ℝ) →ₗ[ℝ] StrongDual ℝ (AffineFun (K i)) :=
    { toFun := fun c ↦
        let lin : AffineFun (K i) →ₗ[ℝ] ℝ :=
          { toFun := fun f ↦ ∑ j : Fin (d i), c j * (b i).repr f j
            map_add' := fun _ _ ↦ by
              simp_rw [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring }
        ⟨lin, lin.continuous_of_finiteDimensional⟩
      map_add' := fun c₁ c₂ ↦ by
        ext f; change ∑ j : Fin (d i), (c₁ j + c₂ j) * _ =
          (∑ j : Fin (d i), c₁ j * _) + (∑ j : Fin (d i), c₂ j * _)
        simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext f; change ∑ j : Fin (d i), (r * c j) * _ = r * ∑ j : Fin (d i), c j * _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have heq : margStateLin K d b i = toCLM ∘ fun q j ↦ probMarg q i j := by
    ext q f; change (∑ j, (b i).repr f j * probMarg q i j) = ∑ j, probMarg q i j * (b i).repr f j
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [heq]
  exact toCLM.continuous_of_finiteDimensional.measurable.comp
    (measurable_pi_iff.mpr (probMarg_measurable i))

private lemma margStateLin_unit
    (hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i))
    (i : Fin m) (q : ProbabilityMeasure (∀ i, Fin (d i))) :
    margStateLin K d b i q (AffineFun.unitEffect (K i)) = 1 := by
  have hrepr : ∀ j : Fin (d i), (b i).repr (AffineFun.unitEffect (K i)) j = 1 := fun j ↦ by
    rw [← hb_sum i, map_sum, Finset.sum_apply', Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  simp [margStateLin, hrepr, probMarg_sum q i]

private lemma multipartite_basis_moment_eq_integral_probMarg
    (hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i))
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n)
    (hy_perm : ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      multipartitePermAction K n σ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), multipartiteMarginal K hkn (y n) = y k)
    (π : ProbabilityMeasure (ProbabilityMeasure (∀ i, Fin (d i))))
    (hπ : ∀ (n : ℕ) (α : Fin n → ∀ i, Fin (d i)),
      multCylWeight K d b y n α = ∫ q : ProbabilityMeasure (∀ i, Fin (d i)),
        (∏ r : Fin n, ((q : Measure (∀ i, Fin (d i))) {α r}).toReal)
          ∂(π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))))
    (n : ℕ) (j : ∀ i : Fin m, Fin n → Fin (d i)) :
    multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (j i r)) =
      ∫ q : ProbabilityMeasure (∀ i, Fin (d i)),
        (∏ i : Fin m, ∏ r : Fin n, probMarg q i (j i r))
          ∂(π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))) := by
  classical
  cases m with
  | zero =>
    have hnorm : multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (j i r)) = 1 := by
      convert (hy_mem n).1 using 3
    rw [hnorm]; simp
  | succ m' =>
    let D := ∀ i : Fin (m' + 1), Fin (d i)
    let m₁ := m' + 1
    let e_mn : Fin m₁ × Fin n ≃ Fin (m₁ * n) := finProdFinEquiv
    let τ : Fin m₁ → Equiv.Perm (Fin (m₁ * n)) := fun i ↦
      (e_mn.symm.trans ((Equiv.swap (0 : Fin m₁) i).prodCongr (Equiv.refl (Fin n)))).trans e_mn
    have h_pad : multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (j i r)) =
        multipartiteCopyPairing K (m₁ * n) (y (m₁ * n))
          (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (s : Fin (m₁ * n)),
            if hs : s.1 < n then b i (j i ⟨s.1, hs⟩) else AffineFun.unitEffect (K i)) := by
      rw [← hy_marg (Nat.le_mul_of_pos_left n (Nat.succ_pos m')),
        multipartiteCopyPairing_marginalMap]
    have h_perm_eq :
        multipartiteCopyPairing K (m₁ * n) (y (m₁ * n))
          (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (s : Fin (m₁ * n)),
            if hs : s.1 < n then b i (j i ⟨s.1, hs⟩) else AffineFun.unitEffect (K i)) =
          multipartiteCopyPairing K (m₁ * n) (y (m₁ * n))
            (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (s : Fin (m₁ * n)),
              if hs : (e_mn.symm s).1 = i then b i (j i (e_mn.symm s).2)
              else AffineFun.unitEffect (K i)) := by
      conv_lhs => rw [← hy_perm (m₁ * n) τ, multipartiteCopyPairing_permAction]
      apply congrArg (multipartiteCopyPairing K (m₁ * n) (y (m₁ * n)))
      apply congrArg (PiTensorProduct.tprod ℝ); ext i
      apply congrArg (PiTensorProduct.tprod ℝ); ext s
      rcases hpair : e_mn.symm s with ⟨i', r'⟩
      have hs_eq : s = e_mn (i', r') := e_mn.symm_apply_eq.mp hpair
      have hτs : τ i (e_mn (i', r')) = e_mn (Equiv.swap 0 i i', r') := by simp [τ]
      have hval : ∀ k : Fin m₁, (e_mn (k, r')).1 = r'.1 + n * k.1 := fun _ ↦ rfl
      have hs' : ((τ i s).1 < n) ↔ i' = i := by
        rw [hs_eq, hτs, hval]
        constructor
        · intro hlt
          have hdiv : (Equiv.swap 0 i i').1 = 0 := by
            by_contra hne
            have hge : 1 ≤ (Equiv.swap 0 i i').1 := Nat.pos_of_ne_zero hne
            have : n ≤ r'.1 + n * (Equiv.swap 0 i i').1 :=
              le_trans (by nlinarith) (Nat.le_add_left _ _)
            omega
          exact (Equiv.swap 0 i).injective ((Fin.ext hdiv).trans (Equiv.swap_apply_right 0 i).symm)
        · rintro rfl; simp [Equiv.swap_apply_right, r'.2]
      by_cases h1 : (τ i s).1 < n <;> by_cases h2 : i' = i
      · rw [dite_eq_left h1, dite_eq_left (by simpa [hpair] using h2)]
        have hr_eq : (⟨(τ i s).1, h1⟩ : Fin n) = (e_mn.symm s).2 := Fin.ext (by
          change (τ i s).1 = (e_mn.symm s).2.1
          rw [hs_eq, hτs, h2, Equiv.swap_apply_right, hval, e_mn.symm_apply_apply]; simp)
        rw [hr_eq, hpair, h2]
      · exact absurd (hs'.mp h1) h2
      · exact absurd (hs'.mpr h2) h1
      · rw [dite_eq_right h1, dite_eq_right (by simpa [hpair] using h2)]
    let S : Fin (m₁ * n) → Finset D := fun s ↦
      Finset.univ.filter fun a : D ↦ a (e_mn.symm s).1 = j (e_mn.symm s).1 (e_mn.symm s).2
    let F : ∀ i : Fin m₁, Finset (Fin (m₁ * n) → Fin (d i)) := fun i ↦ Fintype.piFinset fun s ↦
      if (e_mn.symm s).1 = i then ({j i (e_mn.symm s).2} : Finset (Fin (d i))) else Finset.univ
    have h_tprod_i : ∀ i : Fin m₁,
        (⨂ₜ[ℝ] (s : Fin (m₁ * n)),
          if hs : (e_mn.symm s).1 = i then b i (j i (e_mn.symm s).2)
          else AffineFun.unitEffect (K i)) = ∑ β ∈ F i, ⨂ₜ[ℝ] (s : Fin (m₁ * n)), b i (β s) :=
      fun i ↦ by
        let F_i : ∀ s : Fin (m₁ * n), Finset (Fin (d i)) := fun s ↦
          if (e_mn.symm s).1 = i then {j i (e_mn.symm s).2} else Finset.univ
        have h_eq : (fun s : Fin (m₁ * n) ↦
            if hs : (e_mn.symm s).1 = i then b i (j i (e_mn.symm s).2)
            else AffineFun.unitEffect (K i)) = fun s ↦ ∑ k ∈ F_i s, b i k := funext fun s ↦ by
          dsimp [F_i]; split_ifs <;> simp [hb_sum i]
        rw [h_eq, (PiTensorProduct.tprod ℝ).map_sum_finset (fun _ k ↦ b i k) F_i]
    have h_tprod_all :
        (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (s : Fin (m₁ * n)),
          if hs : (e_mn.symm s).1 = i then b i (j i (e_mn.symm s).2)
          else AffineFun.unitEffect (K i)) =
        ∑ α ∈ Fintype.piFinset S, ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] (s : Fin (m₁ * n)), b i (α s i) := by
      rw [show (fun i : Fin m₁ ↦ ⨂ₜ[ℝ] (s : Fin (m₁ * n)),
          if hs : (e_mn.symm s).1 = i then b i (j i (e_mn.symm s).2)
          else AffineFun.unitEffect (K i)) = fun i ↦ ∑ β ∈ F i, ⨂ₜ[ℝ] s, b i (β s) from
          funext h_tprod_i, (PiTensorProduct.tprod ℝ).map_sum_finset
            (fun i (β : Fin (m₁ * n) → Fin (d i)) ↦ ⨂ₜ[ℝ] s, b i (β s)) F]
      let e_comm : (Fin (m₁ * n) → D) ≃ (∀ i : Fin m₁, Fin (m₁ * n) → Fin (d i)) :=
        Equiv.piComm fun _ : Fin (m₁ * n) ↦ fun i : Fin m₁ ↦ Fin (d i)
      refine Finset.sum_nbij e_comm.symm ?_ (fun _ _ _ _ h ↦ e_comm.symm.injective h) ?_
        (fun _ _ ↦ rfl)
      · intro β hβ
        refine Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact by simpa [F, e_comm] using
          Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hβ (e_mn.symm s).1) s
      · intro α hα
        refine ⟨e_comm α, Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun s ↦ ?_,
          e_comm.symm_apply_apply α⟩
        have hαs : α s (e_mn.symm s).1 = j (e_mn.symm s).1 (e_mn.symm s).2 :=
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hα s)).2
        split_ifs with hs
        · rw [hs] at hαs; exact Finset.mem_singleton.mpr hαs
        · exact Finset.mem_univ _
    have h_lhs_sum :
        multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (j i r)) =
          ∑ α ∈ Fintype.piFinset S, multCylWeight K d b y (m₁ * n) α := by
      rw [h_pad, h_perm_eq, h_tprod_all, map_sum]; rfl
    have h_rhs_sum : ∀ q : ProbabilityMeasure D,
        (∏ i : Fin m₁, ∏ r : Fin n, probMarg q i (j i r)) =
          ∑ α ∈ Fintype.piFinset S, ∏ s : Fin (m₁ * n), ((q : Measure D) {α s}).toReal := fun q ↦ by
      rw [← Fintype.prod_prod_type (f := fun p : Fin m₁ × Fin n ↦ probMarg q p.1 (j p.1 p.2)),
        ← Equiv.prod_comp e_mn.symm (fun p : Fin m₁ × Fin n ↦ probMarg q p.1 (j p.1 p.2))]
      simp_rw [probMarg_eq_sum_singleton q]
      have hprod : (∏ s : Fin (m₁ * n), ∑ a ∈ S s, ((q : Measure D) {a}).toReal) =
          ∏ s : Fin (m₁ * n), ∑ a : S s, ((q : Measure D) {a.1}).toReal :=
        Finset.prod_congr rfl fun s _ ↦ (Finset.sum_coe_sort (S s) _).symm
      change (∏ s : Fin (m₁ * n), ∑ a ∈ S s, ((q : Measure D) {a}).toReal) = _
      rw [hprod, Fintype.prod_sum fun (s : Fin (m₁ * n)) (a : S s) ↦ ((q : Measure D) {a.1}).toReal]
      exact Finset.sum_bij (fun (g : ∀ s : Fin (m₁ * n), S s) _ s ↦ (g s).1)
        (fun g _ ↦ Fintype.mem_piFinset.mpr fun s ↦ (g s).2)
        (fun _ _ _ _ h ↦ funext fun s ↦ Subtype.ext (congrFun h s))
        (fun α hα ↦ ⟨fun s ↦ ⟨α s, Fintype.mem_piFinset.mp hα s⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hint_α : ∀ α : Fin (m₁ * n) → D, Integrable (fun q : ProbabilityMeasure D ↦
        ∏ s : Fin (m₁ * n), ((q : Measure D) {α s}).toReal) (π : Measure (ProbabilityMeasure D)) :=
      fun α ↦ Integrable.of_bound
        (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ ↦
          (((Measure.measurable_coe (MeasurableSet.singleton (α s))).comp
            measurable_subtype_coe).ennreal_toReal).aestronglyMeasurable) 1 (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun s _ ↦
          ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one))
    rw [show (fun q : ProbabilityMeasure D ↦ ∏ i : Fin m₁, ∏ r : Fin n, probMarg q i (j i r)) =
        fun q : ProbabilityMeasure D ↦ ∑ α ∈ Fintype.piFinset S,
          ∏ s : Fin (m₁ * n), ((q : Measure D) {α s}).toReal
      from funext h_rhs_sum, MeasureTheory.integral_finsetSum _ fun α _ ↦ hint_α α, h_lhs_sum]
    exact Finset.sum_congr rfl fun α _ ↦ hπ (m₁ * n) α

private lemma margStateLin_moment_eq
    (hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i))
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n)
    (hy_perm : ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      multipartitePermAction K n σ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), multipartiteMarginal K hkn (y n) = y k)
    (π : ProbabilityMeasure (ProbabilityMeasure (∀ i, Fin (d i))))
    (hπ : ∀ (n : ℕ) (α : Fin n → ∀ i, Fin (d i)),
      multCylWeight K d b y n α = ∫ q : ProbabilityMeasure (∀ i, Fin (d i)),
        (∏ r : Fin n, ((q : Measure (∀ i, Fin (d i))) {α r}).toReal)
          ∂(π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))))
    (i : Fin m) (q_r : Fin (d i) → ℚ) (n : ℕ) (γ : Fin n → Fin (d i)) :
    let f_r : AffineFun (K i) := ∑ j : Fin (d i), (q_r j : ℝ) • b i j
    let base_fn : ∀ i' : Fin m, Fin (n + 1) → AffineFun (K i') :=
      fun i' _ ↦ AffineFun.unitEffect (K i')
    let arg_fn : AffineFun (K i) → ∀ i' : Fin m, Fin (n + 1) → AffineFun (K i') :=
      fun g_i ↦ Function.update base_fn i (fun r ↦ if hr : r.1 < n then b i (γ ⟨r.1, hr⟩) else g_i)
    ∫ q : ProbabilityMeasure (∀ i, Fin (d i)),
        (∏ r : Fin n, probMarg q i (γ r)) * (∑ j : Fin (d i), (q_r j : ℝ) * probMarg q i j)
          ∂(π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))) =
      multipartiteCopyPairing K (n + 1) (y (n + 1)) (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn f_r i' r) := by
  classical
  intro f_r base_fn arg_fn
  let D := ∀ i, Fin (d i)
  have hint_j : ∀ j : Fin (d i), Integrable (fun q : ProbabilityMeasure D ↦
      (∏ r : Fin n, probMarg q i (γ r)) * probMarg q i j)
      (π : Measure (ProbabilityMeasure D)) := fun j ↦ by
    refine (integrable_probMarg_prod π fun r : Fin (n + 1) ↦
      if hr : r.1 < n then (⟨i, γ ⟨r.1, hr⟩⟩ : Σ i' : Fin m, Fin (d i')) else ⟨i, j⟩).congr
      (.of_forall fun q ↦ ?_)
    dsimp only; rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [dite_eq_left (by simp)]; rfl
    · rw [dite_eq_right (by simp)]
  have hsum_int : (fun q : ProbabilityMeasure D ↦
      (∏ r : Fin n, probMarg q i (γ r)) * (∑ j : Fin (d i), (q_r j : ℝ) * probMarg q i j)) =
      fun q ↦ ∑ j : Fin (d i), (q_r j : ℝ) *
        ((∏ r : Fin n, probMarg q i (γ r)) * probMarg q i j) := by
    ext q; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_int, MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul _]
  simp_rw [integral_const_mul]
  have h_each : ∀ j : Fin (d i),
      ∫ q : ProbabilityMeasure D, (∏ r : Fin n, probMarg q i (γ r)) * probMarg q i j
        ∂(π : Measure (ProbabilityMeasure D)) =
        multipartiteCopyPairing K (n + 1) (y (n + 1))
          (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn (b i j) i' r) := fun j ↦ by
    have h_exp_i' : ∀ i' : Fin m, i' ≠ i →
        (⨂ₜ[ℝ] (_ : Fin (n + 1)), AffineFun.unitEffect (K i')) =
          ∑ β : Fin (n + 1) → Fin (d i'), ⨂ₜ[ℝ] (r : Fin (n + 1)), b i' (β r) := fun i' _ ↦ by
      have hms := (PiTensorProduct.tprod ℝ : (Fin (n + 1) → AffineFun (K i')) →ₘₗ[ℝ]
        ⨂[ℝ] (_ : Fin (n + 1)), AffineFun (K i')).map_sum_finset (fun _ k ↦ b i' k)
          (fun _ ↦ Finset.univ)
      simpa [hb_sum i', Fintype.piFinset_univ] using hms
    let F_i : ∀ i' : Fin m, Finset (Fin (n + 1) → Fin (d i')) := Function.update
      (fun _ ↦ Finset.univ) i {fun r : Fin (n + 1) ↦ if hr : r.1 < n then γ ⟨r.1, hr⟩ else j}
    have h_tprod_sum : (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn (b i j) i' r) =
        ∑ idx ∈ Fintype.piFinset F_i, ⨂ₜ[ℝ] i', ⨂ₜ[ℝ] (r : Fin (n + 1)), b i' (idx i' r) := by
      rw [← (PiTensorProduct.tprod ℝ).map_sum_finset
        (fun i' (β : Fin (n + 1) → Fin (d i')) ↦ ⨂ₜ[ℝ] r, b i' (β r)) F_i]
      congr 1; ext i'
      by_cases hi' : i' = i
      · subst i'; simp only [F_i, arg_fn, Function.update_self, Finset.sum_singleton]
        congr 1; ext r; split_ifs <;> rfl
      · simp only [F_i, arg_fn, base_fn, Function.update_of_ne hi']; exact h_exp_i' i' hi'
    rw [h_tprod_sum, map_sum]
    simp_rw [multipartite_basis_moment_eq_integral_probMarg K d b hb_sum hy_mem hy_perm hy_marg π
      hπ (n + 1)]
    rw [← MeasureTheory.integral_finsetSum _ fun idx _ ↦ by
      simpa [Fintype.prod_prod_type] using integrable_probMarg_prod π
        (fun p : Fin m × Fin (n + 1) ↦ (⟨p.1, idx p.1 p.2⟩ : Σ i' : Fin m, Fin (d i')))]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hps' : ∑ idx ∈ Fintype.piFinset F_i,
        (∏ i' : Fin m, ∏ r : Fin (n + 1), probMarg q i' (idx i' r)) =
        ∏ i' : Fin m, ∑ β ∈ F_i i', ∏ r : Fin (n + 1), probMarg q i' (β r) := by
      have h_ft : (∏ i' : Fin m, ∑ β ∈ F_i i', ∏ r : Fin (n + 1), probMarg q i' (β r)) =
          ∏ i' : Fin m, ∑ β : F_i i', ∏ r : Fin (n + 1), probMarg q i' (β.1 r) :=
        Finset.prod_congr rfl fun i' _ ↦ (Finset.sum_coe_sort (F_i i') _).symm
      rw [h_ft, Fintype.prod_sum fun (i' : Fin m) (β : F_i i') ↦
        ∏ r : Fin (n + 1), probMarg q i' (β.1 r)]
      exact (Finset.sum_bij (fun (g : ∀ i' : Fin m, F_i i') _ i' ↦ (g i').1)
        (fun g _ ↦ Fintype.mem_piFinset.mpr fun i' ↦ (g i').2)
        (fun _ _ _ _ h ↦ funext fun i' ↦ Subtype.ext (congrFun h i'))
        (fun idx hidx ↦
          ⟨fun i' ↦ ⟨idx i', Fintype.mem_piFinset.mp hidx i'⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    dsimp only; rw [hps', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h_er : (∏ i' ∈ Finset.univ.erase i, ∑ β ∈ F_i i',
        ∏ r : Fin (n + 1), probMarg q i' (β r)) = 1 :=
      Finset.prod_eq_one fun i' hi' ↦ by
        dsimp [F_i]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
        exact multinomial_prob_sum (probMarg q i') (probMarg_sum q i') (n + 1)
    have hFi : F_i i = {fun r : Fin (n + 1) ↦ if hr : r.1 < n then γ ⟨r.1, hr⟩ else j} := by
      dsimp [F_i]; exact Function.update_self _ _ _
    rw [h_er, mul_one, hFi, Finset.sum_singleton, Fin.prod_univ_castSucc]; simp
  simp_rw [h_each]
  have h_lin_j : ∑ j : Fin (d i), (q_r j : ℝ) • (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn (b i j) i' r) =
      ⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn f_r i' r := by
    let u_outer : ∀ i' : Fin m, ⨂[ℝ] (_ : Fin (n + 1)), AffineFun (K i') := fun i' ↦
      ⨂ₜ[ℝ] r, arg_fn f_r i' r
    have h_arg : ∀ j : Fin (d i), (q_r j : ℝ) • (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn (b i j) i' r) =
        (PiTensorProduct.tprod ℝ)
          (Function.update u_outer i ((q_r j : ℝ) • ⨂ₜ[ℝ] r, arg_fn (b i j) i r)) := fun j ↦ by
      rw [(PiTensorProduct.tprod ℝ).map_update_smul]; congr 2; ext i'
      by_cases hi' : i' = i
      · subst i'; simp [Function.update_self]
      · simp [u_outer, arg_fn, base_fn, Function.update_of_ne hi']
    simp_rw [h_arg]
    rw [← (PiTensorProduct.tprod ℝ).map_update_sum Finset.univ i _ u_outer]
    congr 1; ext i'; by_cases hi' : i' = i
    · subst i'; rw [Function.update_self]
      let u_in : Fin (n + 1) → AffineFun (K i) := arg_fn f_r i
      have h_in : ∀ j : Fin (d i), (q_r j : ℝ) • (⨂ₜ[ℝ] r, arg_fn (b i j) i r) =
          (PiTensorProduct.tprod ℝ) (Function.update u_in (Fin.last n) ((q_r j : ℝ) • b i j)) :=
        fun j ↦ by
          rw [(PiTensorProduct.tprod ℝ).map_update_smul]; congr 2; ext r
          refine Fin.lastCases (by simp [arg_fn]) (fun k ↦ by simp [u_in, arg_fn]) r
      simp_rw [h_in]
      rw [← (PiTensorProduct.tprod ℝ).map_update_sum Finset.univ (Fin.last n) _ u_in]
      congr 1; ext r; refine Fin.lastCases (by simp [u_in, arg_fn, f_r]) (fun k ↦ by simp [u_in]) r
    · rw [Function.update_of_ne hi']
  have h_sum_coe : ∑ j : Fin (d i), (q_r j : ℝ) *
      multipartiteCopyPairing K (n + 1) (y (n + 1)) (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn (b i j) i' r) =
      multipartiteCopyPairing K (n + 1) (y (n + 1))
        (∑ j : Fin (d i), (q_r j : ℝ) • (⨂ₜ[ℝ] i', ⨂ₜ[ℝ] r, arg_fn (b i j) i' r)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [h_sum_coe, h_lin_j]

private lemma margStateLin_ae_pos [∀ i, NeZero (d i)]
    (hb_pos : ∀ i j, b i j ∈ AffineFun.posEffectCone (K i))
    (hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i))
    {y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))}
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n)
    (hy_perm : ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      multipartitePermAction K n σ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), multipartiteMarginal K hkn (y n) = y k)
    (π : ProbabilityMeasure (ProbabilityMeasure (∀ i, Fin (d i))))
    (hπ : ∀ (n : ℕ) (α : Fin n → ∀ i, Fin (d i)),
      multCylWeight K d b y n α = ∫ q : ProbabilityMeasure (∀ i, Fin (d i)),
        (∏ r : Fin n, ((q : Measure (∀ i, Fin (d i))) {α r}).toReal)
          ∂(π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))))
    (i : Fin m) :
    ∀ᵐ q ∂(π : Measure (ProbabilityMeasure (∀ i, Fin (d i)))),
      ∀ f ∈ AffineFun.posEffectCone (K i), 0 ≤ margStateLin K d b i q f := by
  classical
  have hd_pos : 0 < d i := Nat.pos_of_ne_zero (NeZero.ne (d i))
  let Q_rat := {q : Fin (d i) → ℚ |
    ∑ j : Fin (d i), (q j : ℝ) • b i j ∈ AffineFun.posEffectCone (K i)}
  have hae_rat : ∀ q_r : Q_rat, ∀ᵐ q ∂(π : Measure (ProbabilityMeasure (∀ k, Fin (d k)))),
      0 ≤ ∑ j : Fin (d i), (q_r.1 j : ℝ) * probMarg q i j := fun q_r ↦ by
    refine ae_nonneg_linear_of_moment_nonneg (fun q j ↦ probMarg q i j) (probMarg_measurable i)
      (fun q j ↦ probMarg_nonneg q i j) (fun q ↦ probMarg_sum q i) (fun j ↦ (q_r.1 j : ℝ))
      fun n γ ↦ ?_
    rw [margStateLin_moment_eq K d b hb_sum hy_mem hy_perm hy_marg π hπ i q_r.1 n γ]
    refine (hy_mem (n + 1)).2 _ fun i' r ↦ ?_
    dsimp only; by_cases hi' : i' = i
    · subst i'; rw [Function.update_self]; split_ifs
      · exact hb_pos i _
      · exact q_r.2
    · rw [Function.update_of_ne hi']; exact AffineFun.unitEffect_mem_posEffectCone (K i')
  filter_upwards [ae_all_iff.mpr hae_rat] with q hq f hf
  by_contra hlt; push Not at hlt
  set δ : ℝ := -(margStateLin K d b i q f)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  have hrat_ex : ∀ j : Fin (d i), ∃ r : ℚ,
      (b i).repr f j ≤ (r : ℝ) ∧ (r : ℝ) < (b i).repr f j + ε / (d i : ℝ) := fun j ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (b i).repr f j < (b i).repr f j + ε / (d i : ℝ) by
      linarith [div_pos hε (Nat.cast_pos.mpr hd_pos)])
    exact ⟨r, hr1.le, hr2⟩
  choose r_rat hr_ge hr_lt using hrat_ex
  have hr_mem : r_rat ∈ Q_rat := fun x ↦ by
    rw [AffineFun.sum_apply]
    have h1 := congrArg (fun g : AffineFun (K i) ↦ g x) ((b i).sum_repr f)
    rw [AffineFun.sum_apply] at h1
    have hf_repr : ∑ j : Fin (d i), (b i).repr f j * b i j x = f x := by
      simpa only [AffineFun.smul_apply, smul_eq_mul] using h1
    have hdiff : ∑ j : Fin (d i), ((r_rat j : ℝ) • b i j) x =
        f x + ∑ j : Fin (d i), ((r_rat j : ℝ) - (b i).repr f j) * b i j x := by
      rw [← hf_repr]; simp only [AffineFun.smul_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]
    exact add_nonneg (hf x) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hr_ge j)) (hb_pos i j x))
  have hq_val : 0 ≤ ∑ j : Fin (d i), (r_rat j : ℝ) * probMarg q i j := hq ⟨r_rat, hr_mem⟩
  have hclose : ∑ j : Fin (d i), (r_rat j : ℝ) * probMarg q i j ≤
      margStateLin K d b i q f + δ / 2 := by
    have hdiff : ∑ j : Fin (d i), (r_rat j : ℝ) * probMarg q i j - margStateLin K d b i q f =
        ∑ j : Fin (d i), ((r_rat j : ℝ) - (b i).repr f j) * probMarg q i j := by
      dsimp [margStateLin]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbound_sum : ∑ j : Fin (d i), ((r_rat j : ℝ) - (b i).repr f j) * probMarg q i j ≤
        ∑ _ : Fin (d i), (ε / (d i : ℝ)) * 1 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul (by linarith [hr_lt j])
        (probMarg_sum q i ▸
          Finset.single_le_sum (fun k _ ↦ probMarg_nonneg q i k) (Finset.mem_univ j))
        (probMarg_nonneg q i j) (by positivity)
    have hsum_eps : ∑ _ : Fin (d i), (ε / (d i : ℝ)) * 1 = ε := by
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd_pos.ne')
    rw [hsum_eps] at hbound_sum; dsimp [ε] at hbound_sum; linarith
  linarith

end MargMom

end MultipartiteDeFinettiHelpers

section MultipartiteAndBipartiteDeFinetti

/-- **Multipartite GPT de Finetti representation theorem**: every normalized, positive,
permutation-invariant, marginal-compatible sequence `y n ∈ multipartiteCopySet K n` admits a
Borel probability measure `μ` on `∀ i : Fin m, K i` representing every moment
`multipartiteCopyPairing K n (y n) (⨂ₜ i, ⨂ₜ r, f i r)` as an integral over independent product
states. -/
theorem exists_representingMeasure_multipartite {m : ℕ} {X : Fin m → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i)) [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n)
    (hy_perm : ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      multipartitePermAction K n σ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), multipartiteMarginal K hkn (y n) = y k) :
    ∃ μ : ProbabilityMeasure (∀ i : Fin m, K i),
      ∀ (n : ℕ) (f : ∀ i : Fin m, Fin n → AffineFun (K i)),
        multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
          ∫ x : (∀ i : Fin m, K i),
            (∏ i : Fin m, ∏ r : Fin n, f i r (x i)) ∂(μ : Measure (∀ i : Fin m, K i)) := by
  classical
  have hpos := fun i : Fin m ↦ exists_posEffect_basis_sum_eq_unitEffect (K i)
  let d : Fin m → ℕ := fun i ↦ Module.finrank ℝ (AffineFun (K i))
  have : ∀ i : Fin m, NeZero (d i) := fun i ↦ ⟨(hpos i).1.ne'⟩
  let b : ∀ i : Fin m, Module.Basis (Fin (d i)) ℝ (AffineFun (K i)) := fun i ↦ (hpos i).2.choose
  have hb_pos : ∀ i j, b i j ∈ AffineFun.posEffectCone (K i) := fun i ↦ (hpos i).2.choose_spec.2.1
  have hb_sum : ∀ i, ∑ j : Fin (d i), b i j = AffineFun.unitEffect (K i) :=
    fun i ↦ (hpos i).2.choose_spec.2.2
  let D := ∀ i : Fin m, Fin (d i)
  let instTopD : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  let instMeasD : MeasurableSpace D := borel D
  have : BorelSpace D := ⟨rfl⟩
  obtain ⟨π, hπ⟩ := exists_mixingMeasure_of_exchangeableWeights (multCylWeight K d b y)
    (multCylWeight_nonneg K d b hb_pos hy_mem) (multCylWeight_sum K d b hb_sum hy_mem)
    (multCylWeight_perm K d b hy_perm) (multCylWeight_snoc K d b hb_sum hy_marg)
  let E_good : Set (ProbabilityMeasure D) :=
    {q | ∀ i : Fin m, margStateLin K d b i q ∈ Set.range (evalState (K i))}
  have hae_good : ∀ᵐ q ∂(π : Measure (ProbabilityMeasure D)), q ∈ E_good := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      margStateLin_ae_pos K d b hb_pos hb_sum hy_mem hy_perm hy_marg π hπ i] with q hq i
    rw [range_evalState_eq_stateDualSlice]
    exact ⟨fun f hf ↦ hq i f hf, margStateLin_unit K d b hb_sum i q⟩
  have hE_meas : MeasurableSet E_good := by
    rw [show E_good = ⋂ i : Fin m, (margStateLin K d b i) ⁻¹' Set.range (evalState (K i)) by
      ext; simp [E_good]]
    refine MeasurableSet.iInter fun i ↦ ?_
    let instMeasSD : MeasurableSpace (StrongDual ℝ (AffineFun (K i))) := borel _
    have : BorelSpace (StrongDual ℝ (AffineFun (K i))) := ⟨rfl⟩
    have : CompactSpace (K i) := compactSpace_stateSpace (K i)
    exact (isCompact_range (continuous_evalState (K i))).isClosed.measurableSet.preimage
      (margStateLin_measurable K d b i)
  have hx₀ : ∀ i : Fin m, K i := fun i ↦ ⟨(K i).nonempty.choose, (K i).nonempty.choose_spec⟩
  let g : ProbabilityMeasure D → ∀ i : Fin m, K i := fun q ↦
    if hq : q ∈ E_good then fun i ↦ (hq i).choose else hx₀
  have hg_spec : ∀ q ∈ E_good, ∀ i, evalState (K i) (g q i) = margStateLin K d b i q :=
    fun q hq i ↦ by dsimp [g]; rw [dite_eq_left hq]; exact (hq i).choose_spec
  have hg_aemeas : AEMeasurable g (π : Measure (ProbabilityMeasure D)) := by
    have h_res_meas : Measurable (Set.domRestrict E_good g) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      let instMeasSD : MeasurableSpace (StrongDual ℝ (AffineFun (K i))) := borel _
      have : BorelSpace (StrongDual ℝ (AffineFun (K i))) := ⟨rfl⟩
      have : CompactSpace (K i) := compactSpace_stateSpace (K i)
      have hemb : Topology.IsClosedEmbedding (evalState (K i)) :=
        (continuous_evalState (K i)).isClosedEmbedding (evalState_injective_of_finiteDimensional _)
      refine hemb.measurableEmbedding.measurable_comp_iff.mp ?_
      have hcomp_eq : (evalState (K i) ∘ fun q : E_good ↦ Set.domRestrict E_good g q i) =
          Set.domRestrict E_good (margStateLin K d b i) := funext fun ⟨q, hq⟩ ↦ hg_spec q hq i
      rw [hcomp_eq]; exact (margStateLin_measurable K d b i).comp measurable_subtype_coe
    refine ⟨fun q ↦ if hq : q ∈ E_good then Set.domRestrict E_good g ⟨q, hq⟩ else hx₀,
      Measurable.dite h_res_meas measurable_const hE_meas, ?_⟩
    filter_upwards [hae_good] with q hq; simp [Set.domRestrict, hq]
  have : ∀ i : Fin m, SecondCountableTopology (K i) := fun i ↦ secondCountable_stateSpace (K i)
  let μ : ProbabilityMeasure (∀ i : Fin m, K i) :=
    ⟨(π : Measure (ProbabilityMeasure D)).map g,
      (Measure.isProbabilityMeasure_map_iff hg_aemeas).mpr inferInstance⟩
  refine ⟨μ, fun n f ↦ ?_⟩
  have : ∀ i : Fin m, CompactSpace (K i) := fun i ↦ compactSpace_stateSpace (K i)
  have hf_exp : ∀ i r, f i r = ∑ j : Fin (d i), ((b i).repr (f i r) j) • b i j :=
    fun i r ↦ ((b i).sum_repr (f i r)).symm
  have h_lhs : multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
      ∑ j : ∀ i : Fin m, Fin n → Fin (d i),
        (∏ i : Fin m, ∏ r : Fin n, (b i).repr (f i r) (j i r)) *
          multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (j i r)) := by
    have h_in : ∀ i : Fin m, (⨂ₜ[ℝ] r, f i r) = ∑ β : Fin n → Fin (d i),
        (∏ r : Fin n, (b i).repr (f i r) (β r)) • (⨂ₜ[ℝ] r, b i (β r)) := fun i ↦ by
      conv_lhs => rw [show (fun r ↦ f i r) =
        fun r ↦ ∑ k, ((b i).repr (f i r) k) • b i k from funext (hf_exp i)]
      rw [(PiTensorProduct.tprod ℝ).map_sum_finset _ (fun _ ↦ Finset.univ), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun β _ ↦ (PiTensorProduct.tprod ℝ).map_smul_univ _ _
    have h_out : (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) = ∑ j : ∀ i : Fin m, Fin n → Fin (d i),
        (∏ i : Fin m, ∏ r : Fin n, (b i).repr (f i r) (j i r)) •
          (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (j i r)) := by
      conv_lhs => rw [show (fun i ↦ ⨂ₜ[ℝ] r, f i r) = fun i ↦ ∑ β : Fin n → Fin (d i),
        (∏ r : Fin n, (b i).repr (f i r) (β r)) • (⨂ₜ[ℝ] r, b i (β r)) from funext h_in]
      rw [(PiTensorProduct.tprod ℝ).map_sum_finset _ (fun _ ↦ Finset.univ), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun j _ ↦ (PiTensorProduct.tprod ℝ).map_smul_univ _ _
    rw [h_out, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  have h_rhs : ∫ x : (∀ i : Fin m, K i),
      (∏ i : Fin m, ∏ r : Fin n, f i r (x i)) ∂(μ : Measure (∀ i : Fin m, K i)) =
      ∑ j : ∀ i : Fin m, Fin n → Fin (d i),
        (∏ i : Fin m, ∏ r : Fin n, (b i).repr (f i r) (j i r)) *
          ∫ q : ProbabilityMeasure D, (∏ i : Fin m, ∏ r : Fin n, probMarg q i (j i r))
            ∂(π : Measure (ProbabilityMeasure D)) := by
    have hcont_f : Continuous fun x : (∀ i : Fin m, K i) ↦
        ∏ i : Fin m, ∏ r : Fin n, f i r (x i) :=
      continuous_finsetProd Finset.univ fun i _ ↦
        continuous_finsetProd Finset.univ fun r _ ↦ (f i r).continuous.comp (continuous_apply i)
    change ∫ x : (∀ i : Fin m, K i), (∏ i : Fin m, ∏ r : Fin n, f i r (x i))
        ∂((π : Measure (ProbabilityMeasure D)).map g) = _
    rw [integral_map hg_aemeas hcont_f.aestronglyMeasurable]
    have hae_eval : ∀ᵐ q ∂(π : Measure (ProbabilityMeasure D)),
        (∏ i : Fin m, ∏ r : Fin n, f i r (g q i)) =
          ∑ j : ∀ i : Fin m, Fin n → Fin (d i),
            (∏ i : Fin m, ∏ r : Fin n, (b i).repr (f i r) (j i r)) *
              (∏ i : Fin m, ∏ r : Fin n, probMarg q i (j i r)) := by
      filter_upwards [hae_good] with q hq
      have hcoord : ∀ i j₀, b i j₀ (g q i) = probMarg q i j₀ := fun i j₀ ↦ by
        simpa [evalState_apply, margStateLin, Finsupp.single_apply] using
          DFunLike.congr_fun (hg_spec q hq i) (b i j₀)
      have h_in : ∀ i : Fin m, (∏ r : Fin n, f i r (g q i)) = ∑ β : Fin n → Fin (d i),
          (∏ r : Fin n, (b i).repr (f i r) (β r)) * (∏ r : Fin n, probMarg q i (β r)) := fun i ↦ by
        have h_term : ∀ r : Fin n,
            f i r (g q i) = ∑ k : Fin (d i), ((b i).repr (f i r) k) * probMarg q i k := fun r ↦ by
          have h1 := congrArg (fun a : AffineFun (K i) ↦ a (g q i)) (hf_exp i r)
          rw [AffineFun.sum_apply] at h1
          simpa only [AffineFun.smul_apply, smul_eq_mul, hcoord] using h1
        simp_rw [h_term, Fintype.prod_sum]
        exact Finset.sum_congr rfl fun β _ ↦ Finset.prod_mul_distrib
      simp_rw [h_in, Fintype.prod_sum]; exact Finset.sum_congr rfl fun j _ ↦ Finset.prod_mul_distrib
    rw [integral_congr_ae hae_eval, MeasureTheory.integral_finsetSum _ fun j _ ↦ by
      simpa [Fintype.prod_prod_type] using (integrable_probMarg_prod π
        (fun p : Fin m × Fin n ↦ (⟨p.1, j p.1 p.2⟩ : Σ i, Fin (d i)))).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [h_lhs, h_rhs]
  exact Finset.sum_congr rfl fun j _ ↦
    by rw [multipartite_basis_moment_eq_integral_probMarg K d b hb_sum hy_mem hy_perm hy_marg π hπ]

/-- Bochner integral corollary of `exists_representingMeasure_multipartite` expressing any linear
image `L (y n)` into a real Banach space `F` as the Bochner integral of
`L (⨂ₜ i, tprodEvalState (fun _ ↦ K i) (fun _ ↦ x i))`. -/
theorem eq_integral_tprodEvalState_multipartite {m : ℕ} {X : Fin m → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, FiniteDimensional ℝ (X i)] [∀ i, T2Space (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, ContinuousSMul ℝ (X i)]
    (K : ∀ i : Fin m, StateSpace (X i)) [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (y : ∀ n : ℕ, ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
    (hy_mem : ∀ n : ℕ, y n ∈ multipartiteCopySet K n)
    (hy_perm : ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      multipartitePermAction K n σ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), multipartiteMarginal K hkn (y n) = y k) :
    ∃ μ : ProbabilityMeasure (∀ i : Fin m, K i),
      ∀ (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (L : (⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i))) →ₗ[ℝ] F),
        L (y n) = ∫ x : (∀ i : Fin m, K i),
          L (⨂ₜ[ℝ] i, tprodEvalState (fun _ : Fin n ↦ K i) (fun _ ↦ x i))
            ∂(μ : Measure (∀ i : Fin m, K i)) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_representingMeasure_multipartite K y hy_mem hy_perm hy_marg
  refine ⟨μ, fun n {F} _ _ _ L ↦ ?_⟩
  have : ∀ i : Fin m, CompactSpace (K i) := fun i ↦ compactSpace_stateSpace (K i)
  have : ∀ i : Fin m, SecondCountableTopology (K i) := fun i ↦ secondCountable_stateSpace (K i)
  let b := fun i ↦ Module.finBasis ℝ (AffineFun (K i))
  let B := Basis.piTensorProduct fun i : Fin m ↦
    Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual (b i)
  have hrepr : ∀ (z : ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)))
      (p : ∀ i : Fin m, Fin n → Fin (Module.finrank ℝ (AffineFun (K i)))),
      B.repr z p = multipartiteCopyPairing K n z (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (p i r)) := fun z p ↦ by
    refine z.induction_on (fun c u ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by simp [hx₁, hx₂])
    simp only [B, map_smul, Finsupp.smul_apply, smul_eq_mul, LinearMap.smul_apply,
      Basis.piTensorProduct_repr_tprod_apply, multipartiteCopyPairing_tprod]
    exact congrArg (c * ·) (Finset.prod_congr rfl fun i _ ↦
      repr_piTensor_dualBasisStrongDual (K i) (b i) (u i) (p i))
  let φ : (∀ i : Fin m, K i) →
      ⨂[ℝ] (i : Fin m), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K i)) := fun x ↦
    ⨂ₜ[ℝ] i, tprodEvalState (fun _ : Fin n ↦ K i) (fun _ ↦ x i)
  have hφ_eq : ∀ x, L (φ x) = ∑ p : ∀ i : Fin m, Fin n → Fin (Module.finrank ℝ (AffineFun (K i))),
      (∏ i : Fin m, ∏ r : Fin n, b i (p i r) (x i)) • L (B p) := fun x ↦ by
    have hdecomp : φ x = ∑ p, (∏ i : Fin m, ∏ r : Fin n, b i (p i r) (x i)) • B p := by
      conv_lhs => rw [← B.sum_repr (φ x)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hrepr (φ x) p]; simp [φ, tprodEvalState_def]
    rw [hdecomp, map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul L _ (B p)
  have hy_eq : L (y n) = ∑ p,
      (multipartiteCopyPairing K n (y n) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, b i (p i r))) • L (B p) := by
    conv_lhs => rw [← B.sum_repr (y n), map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hrepr, map_smul]
  have hint_p : ∀ p : ∀ i : Fin m, Fin n → Fin (Module.finrank ℝ (AffineFun (K i))),
      Integrable (fun x : ∀ i : Fin m, K i ↦
        (∏ i : Fin m, ∏ r : Fin n, b i (p i r) (x i)) • L (B p))
        (μ : Measure (∀ i : Fin m, K i)) := fun p ↦
    ((continuous_finsetProd Finset.univ fun i _ ↦ continuous_finsetProd Finset.univ fun r _ ↦
      (b i (p i r)).continuous.comp (continuous_apply i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_const (L (B p))
  change L (y n) = ∫ x, L (φ x) ∂(μ : Measure (∀ i : Fin m, K i))
  simp_rw [hφ_eq]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_p p, hy_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [integral_smul_const, hμ n (fun i r ↦ b i (p i r))]

private abbrev twoFam.{w} (A B : Type w) : Fin 2 → Type w
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

private lemma bipartite_eq_of_tprod {M₁ M₂ F : Type*}
    [AddCommMonoid M₁] [Module ℝ M₁] [AddCommMonoid M₂] [Module ℝ M₂]
    [AddCommMonoid F] [Module ℝ F]
    {n : ℕ} (L₁ L₂ : ((⨂[ℝ] (_ : Fin n), M₁) ⊗[ℝ] (⨂[ℝ] (_ : Fin n), M₂)) →ₗ[ℝ] F)
    (h : ∀ (u₁ : Fin n → M₁) (u₂ : Fin n → M₂),
      L₁ ((⨂ₜ[ℝ] r, u₁ r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, u₂ r)) = L₂ ((⨂ₜ[ℝ] r, u₁ r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, u₂ r)))
    (w : (⨂[ℝ] (_ : Fin n), M₁) ⊗[ℝ] (⨂[ℝ] (_ : Fin n), M₂)) : L₁ w = L₂ w := by
  refine TensorProduct.inductionOn w (fun z₁ z₂ ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
  refine z₁.induction_on (fun _ u₁ ↦ ?_) (fun _ _ hx hy ↦ by simp [TensorProduct.add_tmul, hx, hy])
  refine z₂.induction_on (fun _ u₂ ↦ ?_) (fun _ _ hx hy ↦ by simp [TensorProduct.tmul_add, hx, hy])
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, h]

private noncomputable def uliftCLE.{u, v} (X : Type u)
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] : X ≃L[ℝ] ULift.{v, u} X :=
  { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_uliftUp, continuous_invFun := continuous_uliftDown }

private lemma isTopologicalAddGroup_ulift.{u, v} {X : Type u}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] :
    IsTopologicalAddGroup (ULift.{v, u} X) where
  continuous_add := continuous_uliftUp.comp
    ((continuous_uliftDown.comp continuous_fst).add (continuous_uliftDown.comp continuous_snd))
  continuous_neg := continuous_uliftUp.comp continuous_uliftDown.neg

private lemma continuousSMul_ulift.{u, v} {X : Type u}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X] :
    ContinuousSMul ℝ (ULift.{v, u} X) :=
  ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩

private def transportStateHomeo {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : X ≃L[ℝ] Y) (K : StateSpace X) (K' : StateSpace Y)
    (hK : (K' : Set Y) = e '' (K : Set X)) : K' ≃ₜ K where
  toFun x := ⟨e.symm x.1, by
    rcases (hK ▸ x.2 : x.1 ∈ e '' (K : Set X)) with ⟨y, hy, hyx⟩; simpa [← hyx] using hy⟩
  invFun x := ⟨e x.1, by rw [← SetLike.mem_coe, hK]; exact Set.mem_image_of_mem e x.2⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x.1)
  right_inv x := Subtype.ext (e.symm_apply_apply x.1)
  continuous_toFun := continuous_induced_rng.mpr (e.symm.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (e.continuous.comp continuous_subtype_val)

private noncomputable def affinePrecomp {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : X →L[ℝ] Y) {K : StateSpace X} {K' : StateSpace Y} (h : C(K, K'))
    (hc : ∀ x : K, (h x : Y) = e x.1) : AffineFun K' →ₗ[ℝ] AffineFun K where
  toFun g := ⟨g.toContinuousMap.comp h, let ⟨f, hf⟩ := g.exists_affine
    ⟨f.comp e.toLinearMap.toAffineMap, fun x ↦ by simpa [hc x] using hf (h x)⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private noncomputable def transportAffineEquiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : X ≃L[ℝ] Y) (K : StateSpace X) (K' : StateSpace Y)
    (hK : (K' : Set Y) = e '' (K : Set X)) : AffineFun K' ≃ₗ[ℝ] AffineFun K :=
  let h := transportStateHomeo e K K' hK
  let F := affinePrecomp e.toContinuousLinearMap ⟨h.symm, h.symm.continuous⟩ (fun _ ↦ rfl)
  let G := affinePrecomp e.symm.toContinuousLinearMap ⟨h, h.continuous⟩ (fun _ ↦ rfl)
  { toFun := F, map_add' := F.map_add', map_smul' := F.map_smul', invFun := G
    left_inv := fun _ ↦ by ext x; exact congrArg _ (h.symm_apply_apply x)
    right_inv := fun _ ↦ by ext x; exact congrArg _ (h.apply_symm_apply x) }

private noncomputable def transportDualEquiv {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [FiniteDimensional ℝ Y] [T2Space Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (e : X ≃L[ℝ] Y) (K : StateSpace X) (K' : StateSpace Y)
    (hK : (K' : Set Y) = e '' (K : Set X)) :
    StrongDual ℝ (AffineFun K) ≃ₗ[ℝ] StrongDual ℝ (AffineFun K') :=
  let eqCLM := (transportAffineEquiv e K K' hK).toContinuousLinearEquiv
  { toFun := fun φ ↦ φ.comp eqCLM.toContinuousLinearMap, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, invFun := fun ψ ↦ ψ.comp eqCLM.symm.toContinuousLinearMap
    left_inv := fun φ ↦ by ext f; exact congrArg φ (eqCLM.apply_symm_apply f)
    right_inv := fun ψ ↦ by ext g; exact congrArg ψ (eqCLM.symm_apply_apply g) }

@[instance_reducible] private def twoFamAdd.{w} {A B : Type w} [instA : AddCommGroup A]
    [instB : AddCommGroup B] : ∀ i : Fin 2, AddCommGroup (twoFam A B i)
  | ⟨0, _⟩ => instA | ⟨1, _⟩ => instB

@[instance_reducible] private def twoFamMod.{w} {A B : Type w} [instA : AddCommGroup A]
    [instB : AddCommGroup B] [mA : Module ℝ A] [mB : Module ℝ B] :
    ∀ i : Fin 2, @Module ℝ (twoFam A B i) Real.semiring (twoFamAdd i).toAddCommMonoid
  | ⟨0, _⟩ => mA | ⟨1, _⟩ => mB

@[instance_reducible] private def twoFamTop.{w} {A B : Type w}
    [tA : TopologicalSpace A] [tB : TopologicalSpace B] :
    ∀ i : Fin 2, TopologicalSpace (twoFam A B i)
  | ⟨0, _⟩ => tA | ⟨1, _⟩ => tB

private def twoFamK.{w} {A B : Type w} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    (K_A : StateSpace A) (K_B : StateSpace B) :
    ∀ i : Fin 2, @StateSpace (twoFam A B i) (twoFamAdd i) (twoFamMod i) (twoFamTop i)
  | ⟨0, _⟩ => K_A | ⟨1, _⟩ => K_B

@[instance_reducible] private def twoFamMeas.{w} {A B : Type w} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    (K_A : StateSpace A) (K_B : StateSpace B)
    [mA : MeasurableSpace K_A] [mB : MeasurableSpace K_B] :
    ∀ i : Fin 2, MeasurableSpace (twoFamK K_A K_B i)
  | ⟨0, _⟩ => mA | ⟨1, _⟩ => mB

private theorem twoFamBorel.{w} {A B : Type w} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    (K_A : StateSpace A) (K_B : StateSpace B)
    [mA : MeasurableSpace K_A] [bA : BorelSpace K_A]
    [mB : MeasurableSpace K_B] [bB : BorelSpace K_B] :
    ∀ i : Fin 2, @BorelSpace (twoFamK K_A K_B i)
      (@instTopologicalSpaceSubtype _ _ (twoFamTop i)) (twoFamMeas K_A K_B i)
  | ⟨0, _⟩ => bA | ⟨1, _⟩ => bB

private def mapStateSpace {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : X ≃L[ℝ] Y) (K : StateSpace X) : StateSpace Y :=
  ⟨e '' (K : Set X), K.nonempty.image e, K.isCompact.image e.continuous,
    K.convex.linear_image e.toLinearMap⟩

/-- **Bipartite GPT de Finetti representation theorem**: every normalized, positive,
permutation-invariant, marginal-compatible sequence `y n ∈ bipartiteCopySet K_A K_B n` admits a
Borel probability measure `μ` on `K_A × K_B` representing every moment
`bipartiteCopyPairing K_A K_B n (y n) ((⨂ₜ r, f r) ⊗ₜ (⨂ₜ r, g r))` as an integral over product
states. -/
theorem exists_representingMeasure_bipartite.{u, v} {X_A : Type u} {X_B : Type v}
    [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
    [FiniteDimensional ℝ X_A] [T2Space X_A] [IsTopologicalAddGroup X_A] [ContinuousSMul ℝ X_A]
    [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
    [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B]
    (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    [MeasurableSpace K_A] [BorelSpace K_A] [MeasurableSpace K_B] [BorelSpace K_B]
    (y : ∀ n : ℕ, (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B)))
    (hy_mem : ∀ n : ℕ, y n ∈ bipartiteCopySet K_A K_B n)
    (hy_perm : ∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
      bipartitePermAction K_A K_B n σ τ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), bipartiteMarginal K_A K_B hkn (y n) = y k) :
    ∃ μ : ProbabilityMeasure (K_A × K_B),
      ∀ (n : ℕ) (f : Fin n → AffineFun K_A) (g : Fin n → AffineFun K_B),
        bipartiteCopyPairing K_A K_B n (y n) ((⨂ₜ[ℝ] r, f r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, g r)) =
          ∫ p : K_A × K_B,
            (∏ r : Fin n, f r p.1) * (∏ r : Fin n, g r p.2) ∂(μ : Measure (K_A × K_B)) := by
  let Y_A := ULift.{v, u} X_A
  let Y_B := ULift.{u, v} X_B
  have : IsTopologicalAddGroup Y_A := isTopologicalAddGroup_ulift.{u, v}
  have : ContinuousSMul ℝ Y_A := continuousSMul_ulift.{u, v}
  have : IsTopologicalAddGroup Y_B := isTopologicalAddGroup_ulift.{v, u}
  have : ContinuousSMul ℝ Y_B := continuousSMul_ulift.{v, u}
  let eA := uliftCLE.{u, v} X_A
  let eB := uliftCLE.{v, u} X_B
  have : FiniteDimensional ℝ Y_A := eA.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ Y_B := eB.toLinearEquiv.finiteDimensional
  let K_A' := mapStateSpace eA K_A
  let K_B' := mapStateSpace eB K_B
  let : MeasurableSpace K_A' := borel K_A'
  have : BorelSpace K_A' := ⟨rfl⟩
  let : MeasurableSpace K_B' := borel K_B'
  have : BorelSpace K_B' := ⟨rfl⟩
  let : ∀ i : Fin 2, AddCommGroup (twoFam Y_A Y_B i) := twoFamAdd
  let : ∀ i : Fin 2, Module ℝ (twoFam Y_A Y_B i) := twoFamMod
  let : ∀ i : Fin 2, TopologicalSpace (twoFam Y_A Y_B i) := twoFamTop
  have : ∀ i : Fin 2, FiniteDimensional ℝ (twoFam Y_A Y_B i)
    | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  have : ∀ i : Fin 2, T2Space (twoFam Y_A Y_B i)
    | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  have : ∀ i : Fin 2, IsTopologicalAddGroup (twoFam Y_A Y_B i)
    | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  have : ∀ i : Fin 2, ContinuousSMul ℝ (twoFam Y_A Y_B i)
    | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  let K2 := twoFamK K_A' K_B'
  let : ∀ i : Fin 2, MeasurableSpace (K2 i) := twoFamMeas K_A' K_B'
  have : ∀ i : Fin 2, BorelSpace (K2 i) := twoFamBorel K_A' K_B'
  let e0 : X_A ≃L[ℝ] twoFam Y_A Y_B 0 := eA
  let e1 : X_B ≃L[ℝ] twoFam Y_A Y_B 1 := eB
  let dual0 := transportDualEquiv e0 K_A (K2 0) rfl
  let dual1 := transportDualEquiv e1 K_B (K2 1) rfl
  let aff0 := transportAffineEquiv e0 K_A (K2 0) rfl
  let aff1 := transportAffineEquiv e1 K_B (K2 1) rfl
  let h0 := transportStateHomeo e0 K_A (K2 0) rfl
  let h1 := transportStateHomeo e1 K_B (K2 1) rfl
  let toMulti : ∀ n : ℕ, ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) ≃ₗ[ℝ]
      (⨂[ℝ] (i : Fin 2), ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K2 i))) := fun n ↦
    (TensorProduct.congr (PiTensorProduct.congr fun _ ↦ dual0)
      (PiTensorProduct.congr fun _ ↦ dual1)).trans
      (finTwoTensorEquiv fun i : Fin 2 ↦ ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K2 i)))
  have h_toMulti_tmul : ∀ (n : ℕ) (uA : Fin n → StrongDual ℝ (AffineFun K_A))
      (uB : Fin n → StrongDual ℝ (AffineFun K_B)),
      toMulti n ((⨂ₜ[ℝ] r, uA r) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, uB r)) = (PiTensorProduct.tprod ℝ)
        (pairDep (M := fun i ↦ ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K2 i)))
          (⨂ₜ[ℝ] r, dual0 (uA r)) (⨂ₜ[ℝ] r, dual1 (uB r))) := fun n uA uB ↦ by
    simp only [toMulti, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      PiTensorProduct.congr_tprod, finTwoTensorEquiv_tmul]
  have hadj : ∀ (n : ℕ) (w) (f : ∀ i : Fin 2, Fin n → AffineFun (K2 i)),
      multipartiteCopyPairing K2 n (toMulti n w) (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) =
        bipartiteCopyPairing K_A K_B n w
          ((⨂ₜ[ℝ] r, aff0 (f 0 r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, aff1 (f 1 r))) := fun n w f ↦ by
    refine bipartite_eq_of_tprod
      (((multipartiteCopyPairing K2 n).flip (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r)).comp
        (toMulti n).toLinearMap)
      ((bipartiteCopyPairing K_A K_B n).flip
        ((⨂ₜ[ℝ] r, aff0 (f 0 r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, aff1 (f 1 r)))) (fun uA uB ↦ ?_) w
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h_toMulti_tmul,
      LinearMap.flip_apply, LinearMap.flip_apply,
      show (⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, f i r) = (PiTensorProduct.tprod ℝ)
        (pairDep (M := fun i ↦ ⨂[ℝ] (_ : Fin n), AffineFun (K2 i))
          (⨂ₜ[ℝ] r, f 0 r) (⨂ₜ[ℝ] r, f 1 r)) by congr 1; ext i; fin_cases i <;> rfl,
      multipartiteCopyPairing_tprod, bipartiteCopyPairing_tmul_tmul, Fin.prod_univ_two]
    simp only [pairDep, piTensorDualPairing_tprod_tprod]; rfl
  have hunit0 : aff0 (AffineFun.unitEffect (K2 0)) = AffineFun.unitEffect K_A := by ext; rfl
  have hunit1 : aff1 (AffineFun.unitEffect (K2 1)) = AffineFun.unitEffect K_B := by ext; rfl
  have hdual0_u : ∀ φ, dual0 φ (AffineFun.unitEffect (K2 0)) = φ (AffineFun.unitEffect K_A) :=
    fun φ ↦ congrArg φ hunit0
  have hdual1_u : ∀ φ, dual1 φ (AffineFun.unitEffect (K2 1)) = φ (AffineFun.unitEffect K_B) :=
    fun φ ↦ congrArg φ hunit1
  obtain ⟨μ2, hμ2⟩ := exists_representingMeasure_multipartite K2 (fun n ↦ toMulti n (y n))
    (fun n ↦ ⟨by
        have h1 := hadj n (y n) (fun i _ ↦ AffineFun.unitEffect (K2 i))
        rw [hunit0, hunit1] at h1; exact h1.trans (hy_mem n).1,
      fun f hf ↦ by
        rw [hadj n (y n) f]
        exact (hy_mem n).2 _ _ (fun r x ↦ hf 0 r (h0.symm x)) (fun r x ↦ hf 1 r (h1.symm x))⟩)
    (fun n σ ↦ by
      have hcomm : multipartitePermAction K2 n σ (toMulti n (y n)) =
          toMulti n (bipartitePermAction K_A K_B n (σ 0) (σ 1) (y n)) := by
        refine bipartite_eq_of_tprod ((multipartitePermAction K2 n σ).comp (toMulti n).toLinearMap)
          ((toMulti n).toLinearMap.comp (bipartitePermAction K_A K_B n (σ 0) (σ 1)).toLinearMap)
          (fun uA uB ↦ ?_) (y n)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, bipartitePermAction_tmul_tprod,
          h_toMulti_tmul, multipartitePermAction_tprod]
        congr 1; ext i; fin_cases i <;> · dsimp [pairDep]; rw [permAction_tprod]; rfl
      rw [hcomm, hy_perm n (σ 0) (σ 1)])
    (fun {k n} hkn ↦ by
      have hcomm : multipartiteMarginal K2 hkn (toMulti n (y n)) =
          toMulti k (bipartiteMarginal K_A K_B hkn (y n)) := by
        refine bipartite_eq_of_tprod ((multipartiteMarginal K2 hkn).comp (toMulti n).toLinearMap)
          ((toMulti k).toLinearMap.comp (bipartiteMarginal K_A K_B hkn)) (fun uA uB ↦ ?_) (y n)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.coe_toLinearMap, bipartiteMarginal_tmul_tprod, map_smul,
          h_toMulti_tmul, h_toMulti_tmul]
        let v : ∀ i : Fin 2, Fin n → StrongDual ℝ (AffineFun (K2 i)) :=
          pairDep (fun r ↦ dual0 (uA r)) (fun r ↦ dual1 (uB r))
        rw [show (PiTensorProduct.tprod ℝ)
            (pairDep (M := fun i ↦ ⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun (K2 i)))
              (⨂ₜ[ℝ] r, dual0 (uA r)) (⨂ₜ[ℝ] r, dual1 (uB r))) = ⨂ₜ[ℝ] i, ⨂ₜ[ℝ] r, v i r by
            congr 1; ext i; fin_cases i <;> rfl, multipartiteMarginal_tprod_tprod]
        simp only [marginalMap_tprod]
        rw [(PiTensorProduct.tprod ℝ).map_smul_univ
          (fun i ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
            v i r (AffineFun.unitEffect (K2 i)))
          (fun i ↦ ⨂ₜ[ℝ] (r : Fin k), v i ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩), Fin.prod_univ_two]
        simp only [v, pairDep, hdual0_u, hdual1_u]
        congr 1; congr 1; ext i; fin_cases i <;> rfl
      rw [hcomm, hy_marg hkn])
  have : SecondCountableTopology K_A := secondCountable_stateSpace K_A
  have : SecondCountableTopology K_B := secondCountable_stateSpace K_B
  have : ∀ i : Fin 2, SecondCountableTopology (K2 i) := fun i ↦ secondCountable_stateSpace (K2 i)
  let proj : (∀ i : Fin 2, K2 i) → K_A × K_B := fun x ↦ (h0 (x 0), h1 (x 1))
  have hproj_cont : Continuous proj :=
    (h0.continuous.comp (continuous_apply (0 : Fin 2))).prodMk
      (h1.continuous.comp (continuous_apply (1 : Fin 2)))
  let μ : ProbabilityMeasure (K_A × K_B) :=
    ⟨(μ2 : Measure (∀ i : Fin 2, K2 i)).map proj,
      (Measure.isProbabilityMeasure_map_iff hproj_cont.measurable.aemeasurable).mpr inferInstance⟩
  refine ⟨μ, fun n f g ↦ ?_⟩
  have hcont : Continuous fun p : K_A × K_B ↦ (∏ r : Fin n, f r p.1) * (∏ r : Fin n, g r p.2) :=
    (continuous_finsetProd Finset.univ fun r _ ↦ (f r).continuous.comp continuous_fst).mul
      (continuous_finsetProd Finset.univ fun r _ ↦ (g r).continuous.comp continuous_snd)
  change _ = ∫ p, (∏ r : Fin n, f r p.1) * (∏ r : Fin n, g r p.2)
    ∂((μ2 : Measure (∀ i : Fin 2, K2 i)).map proj)
  rw [integral_map hproj_cont.measurable.aemeasurable hcont.aestronglyMeasurable]
  let f' : Fin n → AffineFun (K2 0) := fun r ↦ aff0.symm (f r)
  let g' : Fin n → AffineFun (K2 1) := fun r ↦ aff1.symm (g r)
  have hf_eq : ∀ r, aff0 (f' r) = f r := fun r ↦ aff0.apply_symm_apply (f r)
  have hg_eq : ∀ r, aff1 (g' r) = g r := fun r ↦ aff1.apply_symm_apply (g r)
  let fg : ∀ i : Fin 2, Fin n → AffineFun (K2 i) := pairDep f' g'
  have hfg := (hadj n (y n) fg).symm
  rw [show (fun r ↦ aff0 (fg 0 r)) = f from funext hf_eq,
    show (fun r ↦ aff1 (fg 1 r)) = g from funext hg_eq] at hfg
  rw [hfg, hμ2 n fg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp [proj, fg, pairDep]; rw [Fin.prod_univ_two]; congr 1

/-- Bochner integral corollary of `exists_representingMeasure_bipartite` expressing any linear
image `L (y n)` into a real Banach space `F` as the Bochner integral of
`L ((tprodEvalState ... p.1) ⊗ₜ (tprodEvalState ... p.2))`. -/
theorem eq_integral_tprodEvalState_bipartite.{u, v, w} {X_A : Type u} {X_B : Type v}
    [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
    [FiniteDimensional ℝ X_A] [T2Space X_A] [IsTopologicalAddGroup X_A] [ContinuousSMul ℝ X_A]
    [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
    [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B]
    (K_A : StateSpace X_A) (K_B : StateSpace X_B)
    [MeasurableSpace K_A] [BorelSpace K_A] [MeasurableSpace K_B] [BorelSpace K_B]
    (y : ∀ n : ℕ, (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B)))
    (hy_mem : ∀ n : ℕ, y n ∈ bipartiteCopySet K_A K_B n)
    (hy_perm : ∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
      bipartitePermAction K_A K_B n σ τ (y n) = y n)
    (hy_marg : ∀ {k n : ℕ} (hkn : k ≤ n), bipartiteMarginal K_A K_B hkn (y n) = y k) :
    ∃ μ : ProbabilityMeasure (K_A × K_B),
      ∀ (n : ℕ) {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (L : ((⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
          (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) →ₗ[ℝ] F),
        L (y n) = ∫ p : K_A × K_B,
          L ((tprodEvalState (fun _ : Fin n ↦ K_A) (fun _ ↦ p.1)) ⊗ₜ[ℝ]
            (tprodEvalState (fun _ : Fin n ↦ K_B) (fun _ ↦ p.2)))
              ∂(μ : Measure (K_A × K_B)) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_representingMeasure_bipartite.{u, v} K_A K_B y hy_mem hy_perm hy_marg
  refine ⟨μ, fun n {F} _ _ _ L ↦ ?_⟩
  have : CompactSpace K_A := compactSpace_stateSpace K_A
  have : CompactSpace K_B := compactSpace_stateSpace K_B
  have : SecondCountableTopology K_A := secondCountable_stateSpace K_A
  have : SecondCountableTopology K_B := secondCountable_stateSpace K_B
  let bA := Module.finBasis ℝ (AffineFun K_A)
  let bB := Module.finBasis ℝ (AffineFun K_B)
  let B := (Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual bA).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ dualBasisStrongDual bB)
  have hrepr : ∀ (z : (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B))) (p),
      B.repr z p = bipartiteCopyPairing K_A K_B n z
        ((⨂ₜ[ℝ] r, bA (p.1 r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, bB (p.2 r))) := fun z p ↦ by
    refine TensorProduct.inductionOn z (fun zA zB ↦ ?_)
      (fun _ _ hx₁ hx₂ ↦ by simp [hx₁, hx₂])
    dsimp [B]
    rw [Module.Basis.tensorProduct_repr_tmul_apply, bipartiteCopyPairing_tmul_tmul,
      repr_piTensor_dualBasisStrongDual, repr_piTensor_dualBasisStrongDual,
      smul_eq_mul, mul_comm]
  let φ : K_A × K_B → (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_A)) ⊗[ℝ]
      (⨂[ℝ] (_ : Fin n), StrongDual ℝ (AffineFun K_B)) := fun ab ↦
    (tprodEvalState (fun _ : Fin n ↦ K_A) (fun _ ↦ ab.1)) ⊗ₜ[ℝ]
      (tprodEvalState (fun _ : Fin n ↦ K_B) (fun _ ↦ ab.2))
  have hφ_eq : ∀ ab, L (φ ab) = ∑ p,
      ((∏ r : Fin n, bA (p.1 r) ab.1) * (∏ r : Fin n, bB (p.2 r) ab.2)) • L (B p) := fun ab ↦ by
    have hdecomp : φ ab = ∑ p,
        ((∏ r : Fin n, bA (p.1 r) ab.1) * (∏ r : Fin n, bB (p.2 r) ab.2)) • B p := by
      conv_lhs => rw [← B.sum_repr (φ ab)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hrepr (φ ab) p]; simp [φ, tprodEvalState_def]
    rw [hdecomp, map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul L _ (B p)
  have hy_eq : L (y n) = ∑ p,
      (bipartiteCopyPairing K_A K_B n (y n)
        ((⨂ₜ[ℝ] r, bA (p.1 r)) ⊗ₜ[ℝ] (⨂ₜ[ℝ] r, bB (p.2 r)))) • L (B p) := by
    conv_lhs => rw [← B.sum_repr (y n), map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hrepr, map_smul]
  have hint_p : ∀ p, Integrable (fun ab : K_A × K_B ↦
      ((∏ r : Fin n, bA (p.1 r) ab.1) * (∏ r : Fin n, bB (p.2 r) ab.2)) • L (B p))
      (μ : Measure (K_A × K_B)) := fun p ↦
    (((continuous_finsetProd Finset.univ fun r _ ↦ (bA (p.1 r)).continuous.comp continuous_fst).mul
      (continuous_finsetProd Finset.univ fun r _ ↦
        (bB (p.2 r)).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_const (L (B p))
  change L (y n) = ∫ ab, L (φ ab) ∂(μ : Measure (K_A × K_B))
  simp_rw [hφ_eq]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_p p, hy_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [integral_smul_const, hμ n (fun r ↦ bA (p.1 r)) (fun r ↦ bB (p.2 r))]

end MultipartiteAndBipartiteDeFinetti

end DeFinettiRepresentation

end PaperLib.Optimization.StateSpace
