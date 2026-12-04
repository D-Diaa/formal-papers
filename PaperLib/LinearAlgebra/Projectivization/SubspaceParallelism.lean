module

public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Spread

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Subspace Parallelisms in Projective Spaces

This module develops the coordinate-free theory of $t$-parallelisms (packings of $(t - 1)$-spreads)
in `ℙ F V`, their semilinear invariance, finite counting characterizations in $\dim_F V = 4$, and
concrete positive and negative witnesses over `ZMod 2` under standard Lean axioms.

## Main declarations

* `Projectivization.IsParallelism`, `Projectivization.isParallelism_def`,
  `Projectivization.isParallelism_iff`: definition and characterizations of a $t$-parallelism.
* `Projectivization.IsPartialSpread.map_semilinearEquiv`,
  `Projectivization.IsSpread.map_semilinearEquiv`,
  `Projectivization.IsParallelism.map_semilinearEquiv`, `Projectivization.IsParallelism.map`:
  transport of partial spreads, spreads, and parallelisms along semilinear and linear equivalences.
* `Projectivization.ncard_submodules_finrank_two_of_finrank_four`,
  `Projectivization.IsSpread.ncard_of_finrank_four`,
  `Projectivization.isParallelism_two_iff_pairwise_disjoint_and_ncard`,
  `Projectivization.IsParallelism.ncard_of_finrank_four`: counting formulas and the finite
  pairwise-disjoint characterization for $2$-parallelisms in $\dim_F V = 4$.
* `Projectivization.exists_isParallelism_two_zmod_two`,
  `Projectivization.not_isParallelism_two_singleton`: positive parallelism packing of $35$ lines
  into $7$ spreads in `Fin 4 → ZMod 2`, and non-parallelism witness for a single spread.
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Parallelisms and Semilinear Transport -/

section ParallelismAndSemilinear

variable {F K V W : Type*} [DivisionRing F] [DivisionRing K]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module K W]

/-- A *$t$-parallelism* (or packing of $(t - 1)$-spreads) of $V$ is a pairwise disjoint family of
$t$-spreads whose union contains every $t$-dimensional $F$-subspace of $V$. -/
@[expose] def IsParallelism (t : ℕ) (P : Set (Set (Submodule F V))) : Prop :=
  (∀ S ∈ P, IsSpread t S) ∧ P.Pairwise Disjoint ∧
    ∀ L : Submodule F V, Module.finrank F L = t → ∃ S ∈ P, L ∈ S

/-- Definitional unfolding of `Projectivization.IsParallelism`. -/
theorem isParallelism_def (t : ℕ) (P : Set (Set (Submodule F V))) :
    IsParallelism t P = ((∀ S ∈ P, IsSpread t S) ∧ P.Pairwise Disjoint ∧
      ∀ L : Submodule F V, Module.finrank F L = t → ∃ S ∈ P, L ∈ S) := by rfl

/-- Characterization of `Projectivization.IsParallelism`. -/
@[simp, grind =]
theorem isParallelism_iff {t : ℕ} {P : Set (Set (Submodule F V))} :
    IsParallelism t P ↔ (∀ S ∈ P, IsSpread t S) ∧ P.Pairwise Disjoint ∧
      ∀ L : Submodule F V, Module.finrank F L = t → ∃ S ∈ P, L ∈ S := by rfl

private lemma map_symm_map_semilinear {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (L : Submodule F V) :
    (L.map e.toLinearMap).map e.symm.toLinearMap = L := by
  ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ (e.symm_apply_apply u ▸ h) ▸ hu,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma map_semilinear_injective {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) :
    Function.Injective (Submodule.map e.toLinearMap) := fun L₁ L₂ h ↦ by
  rw [← map_symm_map_semilinear e L₁, ← map_symm_map_semilinear e L₂, h]

private lemma finrank_map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (L : Submodule F V) :
    Module.finrank K (L.map e.toLinearMap) = Module.finrank F L := by
  have heq : (IsCollineation.semilinearMapEquiv e).subspaceOrderIso L.projectivization =
      (L.map e.toLinearMap).projectivization := by
    apply SetLike.ext; intro p
    induction p using Projectivization.ind with | h w hw =>
    rw [IsCollineation.mem_subspaceOrderIso_iff, semilinearMapEquiv_symm, semilinearMapEquiv_mk,
      Submodule.mk_mem_projectivization_iff, Submodule.mk_mem_projectivization_iff,
      Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun hwL ↦ ⟨e.symm w, hwL, e.apply_symm_apply w⟩,
      fun ⟨u, hu, huw⟩ ↦ by simpa [← huw] using hu⟩
  by_cases hfin : Module.Finite F L
  · have _ : Module.Finite F L.projectivization.submodule := by
      rwa [Subspace.submodule.apply_symm_apply]
    have h := (IsCollineation.semilinearMapEquiv e).finrank_subspaceOrderIso L.projectivization
    rwa [heq, Subspace.submodule.apply_symm_apply, Subspace.submodule.apply_symm_apply] at h
  · have hnot : ¬ Module.Finite K (L.map e.toLinearMap) := fun hM ↦ hfin <| by
      have h1 : Module.Finite K ((L.map e.toLinearMap).projectivization).submodule := by
        rwa [Subspace.submodule.apply_symm_apply]
      rw [← heq, (IsCollineation.semilinearMapEquiv e).finite_subspaceOrderIso_iff,
        Subspace.submodule.apply_symm_apply] at h1
      exact h1
    let _ : Module.Free F L := Module.Free.of_divisionRing F L
    let _ : Module.Free K ↥(L.map e.toLinearMap) := Module.Free.of_divisionRing K _
    rw [Module.finrank_of_not_finite hnot, Module.finrank_of_not_finite hfin]

private lemma disjoint_map_semilinearEquiv_iff {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (L₁ L₂ : Submodule F V) :
    Disjoint (L₁.map e.toLinearMap) (L₂.map e.toLinearMap) ↔ Disjoint L₁ L₂ := by
  rw [Submodule.disjoint_def, Submodule.disjoint_def]
  refine ⟨fun h x hx₁ hx₂ ↦ e.injective (by simpa using h (e x) ⟨x, hx₁, rfl⟩ ⟨x, hx₂, rfl⟩), ?_⟩
  rintro h _ ⟨x, hx₁, rfl⟩ ⟨y, hx₂, hyx⟩
  obtain rfl : x = y := e.injective hyx.symm
  simp [h x hx₁ hx₂]

/-- Transport of `IsPartialSpread` along a semilinear equivalence. -/
theorem IsPartialSpread.map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {t : ℕ} {S : Set (Submodule F V)}
    (hS : IsPartialSpread t S) (e : V ≃ₛₗ[σ] W) :
    IsPartialSpread t ((Submodule.map e.toLinearMap) '' S) := by
  rw [isPartialSpread_iff] at hS ⊢
  refine ⟨?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    rw [finrank_map_semilinearEquiv, hS.1 U hU]
  · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne
    exact (disjoint_map_semilinearEquiv_iff e U₁ U₂).mpr
      (hS.2 hU₁ hU₂ fun h ↦ hne (congrArg _ h))

/-- Transport of `IsSpread` along a semilinear equivalence. -/
theorem IsSpread.map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {t : ℕ} {S : Set (Submodule F V)}
    (hS : IsSpread t S) (e : V ≃ₛₗ[σ] W) :
    IsSpread t ((Submodule.map e.toLinearMap) '' S) := by
  rw [isSpread_iff] at hS ⊢
  refine ⟨hS.1.map_semilinearEquiv e, fun w hw ↦ ?_⟩
  obtain ⟨U, hUS, hvU⟩ := hS.2 (e.symm w) (fun h ↦ hw (by simpa using congrArg e h))
  exact ⟨U.map e.toLinearMap, ⟨U, hUS, rfl⟩, ⟨e.symm w, hvU, e.apply_symm_apply w⟩⟩

/-- Transport of `IsParallelism` along a semilinear equivalence. -/
theorem IsParallelism.map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {t : ℕ} {P : Set (Set (Submodule F V))}
    (hP : IsParallelism t P) (e : V ≃ₛₗ[σ] W) :
    IsParallelism t ((Set.image (Submodule.map e.toLinearMap)) '' P) := by
  rw [isParallelism_iff] at hP ⊢
  refine ⟨?_, ?_, fun M hM ↦ ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact (hP.1 S hS).map_semilinearEquiv e
  · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
    exact Set.disjoint_image_of_injective (map_semilinear_injective e)
      (hP.2.1 hS₁ hS₂ fun h ↦ hne (congrArg _ h))
  · obtain ⟨S, hS, hmem⟩ := hP.2.2 (M.map e.symm.toLinearMap)
      (by rw [finrank_map_semilinearEquiv e.symm M, hM])
    exact ⟨(Submodule.map e.toLinearMap) '' S, ⟨S, hS, rfl⟩,
      ⟨M.map e.symm.toLinearMap, hmem, map_symm_map_semilinear e.symm M⟩⟩

/-- Transport of `IsParallelism` along a linear equivalence. -/
theorem IsParallelism.map {V' : Type*} [AddCommGroup V'] [Module F V'] {t : ℕ}
    {P : Set (Set (Submodule F V))} (hP : IsParallelism t P) (e : V ≃ₗ[F] V') :
    IsParallelism t ((Set.image (Submodule.map e.toLinearMap)) '' P) :=
  hP.map_semilinearEquiv e

end ParallelismAndSemilinear

/-! ### 2. Finite Counting Criterion for 2-Parallelisms in Dimension 4 -/

section ParallelismCounting

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- In a $4$-dimensional vector space over a finite field $F$ of cardinality $q$, there are
$(q^2 + 1)(q^2 + q + 1)$ subspaces of dimension $2$. -/
theorem ncard_submodules_finrank_two_of_finrank_four (hV : Module.finrank F V = 4) :
    {L : Submodule F V | Module.finrank F L = 2}.ncard =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred]
  have h1 : Nat.card {L : Submodule F V // Module.finrank F L = 2} = qBinom (Nat.card F) 4 2 := by
    simpa [hV] using Submodule.natCard_finrank_eq (F := F) (V := V) 2
  rw [h1]
  have hqb : qBinom (Nat.card F) 4 2 =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
    simp only [qBinom_succ_succ, qBinom_self, qBinom_zero_right, qBinom_zero_left_succ]
    ring
  exact hqb

/-- Every $2$-spread in a $4$-dimensional vector space over a finite field $F$ has cardinality
$|F|^2 + 1$. -/
theorem IsSpread.ncard_of_finrank_four {S : Set (Submodule F V)} (hV : Module.finrank F V = 4)
    (hS : IsSpread 2 S) : S.ncard = Nat.card F ^ 2 + 1 := by
  cases nonempty_fintype F
  have heq := (isSpread_iff_ncard_mul_eq hS.1).mp hS
  rw [hV, ← Nat.card_eq_fintype_card] at heq
  have hq : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hfac : Nat.card F ^ 4 - 1 = (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 - 1) := by
    rw [show Nat.card F ^ 4 = (Nat.card F ^ 2) ^ 2 by ring, ← one_pow 2, Nat.sq_sub_sq, one_pow]
  have hpos : 0 < Nat.card F ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  exact Nat.eq_of_mul_eq_mul_right hpos (heq.trans hfac)

/-- **Finite counting criterion for $2$-parallelisms in dimension $4$**: a family $P$ of
$2$-spreads of $V$ ($\dim_F V = 4$) is a $2$-parallelism if and only if $P$ is pairwise disjoint
and $|P| = |F|^2 + |F| + 1$. -/
theorem isParallelism_two_iff_pairwise_disjoint_and_ncard {P : Set (Set (Submodule F V))}
    (hV : Module.finrank F V = 4) (hsp : ∀ S ∈ P, IsSpread 2 S) :
    IsParallelism 2 P ↔ P.Pairwise Disjoint ∧ P.ncard = Nat.card F ^ 2 + Nat.card F + 1 := by
  classical
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let G₂ : Set (Submodule F V) := {L : Submodule F V | Module.finrank F L = 2}
  have hsub : ⋃₀ P ⊆ G₂ := fun L ⟨S, hSP, hLS⟩ ↦ (hsp S hSP).1.1 L hLS
  have hG₂ : G₂.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F ^ 2 + 1) := by
    rw [ncard_submodules_finrank_two_of_finrank_four hV, mul_comm]
  have hunion : P.Pairwise Disjoint → (⋃₀ P).ncard = P.ncard * (Nat.card F ^ 2 + 1) := fun hd ↦ by
    have hPfin : P.Finite := Set.toFinite P
    rw [Set.sUnion_eq_biUnion, hPfin.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hd,
      finsum_mem_eq_finite_toFinset_sum _ hPfin,
      Finset.sum_congr rfl (fun S hS ↦ (hsp S (hPfin.mem_toFinset.mp hS)).ncard_of_finrank_four hV),
      Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card P hPfin]
  rw [isParallelism_iff]
  refine ⟨fun ⟨_, hd, hcov⟩ ↦
      ⟨hd, Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (Nat.card F ^ 2)) ?_⟩,
    fun ⟨hd, hcard⟩ ↦ ⟨hsp, hd, fun L hL ↦ Set.mem_sUnion.mp ?_⟩⟩
  · have heq : ⋃₀ P = G₂ := Set.Subset.antisymm hsub fun L hL ↦ by
      obtain ⟨S, hSP, hLS⟩ := hcov L hL
      exact ⟨S, hSP, hLS⟩
    rw [← hunion hd, heq, hG₂]
  · rwa [Set.eq_of_subset_of_ncard_le hsub (by rw [hunion hd, hcard, hG₂]) (Set.toFinite G₂)]

/-- Every $2$-parallelism of a $4$-dimensional vector space over a finite field $F$ has cardinality
$|F|^2 + |F| + 1$. -/
theorem IsParallelism.ncard_of_finrank_four {P : Set (Set (Submodule F V))}
    (hV : Module.finrank F V = 4) (hP : IsParallelism 2 P) :
    P.ncard = Nat.card F ^ 2 + Nat.card F + 1 :=
  ((isParallelism_two_iff_pairwise_disjoint_and_ncard hV hP.1).mp hP).2

end ParallelismCounting

/-! ### 3. Concrete Parallelism Witnesses over `ZMod 2` -/

section ConcreteWitnesses

private def zmod2Line (u v : Fin 4 → ZMod 2) : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) {u, v}

private def starterVectorsZMod2 : Fin 5 → (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) :=
  ![(![1, 0, 0, 0], ![0, 1, 0, 1]),
    (![0, 1, 0, 0], ![1, 0, 1, 1]),
    (![0, 1, 1, 1], ![1, 0, 0, 1]),
    (![0, 0, 0, 1], ![0, 0, 1, 0]),
    (![0, 1, 1, 0], ![1, 0, 1, 0])]

private def cycleAutZMod2Map : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 2, x 0 + x 2, x 1, x 3]
  map_add' x y := by ext i; fin_cases i <;> simp [Pi.add_apply, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_add]

private def cycleAutZMod2Inv : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 1 + x 0, x 2, x 0, x 3]
  map_add' x y := by ext i; fin_cases i <;> simp [Pi.add_apply, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_add]

private def cycleAutZMod2 : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  LinearEquiv.ofLinearMap cycleAutZMod2Map cycleAutZMod2Inv
    (LinearMap.ext fun v ↦ funext fun i ↦ by
      have hz : ∀ y : ZMod 2, y + y = 0 := by decide
      fin_cases i
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv]
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv]
        rw [add_assoc, hz (v 0), add_zero]
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv]
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv])
    (LinearMap.ext fun v ↦ funext fun i ↦ by
      have hz : ∀ y : ZMod 2, y + y = 0 := by decide
      fin_cases i
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv]
        rw [add_assoc, hz (v 2), add_zero]
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv]
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv]
      · dsimp [cycleAutZMod2Map, cycleAutZMod2Inv])

private lemma cycleAutZMod2_iter_vec (k : Fin 7) (v : Fin 4 → ZMod 2) :
    (cycleAutZMod2 ^ k.val) v = Nat.iterate cycleAutZMod2Map k.val v := by
  induction k.val with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]
      rfl

private lemma mem_zmod2Line_iff {u v x : Fin 4 → ZMod 2} :
    x ∈ zmod2Line u v ↔ ∃ a b : ZMod 2, a • u + b • v = x := by
  rw [zmod2Line, ← Set.singleton_union, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨_, hx, _, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a • u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      b • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩

private lemma finrank_zmod2Line_of_ne {u v : Fin 4 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) : Module.finrank (ZMod 2) (zmod2Line u v) = 2 := by
  have hnot : v ∉ Submodule.span (ZMod 2) {u} := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hcases : c = 0 ∨ c = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c
    rcases hcases with rfl | rfl
    · rw [zero_smul] at hc; exact hv hc.symm
    · rw [one_smul] at hc; exact huv hc
  have h1 := Submodule.finrank_sup_span_singleton hnot
  rw [show zmod2Line u v = Submodule.span (ZMod 2) {u} ⊔ Submodule.span (ZMod 2) {v} by
    rw [zmod2Line, ← Set.singleton_union, Submodule.span_union], h1, finrank_span_singleton hu]

/-- Positive witness: `Fin 4 → ZMod 2` admits a `2`-parallelism of size `7`, partitioning the `35`
lines of `PG(3, 2)` into `7` mutually disjoint spreads of size `5`. -/
theorem exists_isParallelism_two_zmod_two :
    ∃ P : Set (Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))),
      IsParallelism 2 P ∧ P.ncard = 7 := by
  let L0 : Fin 5 → Submodule (ZMod 2) (Fin 4 → ZMod 2) := fun i ↦
    zmod2Line (starterVectorsZMod2 i).1 (starterVectorsZMod2 i).2
  let S0 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := Set.range L0
  have hS0_dim : ∀ i : Fin 5, Module.finrank (ZMod 2) (L0 i) = 2 := fun i ↦ by
    fin_cases i <;> exact finrank_zmod2Line_of_ne (by decide) (by decide) (by decide)
  have hcov : ∀ v : Fin 4 → ZMod 2, v ≠ 0 → ∃ i : Fin 5, v ∈ L0 i := fun v hv0 ↦ by
    have hcheck : ∀ v : Fin 4 → ZMod 2, v ≠ 0 →
        ∃ i : Fin 5, ∃ a b : ZMod 2,
          a • (starterVectorsZMod2 i).1 + b • (starterVectorsZMod2 i).2 = v := by decide
    obtain ⟨i, a, b, hab⟩ := hcheck v hv0
    exact ⟨i, mem_zmod2Line_iff.mpr ⟨a, b, hab⟩⟩
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (L0 i) (L0 j) := fun i j hij ↦ by
    rw [Submodule.disjoint_def]
    intro x hxi hxj
    obtain ⟨a₁, b₁, hx₁⟩ := mem_zmod2Line_iff.mp hxi
    obtain ⟨a₂, b₂, hx₂⟩ := mem_zmod2Line_iff.mp hxj
    have hcheck : ∀ i j : Fin 5, i ≠ j → ∀ a₁ b₁ a₂ b₂ : ZMod 2,
        a₁ • (starterVectorsZMod2 i).1 + b₁ • (starterVectorsZMod2 i).2 =
          a₂ • (starterVectorsZMod2 j).1 + b₂ • (starterVectorsZMod2 j).2 →
        a₁ • (starterVectorsZMod2 i).1 + b₁ • (starterVectorsZMod2 i).2 = 0 := by decide
    exact hx₁ ▸ hcheck i j hij a₁ b₁ a₂ b₂ (hx₁.trans hx₂.symm)
  have hS0 : IsSpread 2 S0 := by
    refine ⟨⟨?_, ?_⟩, fun v hv0 ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hS0_dim i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hdisj i j (fun h ↦ hne (congrArg L0 h))
    · obtain ⟨i, hi⟩ := hcov v hv0; exact ⟨L0 i, ⟨i, rfl⟩, hi⟩
  let S : Fin 7 → Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := fun k ↦
    (Submodule.map ((cycleAutZMod2 ^ k.val).toLinearMap)) '' S0
  have hS_sp : ∀ k : Fin 7, IsSpread 2 (S k) := fun k ↦
    hS0.map_semilinearEquiv (cycleAutZMod2 ^ k.val)
  have hS_disj : ∀ {k₁ k₂ : Fin 7}, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ ⟨_, ⟨j, rfl⟩, heq⟩
    have hvec : ∀ (k₁ k₂ : Fin 7), k₁ ≠ k₂ → ∀ i j : Fin 5,
        let f : Fin 7 → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) := fun k x ↦
          Nat.iterate cycleAutZMod2Map k.val x
        ¬ (f k₁ (starterVectorsZMod2 i).1 ∈
            zmod2Line (f k₂ (starterVectorsZMod2 j).1) (f k₂ (starterVectorsZMod2 j).2) ∧
          f k₁ (starterVectorsZMod2 i).2 ∈
            zmod2Line (f k₂ (starterVectorsZMod2 j).1) (f k₂ (starterVectorsZMod2 j).2)) := by
      intro k₁ k₂ hne i j
      simp only [mem_zmod2Line_iff]
      revert k₁ k₂ hne i j
      decide
    have hm1 : ((cycleAutZMod2 ^ k₁.val) (starterVectorsZMod2 i).1) ∈
        (L0 j).map (cycleAutZMod2 ^ k₂.val).toLinearMap := by
      rw [heq]
      exact ⟨(starterVectorsZMod2 i).1,
        Submodule.subset_span (Set.mem_insert _ _), rfl⟩
    have hm2 : ((cycleAutZMod2 ^ k₁.val) (starterVectorsZMod2 i).2) ∈
        (L0 j).map (cycleAutZMod2 ^ k₂.val).toLinearMap := by
      rw [heq]
      exact ⟨(starterVectorsZMod2 i).2,
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
    have hmem_iff : ∀ k : Fin 7, ∀ x : Fin 4 → ZMod 2,
        x ∈ (L0 j).map (cycleAutZMod2 ^ k.val).toLinearMap ↔
          x ∈ zmod2Line ((cycleAutZMod2 ^ k.val) (starterVectorsZMod2 j).1)
            ((cycleAutZMod2 ^ k.val) (starterVectorsZMod2 j).2) := fun k x ↦ by
      simp only [L0, zmod2Line, Submodule.map_span, Set.image_pair, LinearEquiv.coe_coe]
    rw [hmem_iff] at hm1 hm2
    simp_rw [cycleAutZMod2_iter_vec] at hm1 hm2
    exact hvec k₁ k₂ hne i j ⟨hm1, hm2⟩
  have hS_inj : Function.Injective S := fun k₁ k₂ heq ↦ by
    by_contra hne
    have hd := hS_disj hne
    rw [heq, disjoint_self, Set.bot_eq_empty] at hd
    have hmem : (L0 0).map (cycleAutZMod2 ^ k₂.val).toLinearMap ∈ S k₂ :=
      ⟨L0 0, ⟨0, rfl⟩, rfl⟩
    rw [hd] at hmem
    exact hmem
  refine ⟨Set.range S, ?_, ?_⟩
  · rw [isParallelism_two_iff_pairwise_disjoint_and_ncard
      (by simp) (by rintro _ ⟨k, rfl⟩; exact hS_sp k)]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      exact hS_disj (fun h ↦ hne (congrArg S h))
    · rw [Set.ncard_range_of_injective hS_inj, Nat.card_zmod]; norm_num
  · rw [Set.ncard_range_of_injective hS_inj, Nat.card_fin]

/-- Negative witness: a single $2$-spread in `Fin 4 → ZMod 2` is not a $2$-parallelism. -/
theorem not_isParallelism_two_singleton :
    ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)), IsSpread 2 S ∧ ¬ IsParallelism 2 {S} := by
  have hV : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
  obtain ⟨S, hS⟩ := exists_isSpread_of_dvd (F := ZMod 2) (V := Fin 4 → ZMod 2) (t := 2)
    (by decide) (by rw [hV]; decide)
  refine ⟨S, hS, fun hP ↦ ?_⟩
  have hcard := hP.ncard_of_finrank_four hV
  rw [Set.ncard_singleton, Nat.card_zmod] at hcard
  norm_num at hcard

end ConcreteWitnesses

end Projectivization
