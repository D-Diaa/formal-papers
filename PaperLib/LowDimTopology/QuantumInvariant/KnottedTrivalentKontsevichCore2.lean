module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.KontsevichGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic
public import PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevichCore1

@[expose] public section

/-!
# Framed Knotted Trivalent Graphs, Jacobi Diagram Algebras, Drinfeld Associators, and the
Kontsevich Integral

This module formalizes:
1. Abstract framed trivalent skeletons and their combinatorial operations (disjoint union, framing
   twists, triangle moves), together with a bridge to `PaperLib.Topology.KontsevichAdmissibleGraph`.
2. Uni-trivalent Jacobi diagrams on $m$ strands, the space $\mathcal{A}(\uparrow_m)$ modulo the
   AS, IHX, and STU relations, and weight systems associated to metric Lie algebras
   $(\mathfrak{g}, \langle \cdot, \cdot \rangle)$ and their multi-strand representations.
3. Graded-complete formal series, infinitesimal braided chord-diagram towers, and Drinfeld
   associators $\Phi$ satisfying the pentagon, hexagon, duality, and counit equations.
4. Framed knotted trivalent graphs (KTGs), the combinatorial Kontsevich integral $Z_\Phi$, its
   intertwining properties, universality as a finite-type (Vassiliev) invariant, and specialization
   to quantum Lie weight systems.
-/

namespace PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich

open scoped BigOperators
open PaperLib.Topology

/-! ## Section 1: Framed Trivalent Skeletons and Algebraic Operations -/

namespace MetricLieAlgebra

variable {k L I A : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [Fintype I] [DecidableEq I] [Ring A] [Algebra k A]

/-- Totally antisymmetric structure tensor $f_{abc} = \langle [e_a, e_b], e_c \rangle$. -/
def structConst (M : MetricLieAlgebra k L I) (a b c : I) : k :=
  M.inner ⁅M.basis a, M.basis b⁆ (M.basis c)

lemma structConst_skew (M : MetricLieAlgebra k L I) (a b c : I) :
    M.structConst b a c = - M.structConst a b c := by
  rw [structConst, structConst, ← lie_skew, map_neg, LinearMap.neg_apply]

lemma structConst_cyclic (M : MetricLieAlgebra k L I) (a b c : I) :
    M.structConst a b c = M.structConst b c a := by
  simp only [structConst]
  rw [M.inner_ad_inv, M.inner_symm]

/-- Contraction of two structure constants along the inverse metric yields the nested bracket
pairing $\langle [[e_a, e_b], e_c], e_e \rangle$. -/
lemma structConst_contract (M : MetricLieAlgebra k L I) (a b c e : I) :
    ∑ d : I, ∑ d' : I, M.structConst a b d * M.invMetric d d' * M.structConst d' c e =
      M.inner ⁅⁅M.basis a, M.basis b⁆, M.basis c⁆ (M.basis e) := by
  rw [M.inner_ad_inv]
  conv_rhs => rw [← M.completeness ⁅M.basis a, M.basis b⁆]
  simp only [structConst, M.inner_ad_inv, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- Metric-contracted Jacobi (IHX) identity for structure constants. -/
lemma structConst_ihx (M : MetricLieAlgebra k L I) (a b c e : I) :
    ∑ d : I, ∑ d' : I,
      (M.structConst a b d * M.invMetric d d' * M.structConst d' c e +
       M.structConst b c d * M.invMetric d d' * M.structConst d' a e +
       M.structConst c a d * M.invMetric d d' * M.structConst d' b e) = 0 := by
  simp only [Finset.sum_add_distrib]
  rw [M.structConst_contract, M.structConst_contract, M.structConst_contract]
  rw [← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add]
  have hjac :
      ⁅⁅M.basis a, M.basis b⁆, M.basis c⁆ +
      ⁅⁅M.basis b, M.basis c⁆, M.basis a⁆ +
      ⁅⁅M.basis c, M.basis a⁆, M.basis b⁆ = 0 := by
    calc ⁅⁅M.basis a, M.basis b⁆, M.basis c⁆ +
          ⁅⁅M.basis b, M.basis c⁆, M.basis a⁆ +
          ⁅⁅M.basis c, M.basis a⁆, M.basis b⁆
        = -(⁅M.basis a, ⁅M.basis b, M.basis c⁆⁆ +
            ⁅M.basis b, ⁅M.basis c, M.basis a⁆⁆ +
            ⁅M.basis c, ⁅M.basis a, M.basis b⁆⁆) := by
          rw [← lie_skew ⁅M.basis a, M.basis b⁆ (M.basis c),
              ← lie_skew ⁅M.basis b, M.basis c⁆ (M.basis a),
              ← lie_skew ⁅M.basis c, M.basis a⁆ (M.basis b)]
          abel
      _ = 0 := by rw [lie_jacobi, neg_zero]
  rw [hjac, map_zero, LinearMap.zero_apply]

/-- Metric-contracted STU commutator identity for any associative Lie representation into $A$. -/
lemma structConst_stu (M : MetricLieAlgebra k L I) (ρ : L →ₗ[k] A)
    (hρ : ∀ x y : L, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) (a b : I) :
    ∑ d : I, ∑ d' : I, (M.structConst a b d * M.invMetric d d') • ρ (M.basis d') =
      ρ (M.basis a) * ρ (M.basis b) - ρ (M.basis b) * ρ (M.basis a) := by
  have h := congrArg ρ (M.completeness ⁅M.basis a, M.basis b⁆)
  simp only [map_sum, map_smul] at h
  rw [hρ] at h
  exact h

/-- Ordered product of operators along a single strand. -/
def strandProd {r : ℕ} (ops : Fin r → A) : A :=
  (List.ofFn ops).prod

/-- Product of strand operator products across all $m$ strands. -/
def allStrandsProd {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (D : JacobiDiagram m) (σ : JacobiHalfEdge D → I) : A :=
  (List.ofFn fun s : Fin m =>
    strandProd fun j : Fin (D.strandLegs s) => R.act s (M.basis (σ (Sum.inr ⟨s, j⟩)))).prod

/-- Scalar factor of a state assignment $\sigma$: product of inverse metrics over edges times
product of structure constants over internal trivalent vertices. -/
def stateScalar {m : ℕ} (M : MetricLieAlgebra k L I) (D : JacobiDiagram m)
    (σ : JacobiHalfEdge D → I) : k :=
  (∏ e : Fin D.numEdges,
    M.invMetric (σ (D.edgeEquiv (e, false))) (σ (D.edgeEquiv (e, true)))) *
  (∏ v : Fin D.numInternal,
    M.structConst (σ (Sum.inl (v, 0))) (σ (Sum.inl (v, 1))) (σ (Sum.inl (v, 2))))

/-- The Lie algebra weight of a uni-trivalent Jacobi diagram $D$ on $m$ strands, valued in $A$. -/
def weight {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (D : JacobiDiagram m) : A :=
  ∑ σ : JacobiHalfEdge D → I, M.stateScalar D σ • M.allStrandsProd R D σ

/-- The quadratic Casimir tensor $\Omega_{ij} = \sum_{a,b} g^{ab} \rho_i(e_a) \rho_j(e_b)$
associated to strands $i, j$. -/
def casimirTensor {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (i j : Fin m) : A :=
  ∑ a : I, ∑ b : I, M.invMetric a b • (R.act i (M.basis a) * R.act j (M.basis b))

lemma weight_empty {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) :
    M.weight R (JacobiDiagram.empty m) = 1 := by
  have : IsEmpty (JacobiHalfEdge (JacobiDiagram.empty m)) := by
    refine ⟨fun h => ?_⟩
    rcases h with ⟨v, _⟩ | ⟨_, j⟩
    · exact Fin.elim0 v
    · exact Fin.elim0 j
  have hsc : ∀ σ, M.stateScalar (JacobiDiagram.empty m) σ = 1 := fun σ => by
    unfold stateScalar
    change (∏ e : Fin 0, _) * (∏ v : Fin 0, _) = 1
    simp
  have hsp : ∀ σ, M.allStrandsProd R (JacobiDiagram.empty m) σ = 1 := fun σ => by
    unfold allStrandsProd strandProd
    change (List.ofFn fun _ : Fin m => (List.ofFn fun _ : Fin 0 => (_ : A)).prod).prod = 1
    simp only [List.ofFn_zero, List.prod_nil]
    have h1 : ∀ n : ℕ, (List.ofFn fun _ : Fin n => (1 : A)).prod = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => simp [List.ofFn_succ]
    exact h1 m
  rw [weight, Fintype.sum_unique]
  rw [hsc, hsp, one_smul]

lemma weight_singleChord {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (i j : Fin m) (hij : i ≠ j) :
    M.weight R (JacobiDiagram.singleChord m i j hij) = M.casimirTensor R i j := by
  have list_ofFn_prod_one : ∀ {n : ℕ} (g : Fin n → A),
      (∀ s, g s = 1) → (List.ofFn g).prod = 1 := by
    intro n
    induction n with
    | zero => intro g _; simp
    | succ n ih =>
      intro g hg
      rw [List.ofFn_succ, List.prod_cons, hg 0, one_mul]
      exact ih (fun s => g s.succ) (fun s => hg s.succ)
  have list_ofFn_prod_single : ∀ {n : ℕ} (g : Fin n → A) (k : Fin n),
      (∀ s, s ≠ k → g s = 1) → (List.ofFn g).prod = g k := by
    intro n
    induction n with
    | zero => intro g k _; exact Fin.elim0 k
    | succ n ih =>
      intro g k hg
      rw [List.ofFn_succ, List.prod_cons]
      cases k using Fin.cases with
      | zero =>
        rw [list_ofFn_prod_one (fun s => g s.succ) (fun s => hg s.succ (Fin.succ_ne_zero s)),
          mul_one]
      | succ k' =>
        rw [hg 0 (Fin.succ_ne_zero k').symm, one_mul]
        exact ih (fun s => g s.succ) k'
          (fun s hs => hg s.succ (fun h => hs (Fin.succ_inj.mp h)))
  have list_ofFn_prod_pair : ∀ {n : ℕ} (g : Fin n → A) (a b : Fin n),
      a ≠ b → (∀ s, s ≠ a → s ≠ b → g s = 1) →
      (List.ofFn g).prod = if a < b then g a * g b else g b * g a := by
    intro n
    induction n with
    | zero => intro g a _ _ _; exact Fin.elim0 a
    | succ n ih =>
      intro g a b hab hg
      rw [List.ofFn_succ, List.prod_cons]
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd rfl hab
        | succ b' =>
          have hlt : (0 : Fin (n + 1)) < b'.succ := Fin.succ_pos b'
          rw [ite_eq_left hlt]
          congr 1
          exact list_ofFn_prod_single (fun s => g s.succ) b'
            (fun s hs => hg s.succ (Fin.succ_ne_zero s) (fun h => hs (Fin.succ_inj.mp h)))
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          have hlt : ¬ (a'.succ < (0 : Fin (n + 1))) := not_lt_of_ge (Fin.zero_le a'.succ)
          rw [ite_eq_right hlt]
          congr 1
          exact list_ofFn_prod_single (fun s => g s.succ) a'
            (fun s hs => hg s.succ (fun h => hs (Fin.succ_inj.mp h)) (Fin.succ_ne_zero s))
        | succ b' =>
          rw [hg 0 (Fin.succ_ne_zero a').symm (Fin.succ_ne_zero b').symm, one_mul]
          rw [ih (fun s => g s.succ) a' b' (fun h => hab (congrArg Fin.succ h))
            (fun s hsa hsb => hg s.succ (fun h => hsa (Fin.succ_inj.mp h))
              (fun h => hsb (Fin.succ_inj.mp h)))]
          simp [Fin.succ_lt_succ_iff]
  have strandProd_zero : ∀ {r : ℕ} (ops : Fin r → A), r = 0 → strandProd ops = 1 := by
    rintro r ops rfl
    simp [strandProd]
  have strandProd_one : ∀ {r : ℕ} (ops : Fin r → A) (x : A),
      r = 1 → (∀ k, ops k = x) → strandProd ops = x := by
    rintro r ops x rfl hx
    simp [strandProd, hx]
  let D := JacobiDiagram.singleChord m i j hij
  let e0 : Fin D.numEdges := ⟨0, by simp [D, JacobiDiagram.singleChord]⟩
  let e : (I × I) ≃ (JacobiHalfEdge D → I) :=
    { toFun := fun p h => if (D.edgeEquiv.symm h).2 then p.2 else p.1
      invFun := fun σ => (σ (D.edgeEquiv (e0, false)), σ (D.edgeEquiv (e0, true)))
      left_inv := fun p => by
        ext <;> simp
      right_inv := fun σ => by
        funext h
        have h1 : (D.edgeEquiv.symm h).1 = e0 := by
          apply Fin.ext
          have hlt : (D.edgeEquiv.symm h).1.val < 1 := (D.edgeEquiv.symm h).1.isLt
          change (D.edgeEquiv.symm h).1.val = 0
          omega
        cases hb : (D.edgeEquiv.symm h).2 with
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          congr 1
          apply D.edgeEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext h1.symm hb.symm
        | true =>
          simp only [hb, ↓reduceIte]
          congr 1
          apply D.edgeEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext h1.symm hb.symm }
  change M.weight R D = M.casimirTensor R i j
  rw [weight, casimirTensor,
    ← Fintype.sum_prod_type (fun p : I × I =>
      M.invMetric p.1 p.2 • (R.act i (M.basis p.1) * R.act j (M.basis p.2)))]
  symm
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  have hscalar : M.stateScalar D (e p) = M.invMetric p.1 p.2 := by
    rw [stateScalar]
    have hprod1 : (∏ x : Fin D.numEdges,
        M.invMetric (e p (D.edgeEquiv (x, false))) (e p (D.edgeEquiv (x, true)))) =
        M.invMetric p.1 p.2 := by
      have hterm : ∀ x : Fin D.numEdges,
          M.invMetric (e p (D.edgeEquiv (x, false))) (e p (D.edgeEquiv (x, true))) =
          M.invMetric p.1 p.2 := by
        intro x
        simp [e]
      simp_rw [hterm]
      change (∏ _x : Fin 1, M.invMetric p.1 p.2) = M.invMetric p.1 p.2
      simp
    have hprod2 : (∏ v : Fin D.numInternal,
        M.structConst (e p (Sum.inl (v, 0))) (e p (Sum.inl (v, 1)))
          (e p (Sum.inl (v, 2)))) = 1 := by
      change (∏ _v : Fin 0, _) = 1
      simp
    rw [hprod1, hprod2, mul_one]
  have hprod : M.allStrandsProd R D (e p) =
      R.act i (M.basis p.1) * R.act j (M.basis p.2) := by
    rw [allStrandsProd]
    rw [list_ofFn_prod_pair _ i j hij]
    · have hi : strandProd (fun k : Fin (D.strandLegs i) =>
          R.act i (M.basis (e p (Sum.inr ⟨i, k⟩)))) = R.act i (M.basis p.1) := by
        have hlegs : D.strandLegs i = 1 := by
          simp [D, JacobiDiagram.singleChord]
        refine strandProd_one _ _ hlegs (fun k => ?_)
        have hk0 : k = ⟨0, by rw [hlegs]; omega⟩ := by
          apply Fin.ext
          have : k.val < 1 := by simpa [hlegs] using k.isLt
          simp only
          omega
        have hk : (Sum.inr ⟨i, k⟩ : JacobiHalfEdge D) = D.edgeEquiv (e0, false) := by
          subst hk0
          rfl
        rw [hk]
        simp [e]
      have hj : strandProd (fun k : Fin (D.strandLegs j) =>
          R.act j (M.basis (e p (Sum.inr ⟨j, k⟩)))) = R.act j (M.basis p.2) := by
        have hlegs : D.strandLegs j = 1 := by
          simp [D, JacobiDiagram.singleChord]
        refine strandProd_one _ _ hlegs (fun k => ?_)
        have hk0 : k = ⟨0, by rw [hlegs]; omega⟩ := by
          apply Fin.ext
          have : k.val < 1 := by simpa [hlegs] using k.isLt
          simp only
          omega
        have hk : (Sum.inr ⟨j, k⟩ : JacobiHalfEdge D) = D.edgeEquiv (e0, true) := by
          subst hk0
          rfl
        rw [hk]
        simp [e]
      rw [hi, hj]
      split_ifs
      · rfl
      · exact (R.commute i j hij _ _).symm
    · intro s hsi hsj
      refine strandProd_zero _ ?_
      simp [D, JacobiDiagram.singleChord, hsi, hsj]
  rw [hscalar, hprod]

lemma weight_isolatedChord {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (i : Fin m) :
    M.weight R (JacobiDiagram.isolatedChord m i) = M.casimirTensor R i i := by
  classical
  set D := JacobiDiagram.isolatedChord m i
  have hlen_i : D.strandLegs i = 2 := by simp [D, JacobiDiagram.isolatedChord]
  let h0 : JacobiHalfEdge D := Sum.inr ⟨i, ⟨0, by omega⟩⟩
  let h1 : JacobiHalfEdge D := Sum.inr ⟨i, ⟨1, by omega⟩⟩
  have h01 : h0 ≠ h1 := by
    intro h
    have := congrArg
      (fun x : JacobiHalfEdge D => match x with | Sum.inr ⟨_, j⟩ => j.val | Sum.inl _ => 2) h
    simp [h0, h1] at this
  have hmem : ∀ x : JacobiHalfEdge D, x = h0 ∨ x = h1 := by
    intro x
    rcases x with ⟨v, _⟩ | ⟨s, j⟩
    · exact Fin.elim0 v
    · by_cases hs : s = i
      · subst hs
        have hj : j.val = 0 ∨ j.val = 1 := by
          have := j.isLt
          omega
        rcases hj with hj0 | hj1
        · left
          congr 1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hj0))
        · right
          congr 1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hj1))
      · exfalso
        have := j.isLt
        simp only [D, JacobiDiagram.isolatedChord, hs, ↓reduceIte] at this
        omega
  have hscalar : ∀ σ : JacobiHalfEdge D → I,
      M.stateScalar D σ = M.invMetric (σ h0) (σ h1) := by
    intro σ
    unfold stateScalar
    have hprodI : (∏ v : Fin D.numInternal,
        M.structConst (σ (Sum.inl (v, 0))) (σ (Sum.inl (v, 1))) (σ (Sum.inl (v, 2)))) = 1 := by
      apply Finset.prod_eq_one
      intro v _
      exact Fin.elim0 v
    rw [hprodI, mul_one]
    have hnumE : D.numEdges = 1 := by simp [D, JacobiDiagram.isolatedChord]
    let e0 : Fin D.numEdges := ⟨0, by omega⟩
    have hprodE : (∏ e : Fin D.numEdges,
        M.invMetric (σ (D.edgeEquiv (e, false))) (σ (D.edgeEquiv (e, true)))) =
        M.invMetric (σ (D.edgeEquiv (e0, false))) (σ (D.edgeEquiv (e0, true))) := by
      have huniv : (Finset.univ : Finset (Fin D.numEdges)) = {e0} := by
        ext e
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext
        have := e.isLt
        dsimp [e0]
        omega
      rw [huniv, Finset.prod_singleton]
    rw [hprodE]
    have hne : D.edgeEquiv (e0, false) ≠ D.edgeEquiv (e0, true) := by
      intro h
      have := D.edgeEquiv.injective h
      simp at this
    rcases hmem (D.edgeEquiv (e0, false)) with hf | hf <;>
    rcases hmem (D.edgeEquiv (e0, true)) with ht | ht
    · exact absurd (hf.trans ht.symm) hne
    · rw [hf, ht]
    · rw [hf, ht, M.invMetric_symm]
    · exact absurd (hf.trans ht.symm) hne
  have hprod : ∀ (f : Fin m → A), (∀ s, s ≠ i → f s = 1) → (List.ofFn f).prod = f i := by
    intro f hf
    have hlist : ∀ (l : List A) (k : ℕ) (hk : k < l.length),
        (∀ j (hj : j < l.length), j ≠ k → l[j] = 1) → l.prod = l[k] := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a t ih =>
        intro k hk h
        cases k with
        | zero =>
          simp only [List.prod_cons, List.getElem_cons_zero]
          have ht : t.prod = 1 := List.prod_eq_one (by
            intro x hx
            rw [List.mem_iff_getElem] at hx
            rcases hx with ⟨j, hj, rfl⟩
            exact h (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j))
          rw [ht, mul_one]
        | succ k' =>
          simp only [List.prod_cons, List.getElem_cons_succ]
          have ha : a = 1 := h 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero k').symm
          rw [ha, one_mul]
          exact ih k' (Nat.lt_of_succ_lt_succ hk) (fun j hj hne =>
            h (j + 1) (Nat.succ_lt_succ hj) (fun h' => hne (Nat.succ.inj h')))
    have := hlist (List.ofFn f) i.val (by simp) (by
      intro j hj hne
      simp only [List.getElem_ofFn]
      exact hf ⟨j, by simpa using hj⟩ (fun h => hne (congrArg Fin.val h)))
    simpa using this
  have hstrands : ∀ σ : JacobiHalfEdge D → I,
      M.allStrandsProd R D σ = R.act i (M.basis (σ h0)) * R.act i (M.basis (σ h1)) := by
    intro σ
    unfold allStrandsProd
    rw [hprod (fun s : Fin m =>
      strandProd fun j : Fin (D.strandLegs s) => R.act s (M.basis (σ (Sum.inr ⟨s, j⟩))))]
    · unfold strandProd
      have hlist : (List.ofFn fun j : Fin (D.strandLegs i) =>
          R.act i (M.basis (σ (Sum.inr ⟨i, j⟩)))) =
          [R.act i (M.basis (σ h0)), R.act i (M.basis (σ h1))] := by
        apply List.ext_getElem
        · simp [hlen_i]
        · intro n hn1 _
          simp only [List.length_ofFn, hlen_i] at hn1
          interval_cases n
          · simp [h0]
          · simp [h1]
      rw [hlist]
      simp
    · intro s hs
      unfold strandProd
      have hlen : D.strandLegs s = 0 := by simp [D, JacobiDiagram.isolatedChord, hs]
      have hlist : (List.ofFn fun j : Fin (D.strandLegs s) =>
          R.act s (M.basis (σ (Sum.inr ⟨s, j⟩)))) = [] := by
        apply List.ext_getElem <;> simp [hlen]
      rw [hlist, List.prod_nil]
  let e : (JacobiHalfEdge D → I) ≃ (I × I) :=
    { toFun := fun σ => (σ h0, σ h1)
      invFun := fun p x => if x = h0 then p.1 else p.2
      left_inv := fun σ => by
        funext x
        rcases hmem x with rfl | rfl
        · simp
        · simp [h01.symm]
      right_inv := fun ⟨a, b⟩ => by
        simp [h01.symm] }
  unfold weight casimirTensor
  simp_rw [hscalar, hstrands]
  rw [Fintype.sum_equiv e _ (fun p : I × I =>
    M.invMetric p.1 p.2 • (R.act i (M.basis p.1) * R.act i (M.basis p.2)))]
  · exact Fintype.sum_prod_type _
  · intro σ
    rfl

/-- Lie algebra weight systems satisfy the AS (antisymmetry) relation. -/
theorem weight_as {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (D : JacobiDiagram m) (v : Fin D.numInternal) :
    M.weight R (D.swapInternal v) = - M.weight R D := by
  let sw : JacobiHalfEdge D ≃ JacobiHalfEdge D :=
    Equiv.swap (Sum.inl (v, (0 : Fin 3))) (Sum.inl (v, (1 : Fin 3)))
  unfold weight
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.arrowCongr sw (Equiv.refl I)) _ _ fun σ => ?_
  have hprod : M.allStrandsProd R (D.swapInternal v) σ =
      M.allStrandsProd R D (Equiv.arrowCongr sw (Equiv.refl I) σ) := by
    unfold allStrandsProd strandProd
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext s
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    have hne0 : (Sum.inr ⟨s, j⟩ : JacobiHalfEdge D) ≠ Sum.inl (v, 0) := by simp
    have hne1 : (Sum.inr ⟨s, j⟩ : JacobiHalfEdge D) ≠ Sum.inl (v, 1) := by simp
    simp [sw, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    rfl
  have hedge : (∏ e : Fin D.numEdges,
      M.invMetric (σ ((D.swapInternal v).edgeEquiv (e, false)))
        (σ ((D.swapInternal v).edgeEquiv (e, true)))) =
      ∏ e : Fin D.numEdges,
        M.invMetric (Equiv.arrowCongr sw (Equiv.refl I) σ (D.edgeEquiv (e, false)))
          (Equiv.arrowCongr sw (Equiv.refl I) σ (D.edgeEquiv (e, true))) := by
    apply Finset.prod_congr rfl
    intro e _
    simp only [JacobiDiagram.swapInternal, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.refl_apply]
    rfl
  have hvert : (∏ w : Fin D.numInternal,
      M.structConst (σ (Sum.inl (w, 0))) (σ (Sum.inl (w, 1))) (σ (Sum.inl (w, 2)))) =
      - ∏ w : Fin D.numInternal,
        M.structConst (Equiv.arrowCongr sw (Equiv.refl I) σ (Sum.inl (w, 0)))
          (Equiv.arrowCongr sw (Equiv.refl I) σ (Sum.inl (w, 1)))
          (Equiv.arrowCongr sw (Equiv.refl I) σ (Sum.inl (w, 2))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have hv0 : sw (Sum.inl (v, (0 : Fin 3))) = Sum.inl (v, 1) := Equiv.swap_apply_left _ _
    have hv1 : sw (Sum.inl (v, (1 : Fin 3))) = Sum.inl (v, 0) := Equiv.swap_apply_right _ _
    have hv2 : sw (Sum.inl (v, (2 : Fin 3))) = Sum.inl (v, 2) := by
      apply Equiv.swap_apply_of_ne_of_ne <;> simp
    have herase : (∏ w ∈ Finset.univ.erase v,
        M.structConst (σ (Sum.inl (w, 0))) (σ (Sum.inl (w, 1))) (σ (Sum.inl (w, 2)))) =
        ∏ w ∈ Finset.univ.erase v,
          M.structConst (Equiv.arrowCongr sw (Equiv.refl I) σ (Sum.inl (w, 0)))
            (Equiv.arrowCongr sw (Equiv.refl I) σ (Sum.inl (w, 1)))
            (Equiv.arrowCongr sw (Equiv.refl I) σ (Sum.inl (w, 2))) := by
      apply Finset.prod_congr rfl
      intro w hw
      have hne : w ≠ v := Finset.ne_of_mem_erase hw
      have h0 : sw (Sum.inl (w, (0 : Fin 3))) = Sum.inl (w, 0) := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [hne]
      have h1 : sw (Sum.inl (w, (1 : Fin 3))) = Sum.inl (w, 1) := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [hne]
      have h2 : sw (Sum.inl (w, (2 : Fin 3))) = Sum.inl (w, 2) := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [hne]
      simp [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_swap, sw, h0, h1, h2]
    rw [herase]
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      show sw.symm = sw from Equiv.symm_swap _ _, hv0, hv1, hv2]
    rw [M.structConst_skew (σ (Sum.inl (v, 0))) (σ (Sum.inl (v, 1))) (σ (Sum.inl (v, 2))),
      neg_mul, neg_neg]
  have hscalar : M.stateScalar (D.swapInternal v) σ =
      - M.stateScalar D (Equiv.arrowCongr sw (Equiv.refl I) σ) := by
    unfold stateScalar
    change (∏ e : Fin D.numEdges,
        M.invMetric (σ ((D.swapInternal v).edgeEquiv (e, false)))
          (σ ((D.swapInternal v).edgeEquiv (e, true)))) *
      (∏ w : Fin D.numInternal,
        M.structConst (σ (Sum.inl (w, 0))) (σ (Sum.inl (w, 1))) (σ (Sum.inl (w, 2)))) = _
    rw [hedge, hvert, mul_neg]
  rw [hscalar, hprod, neg_smul]

/-- Lie algebra weight systems satisfy the IHX (Jacobi) relation. -/
theorem weight_ihx {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (D : JacobiDiagram m) (u v : Fin D.numInternal) (e : Fin D.numEdges)
    (h : D.HasInternalEdge u v e) :
    M.weight R D + M.weight R (D.cycleIHX u v) +
      M.weight R ((D.cycleIHX u v).cycleIHX u v) = 0 := by
  rcases h with ⟨huv, he0, he1⟩
  let p₀ : JacobiHalfEdge D := Sum.inl (u, 0)
  let p₁ : JacobiHalfEdge D := Sum.inl (u, 1)
  let p₂ : JacobiHalfEdge D := Sum.inl (u, 2)
  let q₀ : JacobiHalfEdge D := Sum.inl (v, 0)
  let q₁ : JacobiHalfEdge D := Sum.inl (v, 1)
  let q₂ : JacobiHalfEdge D := Sum.inl (v, 2)
  have hne : ∀ {x y : Fin D.numInternal} {i j : Fin 3},
      x ≠ y ∨ i ≠ j → (Sum.inl (x, i) : JacobiHalfEdge D) ≠ Sum.inl (y, j) := by
    intro x y i j hij hEq
    have hpair := Sum.inl.inj hEq
    rcases hij with hxy | hij
    · exact hxy (congrArg Prod.fst hpair)
    · exact hij (congrArg Prod.snd hpair)
  have hp₀p₁ : p₀ ≠ p₁ := hne (Or.inr (by decide))
  have hp₀p₂ : p₀ ≠ p₂ := hne (Or.inr (by decide))
  have hp₁p₂ : p₁ ≠ p₂ := hne (Or.inr (by decide))
  have hq₀q₁ : q₀ ≠ q₁ := hne (Or.inr (by decide))
  have hq₀q₂ : q₀ ≠ q₂ := hne (Or.inr (by decide))
  have hp₀q₀ : p₀ ≠ q₀ := hne (Or.inl huv)
  have hp₀q₁ : p₀ ≠ q₁ := hne (Or.inl huv)
  have hp₁q₀ : p₁ ≠ q₀ := hne (Or.inl huv)
  have hp₁q₁ : p₁ ≠ q₁ := hne (Or.inl huv)
  have hp₂q₀ : p₂ ≠ q₀ := hne (Or.inl huv)
  have hp₂q₁ : p₂ ≠ q₁ := hne (Or.inl huv)
  have hp₂q₂ : p₂ ≠ q₂ := hne (Or.inl huv)
  let π : Equiv.Perm (JacobiHalfEdge D) := D.ihxPerm u v
  have hπ_def : ∀ x, π x = Equiv.swap p₁ q₁ (Equiv.swap p₀ p₁ x) := fun _ => rfl
  have hπp₀ : π p₀ = q₁ := by
    rw [hπ_def, Equiv.swap_apply_left, Equiv.swap_apply_left]
  have hπp₁ : π p₁ = p₀ := by
    rw [hπ_def, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp₀p₁ hp₀q₁]
  have hπq₁ : π q₁ = p₁ := by
    rw [hπ_def, Equiv.swap_apply_of_ne_of_ne hp₀q₁.symm hp₁q₁.symm, Equiv.swap_apply_right]
  have hπ_other : ∀ x : JacobiHalfEdge D, x ≠ p₀ → x ≠ p₁ → x ≠ q₁ → π x = x := by
    intro x hx0 hx1 hxq
    rw [hπ_def, Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx1 hxq]
  have hπ_symm_p₀ : π.symm p₀ = p₁ := (Equiv.symm_apply_eq π).mpr hπp₁.symm
  have hπ_symm_p₁ : π.symm p₁ = q₁ := (Equiv.symm_apply_eq π).mpr hπq₁.symm
  have hπ_symm_q₁ : π.symm q₁ = p₀ := (Equiv.symm_apply_eq π).mpr hπp₀.symm
  have hπ_symm_other : ∀ x : JacobiHalfEdge D, x ≠ p₀ → x ≠ p₁ → x ≠ q₁ → π.symm x = x := by
    intro x hx0 hx1 hxq
    exact (Equiv.symm_apply_eq π).mpr (hπ_other x hx0 hx1 hxq).symm
  have hπ3 : ∀ x : JacobiHalfEdge D, π (π (π x)) = x := by
    intro x
    by_cases hx0 : x = p₀
    · subst hx0; rw [hπp₀, hπq₁, hπp₁]
    · by_cases hx1 : x = p₁
      · subst hx1; rw [hπp₁, hπp₀, hπq₁]
      · by_cases hxq : x = q₁
        · subst hxq; rw [hπq₁, hπp₁, hπp₀]
        · rw [hπ_other x hx0 hx1 hxq, hπ_other x hx0 hx1 hxq, hπ_other x hx0 hx1 hxq]
  let D₁ := D.cycleIHX u v
  let D₂ := D₁.cycleIHX u v
  have hW1 : M.weight R D₁ =
      ∑ τ : JacobiHalfEdge D → I, M.stateScalar D₁ (τ ∘ π.symm) • M.allStrandsProd R D τ := by
    unfold MetricLieAlgebra.weight
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl I)) _ _ (fun τ => ?_)
    have hcomp : (Equiv.arrowCongr π (Equiv.refl I)) τ = τ ∘ π.symm := rfl
    rw [hcomp]
    apply congrArg (M.stateScalar D₁ (τ ∘ π.symm) • ·)
    unfold MetricLieAlgebra.allStrandsProd MetricLieAlgebra.strandProd
    apply congrArg List.prod
    refine List.ofFn_inj.mpr ?_
    funext s
    apply congrArg List.prod
    refine List.ofFn_inj.mpr ?_
    funext j
    have hfix : π.symm (Sum.inr ⟨s, j⟩) = Sum.inr ⟨s, j⟩ :=
      hπ_symm_other _ (by simp [p₀]) (by simp [p₁]) (by simp [q₁])
    change R.act s (M.basis (τ (Sum.inr ⟨s, j⟩))) =
      R.act s (M.basis (τ (π.symm (Sum.inr ⟨s, j⟩))))
    rw [hfix]
  have hW2 : M.weight R D₂ =
      ∑ τ : JacobiHalfEdge D → I, M.stateScalar D₂ (τ ∘ π) • M.allStrandsProd R D τ := by
    unfold MetricLieAlgebra.weight
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl I)) _ _ (fun τ => ?_)
    have hcomp : (Equiv.arrowCongr π.symm (Equiv.refl I)) τ = τ ∘ π := rfl
    rw [hcomp]
    apply congrArg (M.stateScalar D₂ (τ ∘ π) • ·)
    unfold MetricLieAlgebra.allStrandsProd MetricLieAlgebra.strandProd
    apply congrArg List.prod
    refine List.ofFn_inj.mpr ?_
    funext s
    apply congrArg List.prod
    refine List.ofFn_inj.mpr ?_
    funext j
    have hfix : π (Sum.inr ⟨s, j⟩) = Sum.inr ⟨s, j⟩ :=
      hπ_other _ (by simp [p₀]) (by simp [p₁]) (by simp [q₁])
    change R.act s (M.basis (τ (Sum.inr ⟨s, j⟩))) =
      R.act s (M.basis (τ (π (Sum.inr ⟨s, j⟩))))
    rw [hfix]
  change M.weight R D + M.weight R D₁ + M.weight R D₂ = 0
  rw [hW1, hW2]
  unfold MetricLieAlgebra.weight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcombine : ∀ τ : JacobiHalfEdge D → I,
      M.stateScalar D τ • M.allStrandsProd R D τ +
        M.stateScalar D₁ (τ ∘ π.symm) • M.allStrandsProd R D τ +
        M.stateScalar D₂ (τ ∘ π) • M.allStrandsProd R D τ =
      (M.structConst (τ p₀) (τ p₁) (τ p₂) * M.invMetric (τ p₂) (τ q₀) *
          M.structConst (τ q₀) (τ q₁) (τ q₂) +
        M.structConst (τ p₁) (τ q₁) (τ p₂) * M.invMetric (τ p₂) (τ q₀) *
          M.structConst (τ q₀) (τ p₀) (τ q₂) +
        M.structConst (τ q₁) (τ p₀) (τ p₂) * M.invMetric (τ p₂) (τ q₀) *
          M.structConst (τ q₀) (τ p₁) (τ q₂)) •
      (((∏ e' ∈ Finset.univ.erase e,
          M.invMetric (τ (D.edgeEquiv (e', false))) (τ (D.edgeEquiv (e', true)))) *
        (∏ w ∈ (Finset.univ.erase u).erase v,
          M.structConst (τ (Sum.inl (w, 0))) (τ (Sum.inl (w, 1))) (τ (Sum.inl (w, 2))))) •
        M.allStrandsProd R D τ) := by
    intro τ
    rw [← add_smul, ← add_smul, smul_smul]
    congr 1
    let edgeRest := ∏ e' ∈ Finset.univ.erase e,
      M.invMetric (τ (D.edgeEquiv (e', false))) (τ (D.edgeEquiv (e', true)))
    let vertRest := ∏ w ∈ (Finset.univ.erase u).erase v,
      M.structConst (τ (Sum.inl (w, 0))) (τ (Sum.inl (w, 1))) (τ (Sum.inl (w, 2)))
    have hEdge0 :
        (∏ e' : Fin D.numEdges,
          M.invMetric (τ (D.edgeEquiv (e', false))) (τ (D.edgeEquiv (e', true)))) =
        M.invMetric (τ p₂) (τ q₀) * edgeRest := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), he0, he1]
    have hEdge1 :
        (∏ e' : Fin D.numEdges,
          M.invMetric ((τ ∘ π.symm) (D₁.edgeEquiv (e', false)))
            ((τ ∘ π.symm) (D₁.edgeEquiv (e', true)))) =
        M.invMetric (τ p₂) (τ q₀) * edgeRest := by
      rw [← hEdge0]
      refine Finset.prod_congr rfl (fun e' _ => ?_)
      change M.invMetric (τ (π.symm (π (D.edgeEquiv (e', false)))))
          (τ (π.symm (π (D.edgeEquiv (e', true))))) =
        M.invMetric (τ (D.edgeEquiv (e', false))) (τ (D.edgeEquiv (e', true)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hEdge2 :
        (∏ e' : Fin D.numEdges,
          M.invMetric ((τ ∘ π) (D₂.edgeEquiv (e', false)))
            ((τ ∘ π) (D₂.edgeEquiv (e', true)))) =
        M.invMetric (τ p₂) (τ q₀) * edgeRest := by
      rw [← hEdge0]
      refine Finset.prod_congr rfl (fun e' _ => ?_)
      change M.invMetric (τ (π (π (π (D.edgeEquiv (e', false))))))
          (τ (π (π (π (D.edgeEquiv (e', true)))))) =
        M.invMetric (τ (D.edgeEquiv (e', false))) (τ (D.edgeEquiv (e', true)))
      rw [hπ3, hπ3]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hVert0 :
        (∏ w : Fin D.numInternal,
          M.structConst (τ (Sum.inl (w, 0))) (τ (Sum.inl (w, 1))) (τ (Sum.inl (w, 2)))) =
        M.structConst (τ p₀) (τ p₁) (τ p₂) * (M.structConst (τ q₀) (τ q₁) (τ q₂) * vertRest) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
    have hVert1 :
        (∏ w : Fin D.numInternal,
          M.structConst ((τ ∘ π.symm) (Sum.inl (w, 0))) ((τ ∘ π.symm) (Sum.inl (w, 1)))
            ((τ ∘ π.symm) (Sum.inl (w, 2)))) =
        M.structConst (τ p₁) (τ q₁) (τ p₂) * (M.structConst (τ q₀) (τ p₀) (τ q₂) * vertRest) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
      have hrest :
          (∏ w ∈ (Finset.univ.erase u).erase v,
            M.structConst ((τ ∘ π.symm) (Sum.inl (w, 0))) ((τ ∘ π.symm) (Sum.inl (w, 1)))
              ((τ ∘ π.symm) (Sum.inl (w, 2)))) = vertRest := by
        refine Finset.prod_congr rfl (fun w hw => ?_)
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have h0 := hπ_symm_other (Sum.inl (w,
            0)) (hne (Or.inl hwu)) (hne (Or.inl hwu)) (hne (Or.inl hwv))
        have h1 := hπ_symm_other (Sum.inl (w,
            1)) (hne (Or.inl hwu)) (hne (Or.inl hwu)) (hne (Or.inl hwv))
        have h2 := hπ_symm_other (Sum.inl (w,
            2)) (hne (Or.inl hwu)) (hne (Or.inl hwu)) (hne (Or.inl hwv))
        simp only [Function.comp_apply, h0, h1, h2]
      have hp2fix := hπ_symm_other p₂ hp₀p₂.symm hp₁p₂.symm hp₂q₁
      have hq0fix := hπ_symm_other q₀ hp₀q₀.symm hp₁q₀.symm hq₀q₁
      have hq2fix := hπ_symm_other q₂
        (hne (Or.inl huv.symm)) (hne (Or.inl huv.symm)) (hne (Or.inr (by decide)))
      rw [hrest]
      change M.structConst (τ (π.symm p₀)) (τ (π.symm p₁)) (τ (π.symm p₂)) *
          (M.structConst (τ (π.symm q₀)) (τ (π.symm q₁)) (τ (π.symm q₂)) * vertRest) = _
      rw [hπ_symm_p₀, hπ_symm_p₁, hp2fix, hq0fix, hπ_symm_q₁, hq2fix]
    have hVert2 :
        (∏ w : Fin D.numInternal,
          M.structConst ((τ ∘ π) (Sum.inl (w, 0))) ((τ ∘ π) (Sum.inl (w, 1)))
            ((τ ∘ π) (Sum.inl (w, 2)))) =
        M.structConst (τ q₁) (τ p₀) (τ p₂) * (M.structConst (τ q₀) (τ p₁) (τ q₂) * vertRest) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
      have hrest :
          (∏ w ∈ (Finset.univ.erase u).erase v,
            M.structConst ((τ ∘ π) (Sum.inl (w, 0))) ((τ ∘ π) (Sum.inl (w, 1)))
              ((τ ∘ π) (Sum.inl (w, 2)))) = vertRest := by
        refine Finset.prod_congr rfl (fun w hw => ?_)
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have h0 := hπ_other (Sum.inl (w,
            0)) (hne (Or.inl hwu)) (hne (Or.inl hwu)) (hne (Or.inl hwv))
        have h1 := hπ_other (Sum.inl (w,
            1)) (hne (Or.inl hwu)) (hne (Or.inl hwu)) (hne (Or.inl hwv))
        have h2 := hπ_other (Sum.inl (w,
            2)) (hne (Or.inl hwu)) (hne (Or.inl hwu)) (hne (Or.inl hwv))
        simp only [Function.comp_apply, h0, h1, h2]
      have hp2fix := hπ_other p₂ hp₀p₂.symm hp₁p₂.symm hp₂q₁
      have hq0fix := hπ_other q₀ hp₀q₀.symm hp₁q₀.symm hq₀q₁
      have hq2fix := hπ_other q₂
        (hne (Or.inl huv.symm)) (hne (Or.inl huv.symm)) (hne (Or.inr (by decide)))
      rw [hrest]
      change M.structConst (τ (π p₀)) (τ (π p₁)) (τ (π p₂)) *
          (M.structConst (τ (π q₀)) (τ (π q₁)) (τ (π q₂)) * vertRest) = _
      rw [hπp₀, hπp₁, hp2fix, hq0fix, hπq₁, hq2fix]
    unfold MetricLieAlgebra.stateScalar
    change (∏ e' : Fin D.numEdges,
        M.invMetric (τ (D.edgeEquiv (e', false))) (τ (D.edgeEquiv (e', true)))) *
      (∏ w : Fin D.numInternal,
        M.structConst (τ (Sum.inl (w, 0))) (τ (Sum.inl (w, 1))) (τ (Sum.inl (w, 2)))) +
      (∏ e' : Fin D.numEdges,
        M.invMetric ((τ ∘ π.symm) (D₁.edgeEquiv (e', false)))
          ((τ ∘ π.symm) (D₁.edgeEquiv (e', true)))) *
      (∏ w : Fin D.numInternal,
        M.structConst ((τ ∘ π.symm) (Sum.inl (w, 0))) ((τ ∘ π.symm) (Sum.inl (w, 1)))
          ((τ ∘ π.symm) (Sum.inl (w, 2)))) +
      (∏ e' : Fin D.numEdges,
        M.invMetric ((τ ∘ π) (D₂.edgeEquiv (e', false)))
          ((τ ∘ π) (D₂.edgeEquiv (e', true)))) *
      (∏ w : Fin D.numInternal,
        M.structConst ((τ ∘ π) (Sum.inl (w, 0))) ((τ ∘ π) (Sum.inl (w, 1)))
          ((τ ∘ π) (Sum.inl (w, 2)))) = _
    rw [hEdge0, hEdge1, hEdge2, hVert0, hVert1, hVert2]
    ring
  simp_rw [hcombine]
  let Rest := {x : JacobiHalfEdge D // x ≠ p₂ ∧ x ≠ q₀}
  let eSplit : ((Rest → I) × (I × I)) ≃ (JacobiHalfEdge D → I) :=
    { toFun := fun ⟨τ₀, d, d'⟩ x =>
        if hx1 : x = p₂ then d else if hx2 : x = q₀ then d' else τ₀ ⟨x, hx1, hx2⟩
      invFun := fun τ => (fun x => τ x.1, τ p₂, τ q₀)
      left_inv := fun ⟨τ₀, d, d'⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨x, hx1, hx2⟩
          simp [hx1, hx2]
        · simp
        · simp [hp₂q₀.symm]
      right_inv := fun τ => by
        funext x
        by_cases hx1 : x = p₂
        · subst hx1; simp
        · by_cases hx2 : x = q₀
          · subst hx2; simp [hx1]
          · simp [hx1, hx2] }
  rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro τ₀ _
  rw [Fintype.sum_prod_type]
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let τref : JacobiHalfEdge D → I := eSplit (τ₀, i₀, i₀)
    have hsame : ∀ (d d' : I) (x : JacobiHalfEdge D), x ≠ p₂ → x ≠ q₀ →
        eSplit (τ₀, d, d') x = τref x := by
      intro d d' x hx1 hx2
      simp [τref, eSplit, hx1, hx2]
    have hinner : ∀ d d' : I,
        (M.structConst (eSplit (τ₀, d, d') p₀) (eSplit (τ₀, d, d') p₁) (eSplit (τ₀, d, d') p₂) *
            M.invMetric (eSplit (τ₀, d, d') p₂) (eSplit (τ₀, d, d') q₀) *
            M.structConst (eSplit (τ₀, d, d') q₀) (eSplit (τ₀, d, d') q₁) (eSplit (τ₀, d, d') q₂) +
          M.structConst (eSplit (τ₀, d, d') p₁) (eSplit (τ₀, d, d') q₁) (eSplit (τ₀, d, d') p₂) *
            M.invMetric (eSplit (τ₀, d, d') p₂) (eSplit (τ₀, d, d') q₀) *
            M.structConst (eSplit (τ₀, d, d') q₀) (eSplit (τ₀, d, d') p₀) (eSplit (τ₀, d, d') q₂) +
          M.structConst (eSplit (τ₀, d, d') q₁) (eSplit (τ₀, d, d') p₀) (eSplit (τ₀, d, d') p₂) *
            M.invMetric (eSplit (τ₀, d, d') p₂) (eSplit (τ₀, d, d') q₀) *
            M.structConst (eSplit (τ₀, d, d') q₀) (eSplit (τ₀, d, d') p₁) (eSplit (τ₀, d, d') q₂)) •
        (((∏ e' ∈ Finset.univ.erase e,
            M.invMetric (eSplit (τ₀, d, d') (D.edgeEquiv (e', false)))
              (eSplit (τ₀, d, d') (D.edgeEquiv (e', true)))) *
          (∏ w ∈ (Finset.univ.erase u).erase v,
            M.structConst (eSplit (τ₀, d, d') (Sum.inl (w, 0)))
              (eSplit (τ₀, d, d') (Sum.inl (w, 1)))
              (eSplit (τ₀, d, d') (Sum.inl (w, 2))))) •
          M.allStrandsProd R D (eSplit (τ₀, d, d'))) =
        (M.structConst (τref p₀) (τref p₁) d * M.invMetric d d' *
            M.structConst d' (τref q₁) (τref q₂) +
          M.structConst (τref p₁) (τref q₁) d * M.invMetric d d' *
            M.structConst d' (τref p₀) (τref q₂) +
          M.structConst (τref q₁) (τref p₀) d * M.invMetric d d' *
            M.structConst d' (τref p₁) (τref q₂)) •
        (((∏ e' ∈ Finset.univ.erase e,
            M.invMetric (τref (D.edgeEquiv (e', false))) (τref (D.edgeEquiv (e', true)))) *
          (∏ w ∈ (Finset.univ.erase u).erase v,
            M.structConst (τref (Sum.inl (w, 0))) (τref (Sum.inl (w, 1)))
              (τref (Sum.inl (w, 2))))) •
          M.allStrandsProd R D τref) := by
      intro d d'
      have hp0 := hsame d d' p₀ hp₀p₂ hp₀q₀
      have hp1 := hsame d d' p₁ hp₁p₂ hp₁q₀
      have hq1 := hsame d d' q₁ hp₂q₁.symm hq₀q₁.symm
      have hq2 := hsame d d' q₂ hp₂q₂.symm hq₀q₂.symm
      have hp2 : eSplit (τ₀, d, d') p₂ = d := by simp [eSplit]
      have hq0 : eSplit (τ₀, d, d') q₀ = d' := by simp [eSplit, hp₂q₀.symm]
      have hE :
          (∏ e' ∈ Finset.univ.erase e,
            M.invMetric (eSplit (τ₀, d, d') (D.edgeEquiv (e', false)))
              (eSplit (τ₀, d, d') (D.edgeEquiv (e', true)))) =
          ∏ e' ∈ Finset.univ.erase e,
            M.invMetric (τref (D.edgeEquiv (e', false))) (τref (D.edgeEquiv (e', true))) := by
        refine Finset.prod_congr rfl (fun e' he' => ?_)
        have he'_ne : e' ≠ e := (Finset.mem_erase.mp he').1
        have hf1 : D.edgeEquiv (e', false) ≠ p₂ := fun hEq =>
          he'_ne (congrArg Prod.fst (D.edgeEquiv.injective (hEq.trans he0.symm)))
        have hf2 : D.edgeEquiv (e', false) ≠ q₀ := fun hEq =>
          he'_ne (congrArg Prod.fst (D.edgeEquiv.injective (hEq.trans he1.symm)))
        have ht1 : D.edgeEquiv (e', true) ≠ p₂ := fun hEq =>
          he'_ne (congrArg Prod.fst (D.edgeEquiv.injective (hEq.trans he0.symm)))
        have ht2 : D.edgeEquiv (e', true) ≠ q₀ := fun hEq =>
          he'_ne (congrArg Prod.fst (D.edgeEquiv.injective (hEq.trans he1.symm)))
        rw [hsame d d' _ hf1 hf2, hsame d d' _ ht1 ht2]
      have hV :
          (∏ w ∈ (Finset.univ.erase u).erase v,
            M.structConst (eSplit (τ₀, d, d') (Sum.inl (w, 0)))
              (eSplit (τ₀, d, d') (Sum.inl (w, 1)))
              (eSplit (τ₀, d, d') (Sum.inl (w, 2)))) =
          ∏ w ∈ (Finset.univ.erase u).erase v,
            M.structConst (τref (Sum.inl (w, 0))) (τref (Sum.inl (w, 1)))
              (τref (Sum.inl (w, 2))) := by
        refine Finset.prod_congr rfl (fun w hw => ?_)
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        rw [hsame d d' _ (hne (Or.inl hwu)) (hne (Or.inl hwv)),
          hsame d d' _ (hne (Or.inl hwu)) (hne (Or.inl hwv)),
          hsame d d' _ (hne (Or.inl hwu)) (hne (Or.inl hwv))]
      have hS : M.allStrandsProd R D (eSplit (τ₀, d, d')) = M.allStrandsProd R D τref := by
        unfold MetricLieAlgebra.allStrandsProd MetricLieAlgebra.strandProd
        apply congrArg List.prod
        refine List.ofFn_inj.mpr ?_
        funext s
        apply congrArg List.prod
        refine List.ofFn_inj.mpr ?_
        funext j
        rw [hsame d d' _ (by simp [p₂]) (by simp [q₀])]
      rw [hp0, hp1, hp2, hq0, hq1, hq2, hE, hV, hS]
    simp_rw [hinner, ← Finset.sum_smul]
    rw [M.structConst_ihx (τref p₀) (τref p₁) (τref q₁) (τref q₂), zero_smul]
  · apply Finset.sum_eq_zero
    intro d _
    exact (hI ⟨d⟩).elim

/-- Ordered product of operators along a single strand with an element `x` inserted at `p`. -/
def strandProdInsert {r : ℕ} (p : Fin (r + 1)) (ops : Fin r → A) (x : A) : A :=
  ((List.ofFn ops).take p.val).prod * x * ((List.ofFn ops).drop p.val).prod

/-- Multi-strand operator product for an STU triple with an arbitrary operator `x : A`
inserted at position `p` on strand `s`. -/
def stuAllStrandsInsert {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (B : JacobiDiagram (m + 1)) (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1))
    (τ : JacobiHalfEdge B → I) (x : A) : A :=
  let baseStrands : Fin m → A := fun i =>
    strandProd fun j : Fin (B.strandLegs i.castSucc) =>
      R.act i (M.basis (τ (Sum.inr ⟨i.castSucc, j⟩)))
  let strandS₀ : A :=
    strandProdInsert p
      (fun j : Fin (B.strandLegs s.castSucc) =>
        R.act s (M.basis (τ (Sum.inr ⟨s.castSucc, j⟩)))) x
  ((List.ofFn baseStrands).take s.val).prod * strandS₀ *
    ((List.ofFn baseStrands).drop (s.val + 1)).prod

lemma stuAllStrandsInsert_sub {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (B : JacobiDiagram (m + 1)) (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1))
    (τ : JacobiHalfEdge B → I) (x y : A) :
    M.stuAllStrandsInsert R B s p τ (x - y) =
      M.stuAllStrandsInsert R B s p τ x - M.stuAllStrandsInsert R B s p τ y := by
  simp only [stuAllStrandsInsert, strandProdInsert, mul_sub, sub_mul]

lemma stuAllStrandsInsert_smul {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (B : JacobiDiagram (m + 1)) (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1))
    (τ : JacobiHalfEdge B → I) (c : k) (x : A) :
    M.stuAllStrandsInsert R B s p τ (c • x) = c • M.stuAllStrandsInsert R B s p τ x := by
  simp only [stuAllStrandsInsert, strandProdInsert, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

lemma stuAllStrandsInsert_sum {m : ℕ} {α : Type*} (M : MetricLieAlgebra k L I)
    (R : MultiStrandRep k L A m) (B : JacobiDiagram (m + 1)) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (τ : JacobiHalfEdge B → I)
    (fs : Finset α) (f : α → A) :
    M.stuAllStrandsInsert R B s p τ (∑ i ∈ fs, f i) =
      ∑ i ∈ fs, M.stuAllStrandsInsert R B s p τ (f i) := by
  simp only [stuAllStrandsInsert, strandProdInsert, Finset.mul_sum, Finset.sum_mul]

lemma list_ofFn_prod_replace {m : ℕ} (s₀ : Fin m) (f g : Fin m → A)
    (h : ∀ s, s ≠ s₀ → g s = f s) :
    (List.ofFn g).prod =
      ((List.ofFn f).take s₀.val).prod * g s₀ * ((List.ofFn f).drop (s₀.val + 1)).prod := by
  have hlist : List.ofFn g =
      (List.ofFn f).take s₀.val ++ [g s₀] ++ (List.ofFn f).drop (s₀.val + 1) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
        List.length_nil, List.length_drop]
      omega
    · intro i hi1 _
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.append_assoc, List.cons_append, List.nil_append]
      by_cases hlt : i < s₀.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
        exact h ⟨i, hi1⟩ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = s₀.val
        · subst heq
          have hsub : s₀.val - ((List.ofFn f).take s₀.val).length = 0 := by
            simp only [List.length_take, List.length_ofFn]
            omega
          simp
        · have hsub : i - ((List.ofFn f).take s₀.val).length = (i - s₀.val - 1) + 1 := by
            simp only [List.length_take, List.length_ofFn]
            omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
          have hidx : s₀.val + 1 + (i - s₀.val - 1) = i := by omega
          have hfin : (⟨i, hi1⟩ : Fin m) = ⟨s₀.val + 1 + (i - s₀.val - 1), by omega⟩ :=
            Fin.ext hidx.symm
          rw [← hfin]
          exact h ⟨i, hi1⟩ (fun h' => heq (congrArg Fin.val h'))
  rw [hlist]
  simp [List.prod_append, mul_assoc]

lemma strandProd_insertFin {r : ℕ} (p : Fin (r + 1)) (g : Fin (r + 1) → A) :
    strandProd g =
      strandProdInsert p (fun k => g (JacobiDiagram.insertFin p (Sum.inl k)))
        (g (JacobiDiagram.insertFin p (Sum.inr ()))) := by
  let f : Fin r → A := fun k => g (JacobiDiagram.insertFin p (Sum.inl k))
  have hlist : List.ofFn g =
      (List.ofFn f).take p.val ++ [g (JacobiDiagram.insertFin p (Sum.inr ()))] ++
        (List.ofFn f).drop p.val := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
        List.length_nil, List.length_drop]
      omega
    · intro i hi1 _
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.append_assoc, List.cons_append, List.nil_append]
      by_cases hlt : i < p.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
        exact congrArg g
          (Fin.ext (JacobiDiagram.insertFin_inl_lt (p := p) (k := ⟨i, by omega⟩) hlt).symm)
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = p.val
        · subst heq
          have hsub : p.val - ((List.ofFn f).take p.val).length = 0 := by
            simp only [List.length_take, List.length_ofFn]
            omega
          simp only [hsub, List.getElem_cons_zero, JacobiDiagram.insertFin_inr, Fin.eta]
        · have hsub : i - ((List.ofFn f).take p.val).length = (i - p.val - 1) + 1 := by
            simp only [List.length_take, List.length_ofFn]
            omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
          have hge : ¬ (p.val + (i - p.val - 1) < p.val) := by omega
          refine congrArg g (Fin.ext ?_)
          rw [JacobiDiagram.insertFin_inl_ge hge]
          dsimp only
          omega
  unfold strandProd strandProdInsert
  rw [hlist]
  simp [List.prod_append, mul_assoc, f]

lemma strandProd_insertTwoFin {r : ℕ} (p : Fin (r + 1)) (g : Fin (r + 2) → A) :
    strandProd g =
      strandProdInsert p (fun k => g (JacobiDiagram.insertTwoFin p (Sum.inl k)))
        (g (JacobiDiagram.insertTwoFin p (Sum.inr false)) *
          g (JacobiDiagram.insertTwoFin p (Sum.inr true))) := by
  let f : Fin r → A := fun k => g (JacobiDiagram.insertTwoFin p (Sum.inl k))
  have hlist : List.ofFn g =
      (List.ofFn f).take p.val ++
        [g (JacobiDiagram.insertTwoFin p (Sum.inr false)),
          g (JacobiDiagram.insertTwoFin p (Sum.inr true))] ++
        (List.ofFn f).drop p.val := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
        List.length_nil, List.length_drop]
      omega
    · intro i hi1 _
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.append_assoc, List.cons_append, List.nil_append]
      by_cases hlt : i < p.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
        exact congrArg g
          (Fin.ext (JacobiDiagram.insertTwoFin_inl_lt (p := p) (k := ⟨i, by omega⟩) hlt).symm)
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq0 : i = p.val
        · subst heq0
          have hsub : p.val - ((List.ofFn f).take p.val).length = 0 := by
            simp only [List.length_take, List.length_ofFn]
            omega
          simp only [hsub, List.getElem_cons_zero]
          exact congrArg g (Fin.ext (JacobiDiagram.insertTwoFin_inr_false_val p).symm)
        · by_cases heq1 : i = p.val + 1
          · subst heq1
            have hsub : p.val + 1 - ((List.ofFn f).take p.val).length = 1 := by
              simp only [List.length_take, List.length_ofFn]
              omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
            exact congrArg g (Fin.ext (JacobiDiagram.insertTwoFin_inr_true_val p).symm)
          · have hsub : i - ((List.ofFn f).take p.val).length = (i - p.val - 2) + 2 := by
              simp only [List.length_take, List.length_ofFn]
              omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
            have hge : ¬ (p.val + (i - p.val - 2) < p.val) := by omega
            refine congrArg g (Fin.ext ?_)
            rw [JacobiDiagram.insertTwoFin_inl_ge hge]
            dsimp only
            omega
  unfold strandProd strandProdInsert
  rw [hlist]
  simp [List.prod_append, mul_assoc, f]

/-- Weight expansion of the $T$ (`flip = false`) and $U$ (`flip = true`) diagrams of an
STU triple in terms of background state assignments `τ : JacobiHalfEdge B → I`. -/
lemma weight_stu_diagramTU {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    M.weight R (B.stuDiagramTU hB s p flip) =
      ∑ τ : JacobiHalfEdge B → I,
        M.stateScalar B τ •
          M.stuAllStrandsInsert R B s p τ
            (R.act s (M.basis (τ (B.stuPort hB flip))) *
              R.act s (M.basis (τ (B.stuPort hB (!flip))))) := by
  let e : JacobiHalfEdge (B.stuDiagramTU hB s p flip) ≃ JacobiHalfEdge B :=
    JacobiDiagram.stuHalfEdgeEquivTU B hB s p flip
  have hstrandProd_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → A) (f₂ : Fin n₂ → A),
      (∀ j : Fin n₂, f₁ (Fin.cast h.symm j) = f₂ j) → strandProd f₁ = strandProd f₂ := by
    intro n₁ n₂ h f₁ f₂ hf
    subst h
    congr 1
    funext j
    exact hf j
  unfold MetricLieAlgebra.weight
  rw [show ∀ (f : (JacobiHalfEdge (B.stuDiagramTU hB s p flip) → I) → A),
      ∑ σ, f σ = ∑ τ, f (τ ∘ e) from fun f =>
    (Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl I)).symm f).symm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  · unfold MetricLieAlgebra.stateScalar
    have hnumE : (B.stuDiagramTU hB s p flip).numEdges = B.numEdges :=
      JacobiDiagram.stuDiagramTU_numEdges B hB s p flip
    have hnumI : (B.stuDiagramTU hB s p flip).numInternal = B.numInternal :=
      JacobiDiagram.stuDiagramTU_numInternal B hB s p flip
    congr 1
    · change (∏ ed : Fin B.numEdges,
          M.invMetric (τ (e ((B.stuDiagramTU hB s p flip).edgeEquiv (ed, false))))
            (τ (e ((B.stuDiagramTU hB s p flip).edgeEquiv (ed, true))))) = _
      refine Finset.prod_congr rfl fun ed _ => ?_
      rw [JacobiDiagram.stuHalfEdgeEquivTU_edgeEquiv,
        JacobiDiagram.stuHalfEdgeEquivTU_edgeEquiv]
    · change (∏ v : Fin B.numInternal,
          M.structConst (τ (e (Sum.inl (v, 0))))
            (τ (e (Sum.inl (v, 1)))) (τ (e (Sum.inl (v, 2))))) = _
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [JacobiDiagram.stuHalfEdgeEquivTU_inl,
        JacobiDiagram.stuHalfEdgeEquivTU_inl,
        JacobiDiagram.stuHalfEdgeEquivTU_inl]
  · unfold MetricLieAlgebra.allStrandsProd MetricLieAlgebra.stuAllStrandsInsert
    dsimp only
    let baseStrands : Fin m → A := fun i =>
      strandProd fun j : Fin (B.strandLegs i.castSucc) =>
        R.act i (M.basis (τ (Sum.inr ⟨i.castSucc, j⟩)))
    let curStrands : Fin m → A := fun i =>
      strandProd fun j : Fin ((B.stuDiagramTU hB s p flip).strandLegs i) =>
        R.act i (M.basis (τ (e (Sum.inr ⟨i, j⟩))))
    have hne : ∀ i, i ≠ s → curStrands i = baseStrands i := by
      intro i hi
      have hleg : (B.stuDiagramTU hB s p flip).strandLegs i = B.strandLegs i.castSucc := by
        rw [JacobiDiagram.stuDiagramTU_strandLegs, ite_eq_right hi]
      refine hstrandProd_cast hleg _ _ fun j => ?_
      rw [JacobiDiagram.stuHalfEdgeEquivTU_inr_ne B hB s p flip hi]
      exact congrArg (fun x => R.act i (M.basis (τ x)))
        (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    have heq : curStrands s =
        strandProdInsert p
          (fun j : Fin (B.strandLegs s.castSucc) =>
            R.act s (M.basis (τ (Sum.inr ⟨s.castSucc, j⟩))))
          (R.act s (M.basis (τ (B.stuPort hB flip))) *
            R.act s (M.basis (τ (B.stuPort hB (!flip))))) := by
      have hleg : (B.stuDiagramTU hB s p flip).strandLegs s = B.strandLegs s.castSucc + 2 := by
        rw [JacobiDiagram.stuDiagramTU_strandLegs, ite_eq_left rfl]
      trans strandProd fun j : Fin (B.strandLegs s.castSucc + 2) =>
        R.act s (M.basis (τ (e (Sum.inr ⟨s, Fin.cast hleg.symm j⟩))))
      · exact hstrandProd_cast hleg _ _ fun _ => rfl
      · rw [strandProd_insertTwoFin p]
        simp only [e, JacobiDiagram.stuHalfEdgeEquivTU_inr_inl,
          JacobiDiagram.stuHalfEdgeEquivTU_inr_false,
          JacobiDiagram.stuHalfEdgeEquivTU_inr_true]
    change (List.ofFn curStrands).prod = _
    rw [list_ofFn_prod_replace s baseStrands curStrands hne, heq]

/-- Weight expansion of the $S$ diagram of an STU triple in terms of background state
assignments `τ : JacobiHalfEdge B → I` and the contracted internal edge indices `(d, d')`. -/
lemma weight_stu_diagramS {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1)) :
    M.weight R (B.stuDiagramS hB s p) =
      ∑ τ : JacobiHalfEdge B → I,
        M.stateScalar B τ •
          M.stuAllStrandsInsert R B s p τ
            (∑ d : I, ∑ d' : I,
              (M.structConst (τ (B.stuPort hB false)) (τ (B.stuPort hB true)) d *
                M.invMetric d d') • R.act s (M.basis d')) := by
  let eHalf : JacobiHalfEdge (B.stuDiagramS hB s p) ≃ JacobiHalfEdge B ⊕ Bool :=
    JacobiDiagram.stuHalfEdgeEquivS B hB s p
  let eBoolFun : (Bool → I) ≃ I × I :=
    { toFun := fun f => (f false, f true)
      invFun := fun q b => if b then q.2 else q.1
      left_inv := fun f => by ext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eState : (JacobiHalfEdge (B.stuDiagramS hB s p) → I) ≃
      (JacobiHalfEdge B → I) × (I × I) :=
    (Equiv.arrowCongr eHalf (Equiv.refl I)).trans
      ((Equiv.sumArrowEquivProdArrow (JacobiHalfEdge B) Bool I).trans
        (Equiv.prodCongr (Equiv.refl (JacobiHalfEdge B → I)) eBoolFun))
  have strandProd_eq_of_eq : ∀ {n n' : ℕ} (h : n = n') (f : Fin n → A) (g : Fin n' → A),
      (∀ j : Fin n', f (Fin.cast h.symm j) = g j) → strandProd f = strandProd g := by
    intro n n' h f g hfg
    subst h
    congr 1
    funext j
    exact hfg j
  simp only [stuAllStrandsInsert_sum, stuAllStrandsInsert_smul, Finset.smul_sum, smul_smul]
  trans (∑ q : (JacobiHalfEdge B → I) × (I × I),
    (M.stateScalar B q.1 *
      (M.structConst (q.1 (B.stuPort hB false)) (q.1 (B.stuPort hB true)) q.2.1 *
        M.invMetric q.2.1 q.2.2)) •
      M.stuAllStrandsInsert R B s p q.1 (R.act s (M.basis q.2.2)))
  · unfold MetricLieAlgebra.weight
    refine Fintype.sum_equiv eState _ _ ?_
    intro σ
    set τ : JacobiHalfEdge B → I := fun x => σ (eHalf.symm (Sum.inl x))
    set d : I := σ (eHalf.symm (Sum.inr false))
    set d' : I := σ (eHalf.symm (Sum.inr true))
    have heState : eState σ = (τ, d, d') := rfl
    rw [heState]
    dsimp only []
    have hσ_inl : ∀ x : JacobiHalfEdge (B.stuDiagramS hB s p), ∀ y : JacobiHalfEdge B,
        eHalf x = Sum.inl y → σ x = τ y := by
      intro x y hxy
      have hx : x = eHalf.symm (Sum.inl y) := (Equiv.eq_symm_apply eHalf).mpr hxy
      rw [hx]
    have hσ_inr_false : ∀ x : JacobiHalfEdge (B.stuDiagramS hB s p),
        eHalf x = Sum.inr false → σ x = d := by
      intro x hxy
      have hx : x = eHalf.symm (Sum.inr false) := (Equiv.eq_symm_apply eHalf).mpr hxy
      rw [hx]
    have hσ_inr_true : ∀ x : JacobiHalfEdge (B.stuDiagramS hB s p),
        eHalf x = Sum.inr true → σ x = d' := by
      intro x hxy
      have hx : x = eHalf.symm (Sum.inr true) := (Equiv.eq_symm_apply eHalf).mpr hxy
      rw [hx]
    have hscalar :
        M.stateScalar (B.stuDiagramS hB s p) σ =
          M.stateScalar B τ *
            (M.structConst (τ (B.stuPort hB false)) (τ (B.stuPort hB true)) d *
              M.invMetric d d') := by
      unfold MetricLieAlgebra.stateScalar
      change (∏ ed : Fin (B.numEdges + 1),
          M.invMetric (σ ((B.stuDiagramS hB s p).edgeEquiv (ed, false)))
            (σ ((B.stuDiagramS hB s p).edgeEquiv (ed, true)))) *
        (∏ v : Fin (B.numInternal + 1),
          M.structConst (σ (Sum.inl (v, 0))) (σ (Sum.inl (v, 1))) (σ (Sum.inl (v, 2)))) = _
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hEdgeRest :
          (∏ ed : Fin B.numEdges,
              M.invMetric (σ ((B.stuDiagramS hB s p).edgeEquiv (ed.castSucc, false)))
                (σ ((B.stuDiagramS hB s p).edgeEquiv (ed.castSucc, true)))) =
            ∏ ed : Fin B.numEdges,
              M.invMetric (τ (B.edgeEquiv (ed, false))) (τ (B.edgeEquiv (ed, true))) := by
        refine Finset.prod_congr rfl fun ed _ => ?_
        rw [hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_edgeEquiv_castSucc B hB s p ed false),
          hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_edgeEquiv_castSucc B hB s p ed true)]
      have hEdgeLast :
          M.invMetric (σ ((B.stuDiagramS hB s p).edgeEquiv (Fin.last B.numEdges, false)))
              (σ ((B.stuDiagramS hB s p).edgeEquiv (Fin.last B.numEdges, true))) =
            M.invMetric d d' := by
        rw [hσ_inr_false _ (JacobiDiagram.stuHalfEdgeEquivS_edgeEquiv_last B hB s p false),
          hσ_inr_true _ (JacobiDiagram.stuHalfEdgeEquivS_edgeEquiv_last B hB s p true)]
      have hVertRest :
          (∏ v : Fin B.numInternal,
              M.structConst (σ (Sum.inl (v.castSucc, 0))) (σ (Sum.inl (v.castSucc, 1)))
                (σ (Sum.inl (v.castSucc, 2)))) =
            ∏ v : Fin B.numInternal,
              M.structConst (τ (Sum.inl (v, 0))) (τ (Sum.inl (v, 1))) (τ (Sum.inl (v, 2))) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inl_castSucc B hB s p v 0),
          hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inl_castSucc B hB s p v 1),
          hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inl_castSucc B hB s p v 2)]
      have hVertLast :
          M.structConst (σ (Sum.inl (Fin.last B.numInternal, 0)))
              (σ (Sum.inl (Fin.last B.numInternal, 1)))
              (σ (Sum.inl (Fin.last B.numInternal, 2))) =
            M.structConst (τ (B.stuPort hB false)) (τ (B.stuPort hB true)) d := by
        rw [hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inl_last_zero B hB s p),
          hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inl_last_one B hB s p),
          hσ_inr_false _ (JacobiDiagram.stuHalfEdgeEquivS_inl_last_two B hB s p)]
      rw [hEdgeRest, hEdgeLast, hVertRest, hVertLast]
      ring
    have hstrands :
        M.allStrandsProd R (B.stuDiagramS hB s p) σ =
          M.stuAllStrandsInsert R B s p τ (R.act s (M.basis d')) := by
      unfold MetricLieAlgebra.allStrandsProd MetricLieAlgebra.stuAllStrandsInsert
      rw [list_ofFn_prod_replace s
        (fun i => strandProd fun j : Fin (B.strandLegs i.castSucc) =>
          R.act i (M.basis (τ (Sum.inr ⟨i.castSucc, j⟩))))]
      · congr 1
        congr 1
        have hlen : (B.stuDiagramS hB s p).strandLegs s = B.strandLegs s.castSucc + 1 := by
          rw [JacobiDiagram.stuDiagramS_strandLegs, ite_eq_left rfl]
        rw [strandProd_eq_of_eq hlen _
          (fun j : Fin (B.strandLegs s.castSucc + 1) =>
            R.act s (M.basis (σ (Sum.inr ⟨s, Fin.cast hlen.symm j⟩))))
          (fun _ => rfl)]
        rw [strandProd_insertFin p]
        congr 1
        · funext k
          rw [hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inr_inl B hB s p k)]
        · rw [hσ_inr_true _ (JacobiDiagram.stuHalfEdgeEquivS_inr_inr B hB s p)]
      · intro i hi
        have hlen : (B.stuDiagramS hB s p).strandLegs i = B.strandLegs i.castSucc := by
          rw [JacobiDiagram.stuDiagramS_strandLegs, ite_eq_right hi]
        refine strandProd_eq_of_eq hlen _ _ fun j => ?_
        rw [hσ_inl _ _ (JacobiDiagram.stuHalfEdgeEquivS_inr_ne B hB s p hi _)]
        exact congrArg (fun x => R.act i (M.basis (τ x)))
          (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    rw [hscalar, hstrands]
  · simp only [Fintype.sum_prod_type]

/-- Lie algebra weight systems satisfy the STU (commutator) relation. -/
theorem weight_stu {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m)
    (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1)) :
    M.weight R (B.stuDiagramS hB s p) =
      M.weight R (B.stuDiagramT hB s p) - M.weight R (B.stuDiagramU hB s p) := by
  rw [M.weight_stu_diagramS R B hB s p, M.weight_stu_diagramTU R B hB s p false,
    M.weight_stu_diagramTU R B hB s p true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [M.structConst_stu (R.act s) (R.map_lie s),
    ← smul_sub, M.stuAllStrandsInsert_sub]
  rfl

/-- Linear extension of `M.weight R` to `FreeJacobi k m`. -/
noncomputable def freeWeight {m : ℕ} (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) :
    FreeJacobi k m →ₗ[k] A :=
  Finsupp.linearCombination k (M.weight R)

lemma jacobiRelSubmodule_le_ker_freeWeight {m : ℕ} (M : MetricLieAlgebra k L I)
    (R : MultiStrandRep k L A m) :
    jacobiRelSubmodule k m ≤ LinearMap.ker (M.freeWeight R) := by
  refine jacobiRelSubmodule_le ?_ ?_ ?_
  · intro D v
    rw [LinearMap.mem_ker]
    simp only [freeWeight, map_add, Finsupp.linearCombination_single, one_smul]
    rw [M.weight_as R D v, add_neg_cancel]
  · intro D u v e h
    rw [LinearMap.mem_ker]
    simp only [freeWeight, map_add, Finsupp.linearCombination_single, one_smul]
    exact M.weight_ihx R D u v e h
  · intro B hB s p
    rw [LinearMap.mem_ker]
    simp only [freeWeight, map_add, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [M.weight_stu R B hB s p]
    abel

/-- The Lie algebra weight system descended to the Jacobi diagram space
$\mathcal{A}(k, m) \to A$. -/
noncomputable def weightSystem {m : ℕ} (M : MetricLieAlgebra k L I)
    (R : MultiStrandRep k L A m) :
    JacobiSpace k m →ₗ[k] A :=
  Submodule.liftQ (jacobiRelSubmodule k m) (M.freeWeight R)
    (M.jacobiRelSubmodule_le_ker_freeWeight R)

/-- On any diagram class $[D] \in \mathcal{A}(k, m)$, the weight system evaluates to
`M.weight R D`. -/
theorem weightSystem_ofDiagram {m : ℕ} (M : MetricLieAlgebra k L I)
    (R : MultiStrandRep k L A m) (D : JacobiDiagram m) :
    M.weightSystem R (JacobiSpace.ofDiagram D) = M.weight R D := by
  rw [weightSystem, JacobiSpace.liftQ_ofDiagram, freeWeight,
    Finsupp.linearCombination_single, one_smul]

end MetricLieAlgebra

end PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich
