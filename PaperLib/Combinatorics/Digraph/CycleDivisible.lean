module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cycle-Divisible Directed Graphs, Walk-Counting Traces, and Out-Laplacian Spectrum

Reusable directed-graph results for finite directed graphs whose closed directed walks have length
divisible by a modulus `L`:

* `Digraph.outNegLaplacian`, `Digraph.sum_col_outNegLaplacian`,
  `Digraph.outNegLaplacian_eigenvalue_re_nonpos`: negative out-degree combinatorial Laplacian
  `-L_outᵀ = Aᵀ - D_out`, zero column sums, and Gershgorin left-half-plane localization
  `Re μ ≤ 0`.
* `Digraph.BoundedArrowWalk`, `Digraph.adjMatrix_pow_apply_eq_walk_card`,
  `Digraph.trace_adjMatrix_pow_eq_closed_walk_card`,
  `Digraph.trace_adjMatrix_pow_eq_zero_of_no_closed_walk`,
  `Digraph.trace_adjMatrix_pow_re_pos_of_dvd`: matrix-power walk counting and closed-walk trace
  vanishing/positivity.
* `Digraph.IsModLCycle`, `Digraph.IsModLCycle.closed_walk_dvd`,
  `Digraph.IsModLCycle.trace_adjMatrix_pow_eq_zero`: modular potential characterization of
  directed graphs with `L`-divisible closed walks.
* `Digraph.hamiltonianCycle`, `Digraph.IsCycleDivisibleEnsemble`: directed Hamiltonian `D`-cycle
  and the chord-addition ensemble closing `(L - 1)`-step walks into `L`-cycles, preserving
  `L`-divisible closed walks (`L ∣ D`), trace vanishing for `L ∤ k`, and positive traces for
  `D ∣ k`.
-/

public section

namespace Digraph

open scoped BigOperators

private lemma complex_sum_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

private def arrowWalkRepeat {V : Type*} {G : Digraph V} {s : V}
    (p : TauCeti.ArrowWalk G.AdjHom s s) : ℕ → TauCeti.ArrowWalk G.AdjHom s s
  | 0 => TauCeti.ArrowWalk.nil s
  | m + 1 => (arrowWalkRepeat p m).comp p

private lemma length_arrowWalkRepeat {V : Type*} {G : Digraph V} {s : V}
    (p : TauCeti.ArrowWalk G.AdjHom s s) (m : ℕ) :
    (arrowWalkRepeat p m).length = m * p.length := by
  induction m with
  | zero => simp [arrowWalkRepeat]
  | succ m ih =>
    simp only [arrowWalkRepeat, TauCeti.ArrowWalk.length, Quiver.Path.length_comp]
    rw [show (@Quiver.Path.length _ ⟨G.AdjHom⟩ _ _ (arrowWalkRepeat p m)) = m * p.length
      from ih, Nat.add_mul, Nat.one_mul]

private def arrowWalkCastTarget {V : Type*} {G : Digraph V} {u v w : V} (h : v = w)
    (p : TauCeti.ArrowWalk G.AdjHom u v) : TauCeti.ArrowWalk G.AdjHom u w :=
  h ▸ p

private lemma length_arrowWalkCastTarget {V : Type*} {G : Digraph V} {u v w : V} (h : v = w)
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    (arrowWalkCastTarget h p).length = p.length := by
  subst h; rfl

/-! ### 1. Negative Out-Degree Combinatorial Laplacian and Spectral Localization -/

/-- Negative out-degree combinatorial Laplacian `-L_outᵀ = Aᵀ - D_out` of a finite directed
graph `G`, built from `Matrix.outLaplacian (Digraph.adjMatrix G ℂ)`. -/
@[expose] noncomputable def outNegLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) : Matrix V V ℂ :=
  -Matrix.transpose (Matrix.outLaplacian (Digraph.adjMatrix G ℂ))

/-- Definitional unfolding for `Digraph.outNegLaplacian`. -/
theorem outNegLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) :
    outNegLaplacian G =
      -Matrix.transpose (Matrix.outLaplacian (Digraph.adjMatrix G ℂ)) := rfl

@[simp]
theorem outNegLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (v u : V) :
    outNegLaplacian G v u =
      Digraph.adjMatrix G ℂ u v -
        if v = u then (Digraph.outDegree G u : ℂ) else 0 := by
  rw [outNegLaplacian_def, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.outLaplacian_apply, neg_sub, Matrix.outWeight_def, Digraph.sum_adjMatrix_row]
  by_cases huv : v = u <;> simp [huv, eq_comm]

/-- Every column of `Digraph.outNegLaplacian G` sums to zero. -/
theorem sum_col_outNegLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (u : V) :
    ∑ v : V, outNegLaplacian G v u = 0 := by
  simp only [outNegLaplacian_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Digraph.sum_adjMatrix_row, sub_self]

/-- Every complex eigenvalue `μ` of `Digraph.outNegLaplacian G` satisfies `μ.re ≤ 0`. -/
theorem outNegLaplacian_eigenvalue_re_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (outNegLaplacian G).toLin' μ) :
    μ.re ≤ 0 := by
  have hμT : Module.End.HasEigenvalue (Matrix.transpose (outNegLaplacian G)).toLin' μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      Matrix.charpoly_transpose, ← Matrix.charpoly_toLin',
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact hμ
  obtain ⟨v, hv⟩ := hμT.exists_hasEigenvector
  have hv0 : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv.2
  have hne : (Finset.univ : Finset V).Nonempty := ⟨hv0.choose, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun i ↦ Complex.normSq (v i)) hne
  have hvk : v k ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀, hi₀⟩ := hv0
    have hle : Complex.normSq (v i₀) ≤ 0 := by simpa [h0] using hk i₀ (Finset.mem_univ i₀)
    exact hi₀ (Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _)))
  have hrow : ∑ j : V, outNegLaplacian G j k * v j = μ * v k := by
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      smul_eq_mul] using congrFun hv.apply_eq_smul k
  have hdiv : μ = outNegLaplacian G k k +
      ∑ j ∈ Finset.univ.erase k, outNegLaplacian G j k * (v j / v k) := by
    have h1 := congrArg (· * (v k)⁻¹) hrow
    rw [mul_assoc, mul_inv_cancel₀ hvk, mul_one,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      add_mul, Finset.sum_mul, mul_assoc, mul_inv_cancel₀ hvk, mul_one] at h1
    rw [← h1]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, div_eq_mul_inv]
  have hoff : ∀ j, j ≠ k →
      (outNegLaplacian G j k).im = 0 ∧ 0 ≤ (outNegLaplacian G j k).re := by
    intro j hjk
    simp only [outNegLaplacian_apply, hjk, ↓reduceIte, sub_zero]
    by_cases hadj : G.Adj k j
    · rw [Digraph.adjMatrix_apply_of_adj hadj]; norm_num
    · rw [Digraph.adjMatrix_apply_of_not_adj hadj]; norm_num
  have hre : μ.re = (outNegLaplacian G k k).re +
      ∑ j ∈ Finset.univ.erase k, (outNegLaplacian G j k).re * (v j / v k).re := by
    have h1 := congrArg Complex.re hdiv
    rw [Complex.add_re, complex_sum_re] at h1
    refine h1.trans (congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_))
    rcases hoff j (Finset.mem_erase.mp hj).1 with ⟨him, _⟩
    simp only [Complex.mul_re, him, zero_mul, sub_zero]
  have hsum_col : (outNegLaplacian G k k).re +
      ∑ j ∈ Finset.univ.erase k, (outNegLaplacian G j k).re = 0 := by
    have hcol := congrArg Complex.re (sum_col_outNegLaplacian G k)
    rwa [complex_sum_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Complex.zero_re] at hcol
  have hratio_le : ∀ j : V, (v j / v k).re ≤ 1 := fun j ↦ by
    have hns : Complex.normSq (v j / v k) ≤ 1 := by
      rw [map_div₀, div_le_one (Complex.normSq_pos.mpr hvk)]
      exact hk j (Finset.mem_univ j)
    have hre_sq : (v j / v k).re ^ 2 ≤ Complex.normSq (v j / v k) := by
      rw [Complex.normSq_apply, sq]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    nlinarith [sq_nonneg ((v j / v k).re - 1)]
  have hterm_le : ∀ j ∈ Finset.univ.erase k,
      (outNegLaplacian G j k).re * (v j / v k).re ≤ (outNegLaplacian G j k).re :=
    fun j hj ↦ mul_le_of_le_one_right (hoff j (Finset.mem_erase.mp hj).1).2 (hratio_le j)
  linarith [Finset.sum_le_sum hterm_le]

/-! ### 2. Matrix-Power Walk Counting and Closed-Walk Trace Identities -/

/-- Type of directed walks of fixed length `k` from `u` to `v` in a directed graph `G`. -/
abbrev BoundedArrowWalk {V : Type*} (G : Digraph V) (k : ℕ) (u v : V) : Type _ :=
  {p : TauCeti.ArrowWalk G.AdjHom u v // p.length = k}

noncomputable instance instFintypeBoundedArrowWalk {V : Type*} [Fintype V]
    (G : Digraph V) (k : ℕ) (u v : V) :
    Fintype (BoundedArrowWalk G k u v) := by
  have hlen : ∀ p : TauCeti.ArrowWalk G.AdjHom u v,
      p.vertices.length = p.length + 1 := fun p ↦ by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
      List.length_map, TauCeti.ArrowWalk.length_arrows]
  have hfin : Finite (BoundedArrowWalk G k u v) := by
    refine Finite.of_injective
      (f := fun p : BoundedArrowWalk G k u v ↦
        fun i : Fin (k + 1) ↦ p.1.vertices.get
          ⟨i.val, by rw [hlen, p.2]; exact i.isLt⟩) ?_
    intro p₁ p₂ h
    have hverts : p₁.1.vertices = p₂.1.vertices := by
      refine List.ext_get (by rw [hlen, hlen, p₁.2, p₂.2]) fun n h1 h2 ↦ ?_
      have hn : n < k + 1 := by rwa [hlen, p₁.2] at h1
      exact congrFun h ⟨n, hn⟩
    exact Subtype.ext (TauCeti.ArrowWalk.vertices_injective hverts)
  exact Fintype.ofFinite _

private def boundedArrowWalkSuccEquiv {V : Type*} (G : Digraph V) (k : ℕ) (u v : V) :
    BoundedArrowWalk G (k + 1) u v ≃
      Σ w : V, BoundedArrowWalk G k u w × G.AdjHom w v where
  toFun := fun ⟨p, hp⟩ ↦ by
    cases p with
    | nil => exact absurd hp (Nat.zero_ne_add_one k)
    | cons p' e => exact ⟨_, ⟨p', Nat.succ.inj hp⟩, e⟩
  invFun := fun ⟨_, ⟨p', hp'⟩, e⟩ ↦ ⟨p'.cons e, congrArg Nat.succ hp'⟩
  left_inv := fun ⟨p, hp⟩ ↦ by
    cases p with
    | nil => exact absurd hp (Nat.zero_ne_add_one k)
    | cons _ _ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl

/-- For any finite directed graph `G`, the `(u, v)` entry of `(Digraph.adjMatrix G R) ^ k`
equals the number of directed walks of length `k` from `u` to `v`. -/
theorem adjMatrix_pow_apply_eq_walk_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (R : Type*) [Semiring R] (k : ℕ) (u v : V) :
    ((Digraph.adjMatrix G R) ^ k) u v =
      (Fintype.card (BoundedArrowWalk G k u v) : R) := by
  classical
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      have hcard : Fintype.card (BoundedArrowWalk G 0 u u) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨TauCeti.ArrowWalk.nil u, rfl⟩, fun ⟨p, hp⟩ ↦ ?_⟩
        cases p with
        | nil => rfl
        | cons _ _ => exact absurd hp (Nat.succ_ne_zero _)
      simp [hcard]
    · have hemp : IsEmpty (BoundedArrowWalk G 0 u v) := by
        refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
        have hne := TauCeti.ArrowWalk.arrows_ne_nil p huv
        rw [← TauCeti.ArrowWalk.arrows_eq_nil_iff] at hp
        exact hne hp
      simp [huv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.card_congr (boundedArrowWalkSuccEquiv G k u v),
      Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih w, Fintype.card_prod, Nat.cast_mul]
    congr 1
    by_cases hadj : G.Adj w v
    · have hne : Nonempty (G.AdjHom w v) := Digraph.nonempty_adjHom_iff.mpr hadj
      let _ := uniqueOfSubsingleton (Classical.choice hne)
      rw [Digraph.adjMatrix_apply_of_adj hadj]
      simp
    · have hemp : IsEmpty (G.AdjHom w v) := by
        rw [Digraph.isEmpty_adjHom_iff]; exact hadj
      rw [Digraph.adjMatrix_apply_of_not_adj hadj]
      simp

/-- The trace of `(Digraph.adjMatrix G R) ^ k` equals the total number of closed directed
walks of length `k` in `G`. -/
theorem trace_adjMatrix_pow_eq_closed_walk_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (R : Type*) [Semiring R] (k : ℕ) :
    Matrix.trace ((Digraph.adjMatrix G R) ^ k) =
      ∑ u : V, (Fintype.card (BoundedArrowWalk G k u u) : R) := by
  simp [Matrix.trace, adjMatrix_pow_apply_eq_walk_card]

/-- If `G` admits no closed directed walk of length `k`, then both
`Matrix.trace ((Digraph.adjMatrix G R) ^ k)` and
`Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k)` vanish. -/
theorem trace_adjMatrix_pow_eq_zero_of_no_closed_walk {V : Type*} [Fintype V]
    [DecidableEq V] (G : Digraph V) (R : Type*) [CommSemiring R] (k : ℕ)
    (hno : ∀ (u : V) (p : TauCeti.ArrowWalk G.AdjHom u u), p.length ≠ k) :
    Matrix.trace ((Digraph.adjMatrix G R) ^ k) = 0 ∧
      Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k) = 0 := by
  have htr : Matrix.trace ((Digraph.adjMatrix G R) ^ k) = 0 := by
    rw [trace_adjMatrix_pow_eq_closed_walk_card]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hemp : IsEmpty (BoundedArrowWalk G k u u) := ⟨fun p ↦ hno u p.1 p.2⟩
    simp
  have htrT : Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k) = 0 := by
    rw [← Matrix.transpose_pow (Digraph.adjMatrix G R) k, Matrix.trace_transpose, htr]
  exact ⟨htr, htrT⟩

/-- If `G` admits a closed directed walk of length `d` and `d ∣ k`, then
`0 < (Matrix.trace ((Digraph.adjMatrix G ℂ) ^ k)).re`. -/
theorem trace_adjMatrix_pow_re_pos_of_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) {d k : ℕ} (hd : d ∣ k) {s : V}
    (p : TauCeti.ArrowWalk G.AdjHom s s) (hp : p.length = d) :
    0 < (Matrix.trace ((Digraph.adjMatrix G ℂ) ^ k)).re := by
  rcases hd with ⟨m, rfl⟩
  let q : BoundedArrowWalk G (d * m) s s :=
    ⟨arrowWalkRepeat p m, by rw [length_arrowWalkRepeat, hp, Nat.mul_comm]⟩
  have hpos : (0 : ℝ) < Fintype.card (BoundedArrowWalk G (d * m) s s) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨q⟩)
  rw [trace_adjMatrix_pow_eq_closed_walk_card]
  have hre : (∑ u : V, (Fintype.card (BoundedArrowWalk G (d * m) u u) : ℂ)).re =
      ∑ u : V, (Fintype.card (BoundedArrowWalk G (d * m) u u) : ℝ) := by
    rw [complex_sum_re]
    exact Finset.sum_congr rfl fun u _ ↦ Complex.natCast_re _
  rw [hre]
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun u _ ↦ Nat.cast_nonneg (Fintype.card (BoundedArrowWalk G (d * m) u u)))
    (Finset.mem_univ s))

/-! ### 3. Modular Cycle Structure and Cycle-Divisible Directed Graph Ensembles -/

/-- A directed graph `G` has `L`-modular cycle structure if there exists a potential
`φ : V → ZMod L` advancing by `+1` along every directed edge `u → v`. -/
@[expose] def IsModLCycle {V : Type*} (L : ℕ) (G : Digraph V) : Prop :=
  ∃ φ : V → ZMod L, ∀ u v, G.Adj u v → φ v = φ u + 1

/-- Definitional unfolding for `Digraph.IsModLCycle`. -/
theorem isModLCycle_def {V : Type*} (L : ℕ) (G : Digraph V) :
    IsModLCycle L G =
      (∃ φ : V → ZMod L, ∀ u v, G.Adj u v → φ v = φ u + 1) := rfl

theorem isModLCycle_iff {V : Type*} {L : ℕ} {G : Digraph V} :
    IsModLCycle L G ↔
      ∃ φ : V → ZMod L, ∀ u v, G.Adj u v → φ v = φ u + 1 := Iff.rfl

private lemma potential_walk_add {V : Type*} {L : ℕ} {G : Digraph V} {φ : V → ZMod L}
    (hφ : ∀ u v, G.Adj u v → φ v = φ u + 1) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    φ v = φ u + (p.length : ZMod L) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have hadj : G.Adj _ _ := Digraph.nonempty_adjHom_iff.mp ⟨e⟩
    rw [hφ _ _ hadj, ih]
    simp [add_assoc]

/-- Every closed directed walk in an `L`-modular cycle digraph has length divisible
by `L`. -/
theorem IsModLCycle.closed_walk_dvd {V : Type*} {L : ℕ} {G : Digraph V}
    (hG : IsModLCycle L G) {u : V} (p : TauCeti.ArrowWalk G.AdjHom u u) :
    L ∣ p.length := by
  rcases hG with ⟨φ, hφ⟩
  have hwalk := potential_walk_add hφ p
  have hzero : (p.length : ZMod L) = 0 := by
    have h1 : φ u + (p.length : ZMod L) = φ u + 0 := by rw [← hwalk, add_zero]
    exact add_left_cancel h1
  exact (ZMod.natCast_eq_zero_iff p.length L).mp hzero

/-- For any finite `L`-modular cycle digraph `G`,
`Matrix.trace ((Digraph.adjMatrix G R) ^ k) = 0` and
`Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k) = 0` when `¬ (L ∣ k)`. -/
theorem IsModLCycle.trace_adjMatrix_pow_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {L : ℕ} {G : Digraph V} (hG : IsModLCycle L G)
    (R : Type*) [CommSemiring R] {k : ℕ} (hk : ¬ (L ∣ k)) :
    Matrix.trace ((Digraph.adjMatrix G R) ^ k) = 0 ∧
      Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k) = 0 :=
  trace_adjMatrix_pow_eq_zero_of_no_closed_walk G R k fun _ p hp ↦
    hk (hp ▸ hG.closed_walk_dvd p)

/-- Canonical directed Hamiltonian cycle `0 → 1 → ⋯ → D - 1 → 0` on `Fin D`. -/
@[expose] def hamiltonianCycle (D : ℕ) [NeZero D] : Digraph (Fin D) where
  Adj u v := v = ⟨(u.val + 1) % D, Nat.mod_lt _ (NeZero.pos D)⟩

/-- Definitional unfolding for `Digraph.hamiltonianCycle`. -/
theorem hamiltonianCycle_def (D : ℕ) [NeZero D] :
    hamiltonianCycle D =
      ⟨fun u v ↦ v = ⟨(u.val + 1) % D, Nat.mod_lt _ (NeZero.pos D)⟩⟩ := rfl

@[simp]
theorem hamiltonianCycle_adj (D : ℕ) [NeZero D] (u v : Fin D) :
    (hamiltonianCycle D).Adj u v ↔
      v = ⟨(u.val + 1) % D, Nat.mod_lt _ (NeZero.pos D)⟩ := Iff.rfl

/-- When `L ∣ D`, the directed Hamiltonian `D`-cycle has `L`-modular cycle structure. -/
theorem isModLCycle_hamiltonianCycle {L D : ℕ} [NeZero D] (hLD : L ∣ D) :
    IsModLCycle L (hamiltonianCycle D) := by
  refine ⟨fun u ↦ (u.val : ZMod L), fun u v hadj ↦ ?_⟩
  rw [hamiltonianCycle_adj] at hadj
  subst hadj
  dsimp
  rw [← ZMod.natCast_mod ((u.val + 1) % D) L, Nat.mod_mod_of_dvd (u.val + 1) hLD,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- Inductive predicate characterizing directed graphs on `Fin D` generated by starting from
`Digraph.hamiltonianCycle D` and iteratively closing `(L - 1)`-step directed walks into
directed `L`-cycles. -/
inductive IsCycleDivisibleEnsemble (L D : ℕ) [NeZero D] : Digraph (Fin D) → Prop
  | base : IsCycleDivisibleEnsemble L D (hamiltonianCycle D)
  | addChord {G G' : Digraph (Fin D)} {u v : Fin D}
      (hG : IsCycleDivisibleEnsemble L D G)
      (hp : ∃ p : TauCeti.ArrowWalk G.AdjHom u v, p.length = L - 1)
      (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = v ∧ y = u)) :
      IsCycleDivisibleEnsemble L D G'

/-- Every graph in `Digraph.IsCycleDivisibleEnsemble L D` (`1 ≤ L`, `L ∣ D`) preserves the
`L`-modular cycle potential `φ : Fin D → ZMod L`. -/
theorem IsCycleDivisibleEnsemble.isModLCycle {L D : ℕ} [NeZero L] [NeZero D]
    (hLD : L ∣ D) {G : Digraph (Fin D)} (hG : IsCycleDivisibleEnsemble L D G) :
    IsModLCycle L G := by
  induction hG with
  | base => exact isModLCycle_hamiltonianCycle hLD
  | @addChord G G' u v _ hp hG' ih =>
    rcases ih with ⟨φ, hφ⟩
    rcases hp with ⟨p, hplen⟩
    refine ⟨φ, fun x y hxy ↦ ?_⟩
    rcases (hG' x y).mp hxy with hadj | ⟨rfl, rfl⟩
    · exact hφ x y hadj
    · have hwalk := potential_walk_add hφ p
      rw [hplen] at hwalk
      have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel (NeZero.pos L)
      have hLzero : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
      have hL1' : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
        have hcast : (((L - 1 + 1 : ℕ) : ZMod L)) = ((L - 1 : ℕ) : ZMod L) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [← hcast, hL1, hLzero]
      rw [hwalk, add_assoc, hL1', add_zero]

/-- Every closed directed walk in a graph from `Digraph.IsCycleDivisibleEnsemble L D`
(`L ∣ D`) has length divisible by `L`. -/
theorem IsCycleDivisibleEnsemble.closed_walk_dvd {L D : ℕ} [NeZero L] [NeZero D]
    (hLD : L ∣ D) {G : Digraph (Fin D)} (hG : IsCycleDivisibleEnsemble L D G)
    {u : Fin D} (p : TauCeti.ArrowWalk G.AdjHom u u) :
    L ∣ p.length :=
  IsModLCycle.closed_walk_dvd (hG.isModLCycle hLD) p

/-- For every graph `G` in `Digraph.IsCycleDivisibleEnsemble L D` (`L ∣ D`), both
`Matrix.trace ((Digraph.adjMatrix G R) ^ k)` and
`Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k)` vanish when `¬ (L ∣ k)`. -/
theorem IsCycleDivisibleEnsemble.trace_adjMatrix_pow_eq_zero {L D : ℕ} [NeZero L] [NeZero D]
    (hLD : L ∣ D) {G : Digraph (Fin D)} (hG : IsCycleDivisibleEnsemble L D G)
    (R : Type*) [CommSemiring R] {k : ℕ} (hk : ¬ (L ∣ k)) :
    Matrix.trace ((Digraph.adjMatrix G R) ^ k) = 0 ∧
      Matrix.trace (Matrix.transpose (Digraph.adjMatrix G R) ^ k) = 0 :=
  IsModLCycle.trace_adjMatrix_pow_eq_zero (hG.isModLCycle hLD) R hk

/-- Every graph `G` in `Digraph.IsCycleDivisibleEnsemble L D` contains
`Digraph.hamiltonianCycle D` as a spanning subdigraph. -/
theorem IsCycleDivisibleEnsemble.hamiltonianCycle_le {L D : ℕ} [NeZero D]
    {G : Digraph (Fin D)} (hG : IsCycleDivisibleEnsemble L D G) :
    hamiltonianCycle D ≤ G := by
  induction hG with
  | base => exact le_rfl
  | addChord _ _ hG' ih => exact fun x y h ↦ (hG' x y).mpr (Or.inl (ih h))

private lemma hamiltonianCycle_walk (D : ℕ) [NeZero D] (m : ℕ) :
    ∃ p : TauCeti.ArrowWalk (hamiltonianCycle D).AdjHom
        0 ⟨m % D, Nat.mod_lt _ (NeZero.pos D)⟩,
      p.length = m := by
  induction m with
  | zero =>
    have h0 : (0 : Fin D) = ⟨0 % D, Nat.mod_lt _ (NeZero.pos D)⟩ := by ext; simp
    refine ⟨arrowWalkCastTarget h0 (TauCeti.ArrowWalk.nil 0), ?_⟩
    rw [length_arrowWalkCastTarget]; rfl
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : (hamiltonianCycle D).Adj
        ⟨m % D, Nat.mod_lt _ (NeZero.pos D)⟩
        ⟨(m + 1) % D, Nat.mod_lt _ (NeZero.pos D)⟩ := by
      rw [hamiltonianCycle_adj]
      ext; simp [Nat.add_mod]
    let e : (hamiltonianCycle D).AdjHom
        ⟨m % D, Nat.mod_lt _ (NeZero.pos D)⟩
        ⟨(m + 1) % D, Nat.mod_lt _ (NeZero.pos D)⟩ := ⟨hadj⟩
    refine ⟨p.cons e, ?_⟩
    change p.length + 1 = m + 1
    rw [hp]

/-- For every graph `G` in `Digraph.IsCycleDivisibleEnsemble L D`,
`0 < (Matrix.trace ((Digraph.adjMatrix G ℂ) ^ k)).re` whenever `D ∣ k`. -/
theorem IsCycleDivisibleEnsemble.trace_adjMatrix_pow_pos {L D : ℕ} [NeZero D]
    {G : Digraph (Fin D)} (hG : IsCycleDivisibleEnsemble L D G) {k : ℕ} (hk : D ∣ k) :
    0 < (Matrix.trace ((Digraph.adjMatrix G ℂ) ^ k)).re := by
  obtain ⟨p₀, hp₀⟩ := hamiltonianCycle_walk D D
  have hmod : (⟨D % D, Nat.mod_lt _ (NeZero.pos D)⟩ : Fin D) = 0 := by
    ext; exact Nat.mod_self D
  let p₀' : TauCeti.ArrowWalk (hamiltonianCycle D).AdjHom 0 0 :=
    arrowWalkCastTarget hmod p₀
  let φ : (hamiltonianCycle D).Hom G := ⟨id, fun h ↦ hG.hamiltonianCycle_le h⟩
  let p : TauCeti.ArrowWalk G.AdjHom 0 0 := φ.mapArrowWalk p₀'
  have hplen : p.length = D := by
    dsimp [p, p₀']
    rw [Digraph.Hom.length_mapArrowWalk, length_arrowWalkCastTarget, hp₀]
  exact trace_adjMatrix_pow_re_pos_of_dvd G hk p hplen

/-- Non-vacuity of `Digraph.IsCycleDivisibleEnsemble`: for `L = 2` and `D = 4`, adding the
chord `1 → 0` to `Digraph.hamiltonianCycle 4` produces a strictly larger digraph in
`Digraph.IsCycleDivisibleEnsemble 2 4`. -/
theorem exists_nonCycle_isCycleDivisibleEnsemble :
    ∃ G : Digraph (Fin 4),
      IsCycleDivisibleEnsemble 2 4 G ∧ G ≠ hamiltonianCycle 4 := by
  let G₀ := hamiltonianCycle 4
  have hadj01 : G₀.Adj 0 1 := by simp [G₀, hamiltonianCycle_adj]
  let p : TauCeti.ArrowWalk G₀.AdjHom 0 1 := (TauCeti.ArrowWalk.nil 0).cons ⟨hadj01⟩
  let G : Digraph (Fin 4) := ⟨fun x y ↦ G₀.Adj x y ∨ (x = 1 ∧ y = 0)⟩
  refine ⟨G, IsCycleDivisibleEnsemble.addChord IsCycleDivisibleEnsemble.base ⟨p, rfl⟩
    (fun _ _ ↦ Iff.rfl), ?_⟩
  intro hEq
  have h10 : G.Adj 1 0 := Or.inr ⟨rfl, rfl⟩
  rw [hEq, hamiltonianCycle_adj] at h10
  have hv : (0 : ℕ) = 2 := congrArg Fin.val h10
  omega

end Digraph
