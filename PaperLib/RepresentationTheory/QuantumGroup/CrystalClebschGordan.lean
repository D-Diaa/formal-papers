module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
public import TauCeti.QuantumGroups.UqSl2.Character
public import TauCeti.RepresentationTheory.Crystal.Character
public import TauCeti.RepresentationTheory.Crystal.Component
public import TauCeti.RepresentationTheory.Crystal.Tensor

import PaperLib.RepresentationTheory.Crystal.WordTensor

/-!
# Rank-One Kashiwara Normal Crystals, Tensor Clebsch–Gordan Decomposition, and Crystal Commutor

This file develops the rank-one ($A_1$) normal crystal $\mathcal{B}(m)$ over the pinned simply
connected root datum `TauCeti.DynkinType.typeASimplyConnectedRootDatum 1` with base
`TauCeti.DynkinType.typeASimplyConnectedBase 1`, proves its connectedness, extremal-element
uniqueness, and self-duality, constructs the explicit piecewise-linear crystal Clebsch–Gordan
strict isomorphism
$\bigoplus_{j = 0}^{\min(m, n)} \mathcal{B}(m + n - 2 j) \xrightarrow{\;\sim\;}
  \mathcal{B}(m) \otimes \mathcal{B}(n)$
and the involutive Henriques–Kamnitzer crystal commutor $\sigma_{m, n}$, contrasts $\sigma_{m, n}$
against the naive Cartesian flip, and bridges the crystal formal character
`TauCeti.NormalCrystal.formalCharacter` to the quantum formal character
`TauCeti.UqSl2.formalCharacter` of the positive ladder module `TauCeti.UqSl2.LadderModule q m 1`.

## Main declarations

* `PaperLib.DynkinType.rankOneSimpleRoot`: the unique simple root index in
  `(TauCeti.DynkinType.typeASimplyConnectedBase 1).support`.
* `PaperLib.DynkinType.instUniqueTypeASimplyConnectedBaseSupportOne`: `Unique` instance on
  `(TauCeti.DynkinType.typeASimplyConnectedBase 1).support`.
* `PaperLib.NormalCrystal.rankOneStd`: the standard highest-weight normal crystal $\mathcal{B}(m)$
  on `Fin (m + 1)`.
* `PaperLib.NormalCrystal.rankOneStdDualIso`: explicit self-duality strict crystal isomorphism
  $\xi_m : \mathcal{B}(m)^\vee \xrightarrow{\sim} \mathcal{B}(m)$ via `Fin.revPerm`.
* `PaperLib.NormalCrystal.rankOneClebschGordanEquiv`: explicit piecewise-linear Clebsch–Gordan
  equivalence $\Phi_{m, n}$ with inverse $\Psi_{m, n}$.
* `PaperLib.NormalCrystal.rankOneClebschGordanIso`: strict crystal isomorphism from the direct sum
  $\bigoplus_{j = 0}^{\min(m, n)} \mathcal{B}(m + n - 2 j)$ onto
  $\mathcal{B}(m) \otimes \mathcal{B}(n)$.
* `PaperLib.NormalCrystal.tensorRankOneStdComponentEquiv`: canonical bijection between
  `Fin (min m n + 1)` and the connected components of $\mathcal{B}(m) \otimes \mathcal{B}(n)$.
* `PaperLib.NormalCrystal.rankOneCommutor`: the Henriques–Kamnitzer crystal commutor
  $\sigma_{m, n} : \mathcal{B}(m) \otimes \mathcal{B}(n) \xrightarrow{\sim}
  \mathcal{B}(n) \otimes \mathcal{B}(m)$.
* `PaperLib.UqSl2.rankOneWeightEval`: multiplicative weight specialization ring homomorphism
  $\mathrm{ev}_q : \mathbb{Z}[X] \to \mathbb{Z}[\mathbb{C}]$ sending $e^\lambda \mapsto
  [q^{\lambda(0)}]$.
* `PaperLib.UqSl2.rankOneWeightEval_formalCharacter_rankOneStd`: character specialization bridge
  $\mathrm{ev}_q(\mathrm{ch}(\mathcal{B}(m))) = \mathrm{ch}(L_m^+)$.
-/

public section

namespace PaperLib

open TauCeti

namespace DynkinType

open TauCeti.DynkinType

/-! ### Pinned rank-one ($A_1$) root datum and unique simple root -/

/-- The unique simple root of the pinned rank-one root datum of type $A_1$, sitting at
`typeASimpleIndex 1 0` in `(typeASimplyConnectedBase 1).support`. -/
def rankOneSimpleRoot : (typeASimplyConnectedBase 1).support :=
  ⟨typeASimpleIndex 1 0, mem_typeASimplyConnectedBase_support.mpr (by simp)⟩

/-- Unfolding `DynkinType.rankOneSimpleRoot`. -/
theorem rankOneSimpleRoot_def :
    rankOneSimpleRoot =
      ⟨typeASimpleIndex 1 0, mem_typeASimplyConnectedBase_support.mpr (by simp)⟩ := by rfl

/-- Underlying `Fin` index of `DynkinType.rankOneSimpleRoot`. -/
@[grind =]
theorem coe_rankOneSimpleRoot : (rankOneSimpleRoot : Fin (1 * (1 + 1))) = typeASimpleIndex 1 0 :=
  by rfl

/-- The support `(typeASimplyConnectedBase 1).support` of the pinned base of type $A_1$ has a
unique element, `rankOneSimpleRoot`. -/
scoped instance instUniqueTypeASimplyConnectedBaseSupportOne :
    Unique (typeASimplyConnectedBase 1).support where
  default := rankOneSimpleRoot
  uniq s := by
    ext
    have hs : (s.1 : ℕ) < 1 := mem_typeASimplyConnectedBase_support.mp s.2
    simp only [coe_rankOneSimpleRoot, typeASimpleIndex_val, Fin.val_zero]
    omega

/-- The default element of `(typeASimplyConnectedBase 1).support` is `rankOneSimpleRoot`. -/
@[simp, grind =]
theorem default_typeASimplyConnectedBase_support_one :
    (default : (typeASimplyConnectedBase 1).support) = rankOneSimpleRoot := rfl

/-- Every element of `(typeASimplyConnectedBase 1).support` equals `rankOneSimpleRoot`. -/
theorem eq_rankOneSimpleRoot (s : (typeASimplyConnectedBase 1).support) :
    s = rankOneSimpleRoot := Subsingleton.elim s rankOneSimpleRoot

/-- Every element of `(typeASimplyConnectedBase 1).support` coerces to `typeASimpleIndex 1 0`. -/
@[simp, grind =]
theorem coe_mem_typeASimplyConnectedBase_support_one
    (s : (typeASimplyConnectedBase 1).support) :
    (s : Fin (1 * (1 + 1))) = typeASimpleIndex 1 0 := by
  rw [eq_rankOneSimpleRoot s, coe_rankOneSimpleRoot]

/-- Every entry of the rank-one Cartan matrix `CartanMatrix.A 1` equals `2`. -/
@[simp, grind =]
theorem cartanMatrix_A_one_apply (i j : Fin 1) : CartanMatrix.A 1 i j = 2 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  exact congrFun (CartanMatrix.A_diag 1) 0

/-- Every simple root in `(typeASimplyConnectedBase 1).support` has character vector
`fun _ ↦ (2 : ℤ)` in the fundamental-weight basis `Fin 1 → ℤ`. -/
theorem root_typeASimplyConnectedBase_support_one
    (s : (typeASimplyConnectedBase 1).support) :
    (typeASimplyConnectedRootDatum 1).root s = fun _ ↦ (2 : ℤ) := by
  rw [coe_mem_typeASimplyConnectedBase_support_one s, root_typeASimpleIndex]
  funext k
  exact cartanMatrix_A_one_apply 0 k

/-- Every simple coroot in `(typeASimplyConnectedBase 1).support` is the standard basis vector
`Pi.single 0 1` in `Fin 1 → ℤ`. -/
theorem coroot_typeASimplyConnectedBase_support_one
    (s : (typeASimplyConnectedBase 1).support) :
    (typeASimplyConnectedRootDatum 1).coroot s = Pi.single 0 1 := by
  rw [coe_mem_typeASimplyConnectedBase_support_one s, coroot_typeASimpleIndex]

/-- Pairing any weight `wt : Fin 1 → ℤ` against the unique simple coroot of $A_1$ extracts its
`0`-th coordinate `wt 0`. -/
theorem pairing_coroot_typeASimplyConnectedBase_support_one
    (wt : Fin 1 → ℤ) (s : (typeASimplyConnectedBase 1).support) :
    (typeASimplyConnectedRootDatum 1).toLinearMap wt
      ((typeASimplyConnectedRootDatum 1).coroot s) = wt 0 := by
  rw [coroot_typeASimplyConnectedBase_support_one, toLinearMap_typeASimplyConnectedRootDatum,
    dotProduct_single, mul_one]

end DynkinType

namespace NormalCrystal

open TauCeti.NormalCrystal TauCeti.DynkinType PaperLib.DynkinType

/-! ### Standard rank-one normal crystal $\mathcal{B}(m)$ -/

/-- The standard highest-weight normal crystal $\mathcal{B}(m)$ on `Fin (m + 1)` over the pinned
simply connected root datum of type $A_1$, with weight $\mathrm{wt}(i) = m - 2 i$, string lengths
$\varepsilon(i) = i$ and $\varphi(i) = m - i$, raising operator $\tilde{e}(i) = i - 1$ for $i > 0$,
and lowering operator $\tilde{f}(i) = i + 1$ for $i < m$. -/
def rankOneStd (m : ℕ) :
    NormalCrystal (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) (Fin (m + 1)) where
  wt i := fun _ ↦ (m : ℤ) - 2 * (i : ℕ)
  e _ i := if h : 0 < (i : ℕ) then some ⟨(i : ℕ) - 1, by omega⟩ else none
  f _ i := if h : (i : ℕ) < m then some ⟨(i : ℕ) + 1, by omega⟩ else none
  ε _ i := (i : ℕ)
  φ _ i := m - (i : ℕ)
  f_eq_some_iff {s x y} := by
    constructor <;> intro h <;> split_ifs at h with hx
    · obtain rfl := Option.some.inj h
      have hpos : 0 < ((⟨(x : ℕ) + 1, by omega⟩ : Fin (m + 1)) : ℕ) := by simp
      rw [dite_eq_left hpos, Option.some.injEq]
      exact Fin.ext (by simp)
    · obtain rfl := Option.some.inj h
      have := y.isLt
      have hlt : ((⟨(y : ℕ) - 1, by omega⟩ : Fin (m + 1)) : ℕ) < m := by simp; omega
      rw [dite_eq_left hlt, Option.some.injEq]
      exact Fin.ext (by simp; omega)
  wt_of_e_eq_some {s x y} h := by
    split_ifs at h with hx
    · obtain rfl := Option.some.inj h
      rw [root_typeASimplyConnectedBase_support_one]
      funext k
      simp only [Pi.add_apply]; omega
  ε_eq_zero_iff {s x} := by
    split_ifs with hx
    · exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
  ε_of_e_eq_some {s x y} h := by
    split_ifs at h with hx
    · obtain rfl := Option.some.inj h; dsimp only; omega
  φ_eq_zero_iff {s x} := by
    have := x.isLt
    split_ifs with hx
    · exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
  φ_sub_ε s x := by
    rw [pairing_coroot_typeASimplyConnectedBase_support_one]
    have := x.isLt; omega

/-- Weight of element $i \in \mathcal{B}(m)$ is the constant vector $m - 2 i$. -/
@[simp, grind =]
theorem rankOneStd_wt (m : ℕ) (i : Fin (m + 1)) :
    (rankOneStd m).wt i = fun _ ↦ (m : ℤ) - 2 * (i : ℕ) := by rfl

/-- Coordinate value of `(rankOneStd m).wt i` at $k \in \mathrm{Fin}\ 1$. -/
theorem rankOneStd_wt_apply (m : ℕ) (i : Fin (m + 1)) (k : Fin 1) :
    (rankOneStd m).wt i k = (m : ℤ) - 2 * (i : ℕ) := by rfl

/-- Raising operator $\tilde{e}$ on $\mathcal{B}(m)$ decreases $i$ by $1$ when $i > 0$. -/
@[simp, grind =]
theorem rankOneStd_e (m : ℕ) (s : (typeASimplyConnectedBase 1).support) (i : Fin (m + 1)) :
    (rankOneStd m).e s i =
      if h : 0 < (i : ℕ) then some ⟨(i : ℕ) - 1, by omega⟩ else none := by rfl

/-- Lowering operator $\tilde{f}$ on $\mathcal{B}(m)$ increases $i$ by $1$ when $i < m$. -/
@[simp, grind =]
theorem rankOneStd_f (m : ℕ) (s : (typeASimplyConnectedBase 1).support) (i : Fin (m + 1)) :
    (rankOneStd m).f s i =
      if h : (i : ℕ) < m then some ⟨(i : ℕ) + 1, by omega⟩ else none := by rfl

/-- Raising string length $\varepsilon(i) = i$ in $\mathcal{B}(m)$. -/
@[simp, grind =]
theorem rankOneStd_ε (m : ℕ) (s : (typeASimplyConnectedBase 1).support) (i : Fin (m + 1)) :
    (rankOneStd m).ε s i = (i : ℕ) := by rfl

/-- Lowering string length $\varphi(i) = m - i$ in $\mathcal{B}(m)$. -/
@[simp, grind =]
theorem rankOneStd_φ (m : ℕ) (s : (typeASimplyConnectedBase 1).support) (i : Fin (m + 1)) :
    (rankOneStd m).φ s i = m - (i : ℕ) := by rfl

/-! ### Extremal elements, connectedness, and self-duality of $\mathcal{B}(m)$ -/

/-- An element of $\mathcal{B}(m)$ is killed by $\tilde{e}$ if and only if it is the highest-weight
element `0`. -/
theorem rankOneStd_e_eq_none_iff (m : ℕ) (s : (typeASimplyConnectedBase 1).support)
    (x : Fin (m + 1)) :
    (rankOneStd m).e s x = none ↔ x = 0 := by
  rw [← (rankOneStd m).ε_eq_zero_iff, rankOneStd_ε, Fin.ext_iff, Fin.val_zero]

/-- An element of $\mathcal{B}(m)$ is highest-weight (annihilated by all raising operators) if and
only if it equals `0`. -/
theorem rankOneStd_highest_iff (m : ℕ) (x : Fin (m + 1)) :
    (∀ s, (rankOneStd m).e s x = none) ↔ x = 0 :=
  ⟨fun h ↦ (rankOneStd_e_eq_none_iff m default x).mp (h default),
    fun hx s ↦ (rankOneStd_e_eq_none_iff m s x).mpr hx⟩

/-- An element of $\mathcal{B}(m)$ is killed by $\tilde{f}$ if and only if it is the lowest-weight
element `Fin.last m`. -/
theorem rankOneStd_f_eq_none_iff (m : ℕ) (s : (typeASimplyConnectedBase 1).support)
    (x : Fin (m + 1)) :
    (rankOneStd m).f s x = none ↔ x = Fin.last m := by
  rw [← (rankOneStd m).φ_eq_zero_iff, rankOneStd_φ, Fin.ext_iff, Fin.val_last]
  have := x.isLt; omega

/-- An element of $\mathcal{B}(m)$ is lowest-weight (annihilated by all lowering operators) if and
only if it equals `Fin.last m`. -/
theorem rankOneStd_lowest_iff (m : ℕ) (x : Fin (m + 1)) :
    (∀ s, (rankOneStd m).f s x = none) ↔ x = Fin.last m :=
  ⟨fun h ↦ (rankOneStd_f_eq_none_iff m default x).mp (h default),
    fun hx s ↦ (rankOneStd_f_eq_none_iff m s x).mpr hx⟩

/-- The highest-weight element `0` of $\mathcal{B}(m)$ has weight $m$. -/
theorem rankOneStd_wt_zero (m : ℕ) (k : Fin 1) : (rankOneStd m).wt 0 k = m := by
  rw [rankOneStd_wt_apply, Fin.val_zero]; omega

/-- The lowest-weight element `Fin.last m` of $\mathcal{B}(m)$ has weight $-m$. -/
theorem rankOneStd_wt_last (m : ℕ) (k : Fin 1) :
    (rankOneStd m).wt (Fin.last m) k = -(m : ℤ) := by
  rw [rankOneStd_wt_apply, Fin.val_last]; omega

/-- Iterated lowering from `0` reaches every element of $\mathcal{B}(m)$:
$\tilde{f}^k(0) = k$ for $0 \le k \le m$. -/
theorem rankOneStd_fIter_zero (m : ℕ) (s : (typeASimplyConnectedBase 1).support)
    {k : ℕ} (hk : k ≤ m) :
    (rankOneStd m).fIter s k 0 = some ⟨k, by omega⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fIter_succ', ih (by omega), Option.bind_some, rankOneStd_f]
    have hlt : ((⟨k, by omega⟩ : Fin (m + 1)) : ℕ) < m := by simp; omega
    exact dite_eq_left hlt

/-- Consecutive elements $k$ and $k + 1$ in $\mathcal{B}(m)$ are adjacent in its crystal graph. -/
theorem rankOneStd_graph_adj_succ (m : ℕ) {k : ℕ} (hk : k < m) :
    (rankOneStd m).graph.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  refine (rankOneStd m).graph_adj_of_f_eq_some (i := default) ?_
  rw [rankOneStd_f]
  exact dite_eq_left hk

private lemma reachable_zero_rankOneStd (m : ℕ) :
    ∀ k : ℕ, (hk : k ≤ m) → (rankOneStd m).graph.Reachable 0 ⟨k, by omega⟩
  | 0, _ => SimpleGraph.Reachable.rfl
  | k + 1, hk =>
    (reachable_zero_rankOneStd m k (by omega)).trans
      (rankOneStd_graph_adj_succ m (by omega)).reachable

/-- The standard rank-one normal crystal $\mathcal{B}(m)$ has a connected crystal graph. -/
theorem connected_graph_rankOneStd (m : ℕ) : (rankOneStd m).graph.Connected where
  preconnected x y :=
    (reachable_zero_rankOneStd m x (Nat.lt_succ_iff.mp x.isLt)).symm.trans
      (reachable_zero_rankOneStd m y (Nat.lt_succ_iff.mp y.isLt))
  nonempty := ⟨0⟩

/-- Explicit self-duality strict crystal isomorphism
$\xi_m : \mathcal{B}(m)^\vee \xrightarrow{\sim} \mathcal{B}(m)$ induced by `Fin.revPerm`
($i \mapsto m - i$). -/
def rankOneStdDualIso (m : ℕ) : StrictIso (rankOneStd m).dual (rankOneStd m) where
  toEquiv := Fin.revPerm
  wt_toFun i := by
    funext k
    have hi := i.isLt
    rw [Equiv.toFun_as_coe, Fin.revPerm_apply, dual_wt, Pi.neg_apply,
      rankOneStd_wt_apply, rankOneStd_wt_apply, Fin.val_rev]
    omega
  e_toFun s i := by
    have hi := i.isLt
    rw [Equiv.toFun_as_coe, Fin.revPerm_apply, dual_e, rankOneStd_e, rankOneStd_f]
    by_cases h : (i : ℕ) < m
    · have hpos : 0 < (i.rev : ℕ) := by rw [Fin.val_rev]; omega
      rw [dite_eq_left h, dite_eq_left hpos, Option.map_some, Option.some.injEq, Fin.revPerm_apply]
      exact Fin.ext (by simp only [Fin.val_rev]; omega)
    · have hzero : ¬ 0 < (i.rev : ℕ) := by rw [Fin.val_rev]; omega
      rw [dite_eq_right h, dite_eq_right hzero, Option.map_none]

/-- Underlying equivalence of `rankOneStdDualIso m` is `Fin.revPerm`. -/
theorem rankOneStdDualIso_def (m : ℕ) : (rankOneStdDualIso m).toEquiv = Fin.revPerm := by rfl

/-- Forward action of `rankOneStdDualIso m` sends $i \mapsto i.\mathrm{rev}$. -/
@[simp, grind =]
theorem rankOneStdDualIso_apply (m : ℕ) (i : Fin (m + 1)) : rankOneStdDualIso m i = i.rev := by rfl

/-- Inverse action of `rankOneStdDualIso m` sends $i \mapsto i.\mathrm{rev}$. -/
@[simp, grind =]
theorem rankOneStdDualIso_symm_apply (m : ℕ) (i : Fin (m + 1)) :
    (rankOneStdDualIso m).symm i = i.rev := by
  apply EquivLike.injective (rankOneStdDualIso m)
  rw [StrictIso.apply_symm_apply, rankOneStdDualIso_apply, Fin.rev_rev]

/-- Natural-number value of `rankOneStdDualIso m i` is $m - i$. -/
theorem val_rankOneStdDualIso_apply (m : ℕ) (i : Fin (m + 1)) :
    (rankOneStdDualIso m i : ℕ) = m - (i : ℕ) := by
  rw [rankOneStdDualIso_apply, Fin.val_rev]; omega

/-! ### Crystal Clebsch–Gordan strict isomorphism -/

/-- Explicit piecewise-linear Clebsch–Gordan equivalence $\Phi_{m, n}$ (with inverse
$\Psi_{m, n}$) between the disjoint union of summands
$\bigsqcup_{j = 0}^{\min(m, n)} \{0, \dots, m + n - 2 j\}$ and `Fin (m + 1) × Fin (n + 1)`. -/
def rankOneClebschGordanEquiv (m n : ℕ) :
    (Σ j : Fin (min m n + 1), Fin (m + n - 2 * (j : ℕ) + 1)) ≃ Fin (m + 1) × Fin (n + 1) where
  toFun p :=
    if h : (p.2 : ℕ) ≤ m - (p.1 : ℕ) then
      (⟨(p.2 : ℕ), by omega⟩, ⟨(p.1 : ℕ), by have := p.1.isLt; omega⟩)
    else
      (⟨m - (p.1 : ℕ), by omega⟩,
        ⟨(p.2 : ℕ) + 2 * (p.1 : ℕ) - m, by have := p.1.isLt; have := p.2.isLt; omega⟩)
  invFun q :=
    ⟨⟨min (q.2 : ℕ) (m - (q.1 : ℕ)), by have := q.2.isLt; omega⟩,
      ⟨(q.1 : ℕ) + (q.2 : ℕ) - min (q.2 : ℕ) (m - (q.1 : ℕ)), by
        have := q.1.isLt; have := q.2.isLt; dsimp only; omega⟩⟩
  left_inv := fun ⟨j, k⟩ ↦ by
    have hj : (j : ℕ) ≤ m ∧ (j : ℕ) ≤ n := Nat.le_min.mp (Nat.lt_succ_iff.mp j.isLt)
    have hk : (k : ℕ) < m + n - 2 * (j : ℕ) + 1 := k.isLt
    by_cases h : (k : ℕ) ≤ m - (j : ℕ)
    · dsimp only
      rw [dite_eq_left h]
      have hfst : min (j : ℕ) (m - (k : ℕ)) = (j : ℕ) := by omega
      exact Sigma.ext (Fin.ext hfst)
        ((Fin.heq_ext_iff (by dsimp only; rw [hfst])).mpr (by dsimp only; omega))
    · dsimp only
      rw [dite_eq_right h]
      have hfst : min ((k : ℕ) + 2 * (j : ℕ) - m) (m - (m - (j : ℕ))) = (j : ℕ) := by omega
      exact Sigma.ext (Fin.ext hfst)
        ((Fin.heq_ext_iff (by dsimp only; rw [hfst])).mpr (by dsimp only; omega))
  right_inv := fun ⟨a, b⟩ ↦ by
    have ha := a.isLt
    have hb := b.isLt
    dsimp only
    split_ifs with h <;>
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- Evaluation of `rankOneClebschGordanEquiv m n` on the first branch $k \le m - j$. -/
@[simp, grind =]
theorem rankOneClebschGordanEquiv_apply_of_le (m n : ℕ) (j : Fin (min m n + 1))
    (k : Fin (m + n - 2 * (j : ℕ) + 1)) (h : (k : ℕ) ≤ m - (j : ℕ)) :
    rankOneClebschGordanEquiv m n ⟨j, k⟩ =
      (⟨(k : ℕ), by omega⟩, ⟨(j : ℕ), by have := j.isLt; omega⟩) :=
  dite_eq_left h

/-- Evaluation of `rankOneClebschGordanEquiv m n` on the second branch $m - j < k$. -/
@[simp, grind =]
theorem rankOneClebschGordanEquiv_apply_of_lt (m n : ℕ) (j : Fin (min m n + 1))
    (k : Fin (m + n - 2 * (j : ℕ) + 1)) (h : m - (j : ℕ) < (k : ℕ)) :
    rankOneClebschGordanEquiv m n ⟨j, k⟩ =
      (⟨m - (j : ℕ), by omega⟩,
        ⟨(k : ℕ) + 2 * (j : ℕ) - m, by have := j.isLt; have := k.isLt; omega⟩) :=
  dite_eq_right h.not_ge

/-- Piecewise-linear formula for `rankOneClebschGordanEquiv m n ⟨j, k⟩`. -/
theorem rankOneClebschGordanEquiv_apply (m n : ℕ) (j : Fin (min m n + 1))
    (k : Fin (m + n - 2 * (j : ℕ) + 1)) :
    rankOneClebschGordanEquiv m n ⟨j, k⟩ =
      if h : (k : ℕ) ≤ m - (j : ℕ) then
        (⟨(k : ℕ), by omega⟩, ⟨(j : ℕ), by have := j.isLt; omega⟩)
      else
        (⟨m - (j : ℕ), by omega⟩,
          ⟨(k : ℕ) + 2 * (j : ℕ) - m, by have := j.isLt; have := k.isLt; omega⟩) := by rfl

/-- Explicit inverse formula $\Psi_{m, n}(a, b) = (\min(b, m - a), a + b - \min(b, m - a))$. -/
@[simp, grind =]
theorem rankOneClebschGordanEquiv_symm_apply (m n : ℕ) (q : Fin (m + 1) × Fin (n + 1)) :
    (rankOneClebschGordanEquiv m n).symm q =
      ⟨⟨min (q.2 : ℕ) (m - (q.1 : ℕ)), by have := q.2.isLt; omega⟩,
        ⟨(q.1 : ℕ) + (q.2 : ℕ) - min (q.2 : ℕ) (m - (q.1 : ℕ)), by
          have := q.1.isLt; have := q.2.isLt; dsimp only; omega⟩⟩ := by rfl

/-- Strict crystal isomorphism $\Phi_{m, n}$ decomposing the tensor product crystal
$\mathcal{B}(m) \otimes \mathcal{B}(n)$ into the direct sum
$\bigoplus_{j = 0}^{\min(m, n)} \mathcal{B}(m + n - 2 j)$. -/
def rankOneClebschGordanIso (m n : ℕ) :
    StrictIso
      (sigma fun j : Fin (min m n + 1) ↦ rankOneStd (m + n - 2 * (j : ℕ)))
      ((rankOneStd m).tensor (rankOneStd n)) where
  toEquiv := rankOneClebschGordanEquiv m n
  wt_toFun := fun ⟨j, k⟩ ↦ by
    have hj := j.isLt
    have hk := k.isLt
    funext idx
    rw [Equiv.toFun_as_coe, sigma_wt, rankOneStd_wt_apply, tensor_wt, Pi.add_apply]
    by_cases h : (k : ℕ) ≤ m - (j : ℕ)
    · rw [rankOneClebschGordanEquiv_apply_of_le m n j k h,
        rankOneStd_wt_apply, rankOneStd_wt_apply]
      dsimp only; omega
    · rw [rankOneClebschGordanEquiv_apply_of_lt m n j k (Nat.lt_of_not_ge h),
        rankOneStd_wt_apply, rankOneStd_wt_apply]
      dsimp only; omega
  e_toFun := fun s ⟨j, k⟩ ↦ by
    have hj := j.isLt
    have hk := k.isLt
    rw [Equiv.toFun_as_coe, sigma_e, Option.map_map, rankOneStd_e]
    by_cases hk0 : (k : ℕ) = 0
    · have hle : (k : ℕ) ≤ m - (j : ℕ) := by omega
      have hn : ¬ 0 < (k : ℕ) := by omega
      rw [dite_eq_right hn, Option.map_none, rankOneClebschGordanEquiv_apply_of_le m n j k hle]
      have htie : (rankOneStd n).ε s ⟨(j : ℕ), by omega⟩ ≤
          (rankOneStd m).φ s ⟨(k : ℕ), by omega⟩ := by
        rw [rankOneStd_ε, rankOneStd_φ]; dsimp only; omega
      rw [tensor_e_of_le htie, rankOneStd_e]
      have hn' : ¬ 0 < ((⟨(k : ℕ), by omega⟩ : Fin (m + 1)) : ℕ) := by dsimp only; omega
      rw [dite_eq_right hn', Option.map_none]
    · have hkpos : 0 < (k : ℕ) := by omega
      rw [dite_eq_left hkpos, Option.map_some, Function.comp_apply]
      by_cases hle : (k : ℕ) ≤ m - (j : ℕ)
      · have hle' : ((⟨(k : ℕ) - 1, by omega⟩ : Fin (m + n - 2 * (j : ℕ) + 1)) : ℕ) ≤
            m - (j : ℕ) := by dsimp only; omega
        rw [rankOneClebschGordanEquiv_apply_of_le m n j k hle,
          rankOneClebschGordanEquiv_apply_of_le m n j _ hle']
        have htie : (rankOneStd n).ε s ⟨(j : ℕ), by omega⟩ ≤
            (rankOneStd m).φ s ⟨(k : ℕ), by omega⟩ := by
          rw [rankOneStd_ε, rankOneStd_φ]; dsimp only; omega
        rw [tensor_e_of_le htie, rankOneStd_e, dite_eq_left hkpos, Option.map_some]
      · rw [rankOneClebschGordanEquiv_apply_of_lt m n j k (Nat.lt_of_not_ge hle)]
        have hgt : (rankOneStd m).φ s ⟨m - (j : ℕ), by omega⟩ <
            (rankOneStd n).ε s ⟨(k : ℕ) + 2 * (j : ℕ) - m, by omega⟩ := by
          rw [rankOneStd_φ, rankOneStd_ε]; dsimp only; omega
        rw [tensor_e_of_lt hgt, rankOneStd_e]
        have hbpos : 0 < ((⟨(k : ℕ) + 2 * (j : ℕ) - m, by omega⟩ : Fin (n + 1)) : ℕ) := by
          dsimp only; omega
        rw [dite_eq_left hbpos, Option.map_some, Option.some.injEq]
        by_cases heq : (k : ℕ) = m - (j : ℕ) + 1
        · have hle' : ((⟨(k : ℕ) - 1, by omega⟩ : Fin (m + n - 2 * (j : ℕ) + 1)) : ℕ) ≤
              m - (j : ℕ) := by dsimp only; omega
          rw [rankOneClebschGordanEquiv_apply_of_le m n j _ hle']
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        · have hgt' : m - (j : ℕ) <
              ((⟨(k : ℕ) - 1, by omega⟩ : Fin (m + n - 2 * (j : ℕ) + 1)) : ℕ) := by
            dsimp only; omega
          rw [rankOneClebschGordanEquiv_apply_of_lt m n j _ hgt']
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

/-- Underlying equivalence of `rankOneClebschGordanIso m n` is `rankOneClebschGordanEquiv m n`. -/
theorem rankOneClebschGordanIso_def (m n : ℕ) :
    (rankOneClebschGordanIso m n).toEquiv = rankOneClebschGordanEquiv m n := by rfl

/-- Coercion of `rankOneClebschGordanIso m n` as a function equals `rankOneClebschGordanEquiv m n`.
-/
@[simp, grind =]
theorem coe_rankOneClebschGordanIso (m n : ℕ) :
    ⇑(rankOneClebschGordanIso m n) = rankOneClebschGordanEquiv m n := by rfl

/-- Inverse of `rankOneClebschGordanIso m n` acts as `(rankOneClebschGordanEquiv m n).symm`. -/
@[simp, grind =]
theorem rankOneClebschGordanIso_symm_apply (m n : ℕ) (q : Fin (m + 1) × Fin (n + 1)) :
    (rankOneClebschGordanIso m n).symm q = (rankOneClebschGordanEquiv m n).symm q := by
  apply EquivLike.injective (rankOneClebschGordanIso m n)
  rw [StrictIso.apply_symm_apply, coe_rankOneClebschGordanIso, Equiv.apply_symm_apply]

/-- On highest-weight elements $(j, 0)$, the Clebsch–Gordan isomorphism evaluates to $(0, j)$. -/
theorem rankOneClebschGordanIso_apply_zero (m n : ℕ) (j : Fin (min m n + 1)) :
    rankOneClebschGordanIso m n ⟨j, 0⟩ = (0, ⟨(j : ℕ), by have := j.isLt; omega⟩) := by
  rw [coe_rankOneClebschGordanIso, rankOneClebschGordanEquiv_apply_of_le m n j 0 (by simp)]
  rfl

/-- An element $p \in \mathcal{B}(m) \otimes \mathcal{B}(n)$ is killed by $\tilde{e}$ at `s` if and
only if $p.1 = 0$ and $(p.2 : \mathbb{N}) \le m$. -/
@[simp]
theorem tensor_rankOneStd_e_eq_none_iff (m n : ℕ) (s : (typeASimplyConnectedBase 1).support)
    (p : Fin (m + 1) × Fin (n + 1)) :
    ((rankOneStd m).tensor (rankOneStd n)).e s p = none ↔ p.1 = 0 ∧ (p.2 : ℕ) ≤ m := by
  rw [← ((rankOneStd m).tensor (rankOneStd n)).ε_eq_zero_iff, tensor_ε,
    rankOneStd_ε, rankOneStd_ε, rankOneStd_φ, Fin.ext_iff, Fin.val_zero]
  have := p.1.isLt; omega

/-- The highest-weight elements of $\mathcal{B}(m) \otimes \mathcal{B}(n)$ are precisely the pairs
$(0, b)$ with $(b : \mathbb{N}) \le m$ (hence $0 \le b \le \min(m, n)$). -/
theorem tensor_rankOneStd_highest_iff (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    (∀ s, ((rankOneStd m).tensor (rankOneStd n)).e s p = none) ↔
      p.1 = 0 ∧ (p.2 : ℕ) ≤ m :=
  ⟨fun h ↦ (tensor_rankOneStd_e_eq_none_iff m n default p).mp (h default),
    fun hp s ↦ (tensor_rankOneStd_e_eq_none_iff m n s p).mpr hp⟩

private lemma sigma_rankOneStd_reachable_iff (m n : ℕ)
    (x y : Σ j : Fin (min m n + 1), Fin (m + n - 2 * (j : ℕ) + 1)) :
    (sigma fun j : Fin (min m n + 1) ↦ rankOneStd (m + n - 2 * (j : ℕ))).graph.Reachable x y ↔
      x.1 = y.1 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v z hadj _ ih =>
      refine Eq.trans ?_ ih
      rcases u with ⟨ju, ku⟩
      rcases v with ⟨jv, kv⟩
      dsimp only
      obtain ⟨s, he | he⟩ := (sigma fun j : Fin (min m n + 1) ↦
        rankOneStd (m + n - 2 * (j : ℕ))).graph_adj_iff.mp hadj
      · rw [sigma_e, Option.map_eq_some_iff] at he
        obtain ⟨_, _, heq⟩ := he
        exact congrArg Sigma.fst heq
      · rw [sigma_e, Option.map_eq_some_iff] at he
        obtain ⟨_, _, heq⟩ := he
        exact (congrArg Sigma.fst heq).symm
  · obtain ⟨jx, kx⟩ := x
    obtain ⟨jy, ky⟩ := y
    dsimp only
    rintro rfl
    have hreach := (connected_graph_rankOneStd (m + n - 2 * (jx : ℕ))).preconnected kx ky
    simpa only [StrictHom.coe_toGraphHom, StrictHom.sigmaMk_apply] using
      hreach.map
        (StrictHom.sigmaMk (fun j : Fin (min m n + 1) ↦ rankOneStd (m + n - 2 * (j : ℕ)))
          jx).toGraphHom

/-- Two elements of $\mathcal{B}(m) \otimes \mathcal{B}(n)$ lie in the same connected component of
the crystal graph if and only if they have the same Clebsch–Gordan summand index
$\min(b, m - a)$. -/
theorem tensor_rankOneStd_reachable_iff (m n : ℕ) (p q : Fin (m + 1) × Fin (n + 1)) :
    ((rankOneStd m).tensor (rankOneStd n)).graph.Reachable p q ↔
      ((rankOneClebschGordanEquiv m n).symm p).1 = ((rankOneClebschGordanEquiv m n).symm q).1 := by
  rw [← (rankOneClebschGordanIso m n).symm.toGraphIso.reachable_iff]
  simpa only [StrictIso.coe_toGraphIso, rankOneClebschGordanIso_symm_apply] using
    sigma_rankOneStd_reachable_iff m n ((rankOneClebschGordanEquiv m n).symm p)
      ((rankOneClebschGordanEquiv m n).symm q)

/-- The vertex support of the connected component of $(0, j)$ ($j \le \min(m, n)$) in
$\mathcal{B}(m) \otimes \mathcal{B}(n)$ is the image of the $j$-th summand under
$\Phi_{m, n}$. -/
theorem connectedComponent_tensor_rankOneStd_supp (m n : ℕ) (j : Fin (min m n + 1)) :
    (((rankOneStd m).tensor (rankOneStd n)).graph.connectedComponentMk
      (0, ⟨(j : ℕ), by have := j.isLt; omega⟩)).supp =
      Set.range (fun k : Fin (m + n - 2 * (j : ℕ) + 1) ↦
        rankOneClebschGordanIso m n ⟨j, k⟩) := by
  ext p
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm, tensor_rankOneStd_reachable_iff]
  have hj : ((rankOneClebschGordanEquiv m n).symm
      (0, (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (n + 1)))).1 = j := by
    ext
    rw [rankOneClebschGordanEquiv_symm_apply]; dsimp only
    rw [Fin.val_zero]; have := j.isLt; omega
  rw [hj]
  constructor
  · intro hp
    obtain ⟨⟨i, k⟩, hpk⟩ := (rankOneClebschGordanEquiv m n).surjective p
    subst hpk
    rw [Equiv.symm_apply_apply] at hp
    dsimp only at hp; subst hp
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    rw [coe_rankOneClebschGordanIso, Equiv.symm_apply_apply]

/-- Canonical bijection between the connected components of
$\mathcal{B}(m) \otimes \mathcal{B}(n)$ and `Fin (min m n + 1)`, sending `j` to the connected
component of the highest-weight element `(0, j)`. -/
def tensorRankOneStdComponentEquiv (m n : ℕ) :
    Fin (min m n + 1) ≃ ((rankOneStd m).tensor (rankOneStd n)).graph.ConnectedComponent where
  toFun j :=
    ((rankOneStd m).tensor (rankOneStd n)).graph.connectedComponentMk
      (0, ⟨(j : ℕ), by have := j.isLt; omega⟩)
  invFun :=
    SimpleGraph.ConnectedComponent.lift
      (fun p ↦ ((rankOneClebschGordanEquiv m n).symm p).1)
      (fun u v w _ ↦ (tensor_rankOneStd_reachable_iff m n u v).mp ⟨w⟩)
  left_inv j := by
    dsimp only [SimpleGraph.ConnectedComponent.lift_mk]
    ext
    rw [rankOneClebschGordanEquiv_symm_apply]; dsimp only
    rw [Fin.val_zero]; have := j.isLt; omega
  right_inv C := by
    refine C.ind fun p ↦ ?_
    dsimp only [SimpleGraph.ConnectedComponent.lift_mk]
    rw [SimpleGraph.ConnectedComponent.eq, tensor_rankOneStd_reachable_iff]
    ext
    rw [rankOneClebschGordanEquiv_symm_apply]; dsimp only
    rw [Fin.val_zero]; have := (((rankOneClebschGordanEquiv m n).symm p).1).isLt; omega

/-- Forward action of `tensorRankOneStdComponentEquiv m n` sends `j` to the connected component
of `(0, j)`. -/
@[simp]
theorem tensorRankOneStdComponentEquiv_apply (m n : ℕ) (j : Fin (min m n + 1)) :
    tensorRankOneStdComponentEquiv m n j =
      ((rankOneStd m).tensor (rankOneStd n)).graph.connectedComponentMk
        (0, ⟨(j : ℕ), by have := j.isLt; omega⟩) := by rfl

/-- Inverse of `tensorRankOneStdComponentEquiv m n` extracts the Clebsch–Gordan summand index
of a component representative. -/
@[simp]
theorem tensorRankOneStdComponentEquiv_symm_mk (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    (tensorRankOneStdComponentEquiv m n).symm
      (((rankOneStd m).tensor (rankOneStd n)).graph.connectedComponentMk p) =
      ((rankOneClebschGordanEquiv m n).symm p).1 := by rfl

/-! ### Henriques–Kamnitzer crystal commutor vs. naive Cartesian flip -/

/-- Reindexing equivalence between the Clebsch–Gordan summands of
$\mathcal{B}(m) \otimes \mathcal{B}(n)$ and those of $\mathcal{B}(n) \otimes \mathcal{B}(m)$
along $\min(m, n) = \min(n, m)$ and $m + n - 2 j = n + m - 2 j$. -/
def sigmaRankOneStdCommEquiv (m n : ℕ) :
    (Σ j : Fin (min m n + 1), Fin (m + n - 2 * (j : ℕ) + 1)) ≃
      (Σ j : Fin (min n m + 1), Fin (n + m - 2 * (j : ℕ) + 1)) where
  toFun p :=
    ⟨Fin.cast (by rw [Nat.min_comm]) p.1, Fin.cast (by rw [Fin.val_cast]; omega) p.2⟩
  invFun q :=
    ⟨Fin.cast (by rw [Nat.min_comm]) q.1, Fin.cast (by rw [Fin.val_cast]; omega) q.2⟩
  left_inv := fun ⟨j, k⟩ ↦ by ext <;> simp
  right_inv := fun ⟨j, k⟩ ↦ by ext <;> simp

/-- Evaluation of `sigmaRankOneStdCommEquiv m n` on `(j, k)`. -/
@[simp, grind =]
theorem sigmaRankOneStdCommEquiv_apply (m n : ℕ) (j : Fin (min m n + 1))
    (k : Fin (m + n - 2 * (j : ℕ) + 1)) :
    sigmaRankOneStdCommEquiv m n ⟨j, k⟩ =
      ⟨Fin.cast (by rw [Nat.min_comm]) j, Fin.cast (by rw [Fin.val_cast]; omega) k⟩ := by rfl

/-- Strict crystal isomorphism reindexing the direct sum of Clebsch–Gordan summands under swap of
$m$ and $n$. -/
def sigmaRankOneStdCommIso (m n : ℕ) :
    StrictIso
      (sigma fun j : Fin (min m n + 1) ↦ rankOneStd (m + n - 2 * (j : ℕ)))
      (sigma fun j : Fin (min n m + 1) ↦ rankOneStd (n + m - 2 * (j : ℕ))) where
  toEquiv := sigmaRankOneStdCommEquiv m n
  wt_toFun := fun ⟨j, k⟩ ↦ by
    funext idx
    rw [Equiv.toFun_as_coe, sigmaRankOneStdCommEquiv_apply, sigma_wt, sigma_wt,
      rankOneStd_wt_apply, rankOneStd_wt_apply]
    have hj : (Fin.cast (by rw [Nat.min_comm] : min m n + 1 = min n m + 1) j : ℕ) = (j : ℕ) :=
      Fin.val_cast _ _
    have hk : ((Fin.cast (by rw [Fin.val_cast]; omega) k :
        Fin (n + m - 2 * (Fin.cast (by rw [Nat.min_comm]) j : ℕ) + 1)) : ℕ) = (k : ℕ) :=
      Fin.val_cast _ _
    omega
  e_toFun := fun s ⟨j, k⟩ ↦ by
    rw [Equiv.toFun_as_coe, sigmaRankOneStdCommEquiv_apply, sigma_e, sigma_e,
      rankOneStd_e, rankOneStd_e, Option.map_map]
    by_cases hk : 0 < (k : ℕ)
    · have hk' : 0 < ((Fin.cast (by rw [Fin.val_cast]; omega) k :
          Fin (n + m - 2 * (Fin.cast (by rw [Nat.min_comm]) j : ℕ) + 1)) : ℕ) := by
        rw [Fin.val_cast]; exact hk
      rw [dite_eq_left hk, dite_eq_left hk', Option.map_some, Option.map_some]; rfl
    · have hk' : ¬ 0 < ((Fin.cast (by rw [Fin.val_cast]; omega) k :
          Fin (n + m - 2 * (Fin.cast (by rw [Nat.min_comm]) j : ℕ) + 1)) : ℕ) := by
        rw [Fin.val_cast]; exact hk
      rw [dite_eq_right hk, dite_eq_right hk', Option.map_none, Option.map_none]

/-- Coercion of `sigmaRankOneStdCommIso m n` as a function equals `sigmaRankOneStdCommEquiv m n`.
-/
@[simp, grind =]
theorem coe_sigmaRankOneStdCommIso (m n : ℕ) :
    ⇑(sigmaRankOneStdCommIso m n) = sigmaRankOneStdCommEquiv m n := by rfl

/-- The Henriques–Kamnitzer crystal commutor
$\sigma_{m, n} \coloneqq \Phi_{n, m} \circ \Psi_{m, n} :
\mathcal{B}(m) \otimes \mathcal{B}(n) \xrightarrow{\sim} \mathcal{B}(n) \otimes \mathcal{B}(m)$
as a strict isomorphism of normal crystals. -/
def rankOneCommutor (m n : ℕ) :
    StrictIso ((rankOneStd m).tensor (rankOneStd n)) ((rankOneStd n).tensor (rankOneStd m)) :=
  ((rankOneClebschGordanIso m n).symm.trans (sigmaRankOneStdCommIso m n)).trans
    (rankOneClebschGordanIso n m)

/-- Unfolding `rankOneCommutor m n`. -/
theorem rankOneCommutor_def (m n : ℕ) :
    rankOneCommutor m n =
      ((rankOneClebschGordanIso m n).symm.trans (sigmaRankOneStdCommIso m n)).trans
        (rankOneClebschGordanIso n m) := by rfl

/-- Explicit piecewise-linear evaluation formula for `rankOneCommutor m n`. -/
theorem rankOneCommutor_apply (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    rankOneCommutor m n p =
      rankOneClebschGordanEquiv n m
        (sigmaRankOneStdCommEquiv m n ((rankOneClebschGordanEquiv m n).symm p)) := by
  rw [rankOneCommutor_def, StrictIso.trans_apply, StrictIso.trans_apply,
    coe_rankOneClebschGordanIso, coe_sigmaRankOneStdCommIso, rankOneClebschGordanIso_symm_apply]

/-- Action of the crystal commutor along a Clebsch–Gordan element $\Phi_{m, n}(j, k)$. -/
@[simp]
theorem rankOneCommutor_apply_clebschGordan (m n : ℕ) (j : Fin (min m n + 1))
    (k : Fin (m + n - 2 * (j : ℕ) + 1)) :
    rankOneCommutor m n (rankOneClebschGordanEquiv m n ⟨j, k⟩) =
      rankOneClebschGordanEquiv n m
        ⟨Fin.cast (by rw [Nat.min_comm]) j, Fin.cast (by rw [Fin.val_cast]; omega) k⟩ := by
  rw [rankOneCommutor_apply, Equiv.symm_apply_apply, sigmaRankOneStdCommEquiv_apply]

/-- Pointwise involution law $\sigma_{n, m}(\sigma_{m, n}(p)) = p$. -/
@[simp, grind =]
theorem rankOneCommutor_apply_rankOneCommutor (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    rankOneCommutor n m (rankOneCommutor m n p) = p := by
  obtain ⟨⟨j, k⟩, rfl⟩ := (rankOneClebschGordanEquiv m n).surjective p
  rw [rankOneCommutor_apply_clebschGordan, rankOneCommutor_apply_clebschGordan]
  exact congrArg (rankOneClebschGordanEquiv m n) (by ext <;> simp)

/-- Coboundary involution law for the crystal commutor:
$\sigma_{n, m} \circ \sigma_{m, n} = \mathrm{id}_{\mathcal{B}(m) \otimes \mathcal{B}(n)}$. -/
@[simp]
theorem rankOneCommutor_trans (m n : ℕ) :
    (rankOneCommutor m n).trans (rankOneCommutor n m) =
      StrictIso.refl ((rankOneStd m).tensor (rankOneStd n)) := by
  refine StrictIso.ext fun p ↦ ?_
  rw [StrictIso.trans_apply, StrictIso.refl_apply, rankOneCommutor_apply_rankOneCommutor]

/-- The inverse strict isomorphism of `rankOneCommutor m n` is `rankOneCommutor n m`. -/
@[simp]
theorem rankOneCommutor_symm (m n : ℕ) :
    (rankOneCommutor m n).symm = rankOneCommutor n m := by
  refine StrictIso.ext fun p ↦ ?_
  apply EquivLike.injective (rankOneCommutor m n)
  rw [StrictIso.apply_symm_apply, rankOneCommutor_apply_rankOneCommutor]

/-- The crystal commutor sends each highest-weight element $(0, j)$ ($0 \le j \le \min(m, n)$) to
$(0, j)$. -/
@[simp]
theorem rankOneCommutor_apply_highest (m n : ℕ) {j : ℕ} (hj : j ≤ min m n) :
    rankOneCommutor m n (0, ⟨j, by omega⟩) = (0, ⟨j, by omega⟩) := by
  have heq : ((0 : Fin (m + 1)), (⟨j, by omega⟩ : Fin (n + 1))) =
      rankOneClebschGordanEquiv m n ⟨⟨j, by omega⟩, 0⟩ := by
    rw [rankOneClebschGordanEquiv_apply_of_le m n ⟨j, by omega⟩ 0 (by simp)]; rfl
  rw [heq, rankOneCommutor_apply_clebschGordan]
  have hcast0 :
      (Fin.cast (by rw [Fin.val_cast]; omega)
        (0 : Fin (m + n - 2 * (⟨j, by omega⟩ : Fin (min m n + 1)) + 1)) :
        Fin (n + m - 2 * (Fin.cast (by rw [Nat.min_comm])
          (⟨j, by omega⟩ : Fin (min m n + 1)) : ℕ) + 1)) = 0 := rfl
  rw [hcast0, rankOneClebschGordanEquiv_apply_of_le n m _ 0 (by simp)]; rfl

/-- Whenever $1 \le m$ and $1 \le n$, the naive Cartesian flip `Prod.swap` fails to commute with
the Kashiwara raising operator $\tilde{e}$ at `(0, 1)`: `(0, 1)` is killed by $\tilde{e}$ in
$\mathcal{B}(m) \otimes \mathcal{B}(n)$, whereas its flip `(1, 0)` raises to `(0, 0)` in
$\mathcal{B}(n) \otimes \mathcal{B}(m)$. -/
theorem not_commute_e_swap_rankOneStd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : (typeASimplyConnectedBase 1).support) :
    ((rankOneStd n).tensor (rankOneStd m)).e s
        (Prod.swap ((0 : Fin (m + 1)), (⟨1, by omega⟩ : Fin (n + 1)))) ≠
      (((rankOneStd m).tensor (rankOneStd n)).e s
        ((0 : Fin (m + 1)), (⟨1, by omega⟩ : Fin (n + 1)))).map Prod.swap := by
  have he₁ : ((rankOneStd m).tensor (rankOneStd n)).e s
      ((0 : Fin (m + 1)), (⟨1, by omega⟩ : Fin (n + 1))) = none :=
    (tensor_rankOneStd_e_eq_none_iff m n s _).mpr ⟨rfl, hm⟩
  have hle : (rankOneStd m).ε s (0 : Fin (m + 1)) ≤
      (rankOneStd n).φ s (⟨1, by omega⟩ : Fin (n + 1)) := by
    rw [rankOneStd_ε, rankOneStd_φ]; simp
  have he₂ : ((rankOneStd n).tensor (rankOneStd m)).e s
      ((⟨1, by omega⟩ : Fin (n + 1)), (0 : Fin (m + 1))) = some (0, 0) := by
    rw [tensor_e_of_le hle, rankOneStd_e]
    have hpos : 0 < ((⟨1, by omega⟩ : Fin (n + 1)) : ℕ) := by simp
    rw [dite_eq_left hpos, Option.map_some]; rfl
  rw [Prod.swap_prod_mk, he₁, he₂, Option.map_none]
  exact Option.some_ne_none _

/-- Whenever $1 \le m$ and $1 \le n$, the naive Cartesian flip `Prod.swap` also fails to commute
with the Kashiwara lowering operator $\tilde{f}$ (specifically at `(m - 1, n)`). -/
theorem not_commute_f_swap_rankOneStd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : (typeASimplyConnectedBase 1).support) :
    ((rankOneStd n).tensor (rankOneStd m)).f s
        (Prod.swap ((⟨m - 1, by omega⟩ : Fin (m + 1)), Fin.last n)) ≠
      (((rankOneStd m).tensor (rankOneStd n)).f s
        ((⟨m - 1, by omega⟩ : Fin (m + 1)), Fin.last n)).map Prod.swap := by
  have hle₁ : (rankOneStd m).φ s (⟨m - 1, by omega⟩ : Fin (m + 1)) ≤
      (rankOneStd n).ε s (Fin.last n) := by
    rw [rankOneStd_φ, rankOneStd_ε, Fin.val_last]; dsimp only; omega
  have hf₁ : ((rankOneStd m).tensor (rankOneStd n)).f s
      ((⟨m - 1, by omega⟩ : Fin (m + 1)), Fin.last n) = none := by
    rw [tensor_f_of_le hle₁, (rankOneStd_f_eq_none_iff n s (Fin.last n)).mpr rfl, Option.map_none]
  have hle₂ : (rankOneStd n).φ s (Fin.last n) ≤
      (rankOneStd m).ε s (⟨m - 1, by omega⟩ : Fin (m + 1)) := by
    rw [rankOneStd_φ, rankOneStd_ε, Fin.val_last]; dsimp only; omega
  have hf₂ : ((rankOneStd n).tensor (rankOneStd m)).f s
      (Fin.last n, (⟨m - 1, by omega⟩ : Fin (m + 1))) = some (Fin.last n, Fin.last m) := by
    rw [tensor_f_of_le hle₂, rankOneStd_f]
    have hlt : ((⟨m - 1, by omega⟩ : Fin (m + 1)) : ℕ) < m := by dsimp only; omega
    rw [dite_eq_left hlt, Option.map_some, Option.some.injEq]
    exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_last]; omega))
  rw [Prod.swap_prod_mk, hf₁, hf₂, Option.map_none]
  exact Option.some_ne_none _

/-- Whenever $1 \le m$ and $1 \le n$, no strict crystal morphism
$\mathcal{B}(m) \otimes \mathcal{B}(n) \to \mathcal{B}(n) \otimes \mathcal{B}(m)$ has underlying
function `Prod.swap`. -/
theorem not_exists_strictHom_coe_eq_swap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ ∃ ψ : StrictHom ((rankOneStd m).tensor (rankOneStd n))
        ((rankOneStd n).tensor (rankOneStd m)), ⇑ψ = Prod.swap := by
  rintro ⟨ψ, hψ⟩
  have he := ψ.e_apply default ((0 : Fin (m + 1)), (⟨1, by omega⟩ : Fin (n + 1)))
  rw [hψ] at he
  exact not_commute_e_swap_rankOneStd hm hn default he

/-- Concrete evaluation on $\mathcal{B}(2) \otimes \mathcal{B}(1)$: the Henriques–Kamnitzer
commutor sends `(1, 1)` to `(0, 2)`. -/
@[simp]
theorem rankOneCommutor_two_one_apply_one_one :
    rankOneCommutor 2 1 ((1 : Fin 3), (1 : Fin 2)) = ((0 : Fin 2), (2 : Fin 3)) := by
  let j₀ : Fin (min 2 1 + 1) := ⟨1, by decide⟩
  let k₀ : Fin (2 + 1 - 2 * (j₀ : ℕ) + 1) := ⟨1, by decide⟩
  have heq : ((1 : Fin 3), (1 : Fin 2)) = rankOneClebschGordanEquiv 2 1 ⟨j₀, k₀⟩ := by
    rw [rankOneClebschGordanEquiv_apply_of_le 2 1 j₀ k₀ (by decide)]; rfl
  rw [heq, rankOneCommutor_apply_clebschGordan]
  let j₁ : Fin (min 1 2 + 1) := Fin.cast (by rw [Nat.min_comm]) j₀
  let k₁ : Fin (1 + 2 - 2 * (j₁ : ℕ) + 1) := Fin.cast (by rw [Fin.val_cast]) k₀
  change rankOneClebschGordanEquiv 1 2 ⟨j₁, k₁⟩ = ((0 : Fin 2), (2 : Fin 3))
  exact rankOneClebschGordanEquiv_apply_of_lt 1 2 j₁ k₁ (by decide)

/-- Non-flip witness on $\mathcal{B}(2) \otimes \mathcal{B}(1)$: `rankOneCommutor 2 1` differs from
`Prod.swap` at `(1, 1)` (where `Prod.swap (1, 1) = (1, 1)` while
`rankOneCommutor 2 1 (1, 1) = (0, 2)`). -/
theorem rankOneCommutor_two_one_apply_one_one_ne_swap :
    rankOneCommutor 2 1 ((1 : Fin 3), (1 : Fin 2)) ≠
      Prod.swap ((1 : Fin 3), (1 : Fin 2)) := by
  rw [rankOneCommutor_two_one_apply_one_one]; decide

/-- Concrete inequality $\sigma_{2, 1}(1, 1) \neq (1, 1)$ in
$\mathcal{B}(1) \otimes \mathcal{B}(2)$. -/
theorem rankOneCommutor_two_one_apply_one_one_ne_one_one :
    rankOneCommutor 2 1 ((1 : Fin 3), (1 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 3)) := by
  rw [rankOneCommutor_two_one_apply_one_one]; decide

/-! ### Crystal formal characters of direct sums and tensor products -/

/-- Clebsch–Gordan identity in `AddMonoidAlgebra ℤ (Fin 1 → ℤ)` for rank-one crystals. -/
theorem formalCharacter_tensor_rankOneStd (m n : ℕ) :
    (rankOneStd m).formalCharacter * (rankOneStd n).formalCharacter =
      ∑ j : Fin (min m n + 1), (rankOneStd (m + n - 2 * (j : ℕ))).formalCharacter := by
  rw [← formalCharacter_tensor, (rankOneClebschGordanIso m n).formalCharacter_eq,
    formalCharacter_sigma]

end NormalCrystal

namespace UqSl2

open TauCeti.UqSl2 TauCeti.DynkinType PaperLib.DynkinType PaperLib.NormalCrystal

/-! ### Multiplicative weight specialization bridge to `UqSl2.LadderModule` -/

/-- The multiplicative monoid homomorphism sending a rank-one character $\lambda$ in
`Multiplicative (Fin 1 → ℤ)` to $[q^{\lambda(0)}] \in \mathbb{Z}[\mathbb{C}]$. -/
noncomputable def rankOneWeightSingleMonoidHom (q : ℂ) [Fact (q ≠ 0)] :
    Multiplicative (Fin 1 → ℤ) →* MonoidAlgebra ℤ ℂ where
  toFun μ := MonoidAlgebra.single (q ^ (Multiplicative.toAdd μ 0)) 1
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' μ ν := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add₀ Fact.out, MonoidAlgebra.single_mul_single,
      one_mul]

/-- Evaluation of `rankOneWeightSingleMonoidHom q` on a multiplicative weight $\mu$. -/
@[simp, grind =]
theorem rankOneWeightSingleMonoidHom_apply (q : ℂ) [Fact (q ≠ 0)]
    (μ : Multiplicative (Fin 1 → ℤ)) :
    rankOneWeightSingleMonoidHom q μ = MonoidAlgebra.single (q ^ (Multiplicative.toAdd μ 0)) 1 :=
  by rfl

/-- The multiplicative weight specialization ring homomorphism
$\mathrm{ev}_q : \mathbb{Z}[X] \to \mathbb{Z}[\mathbb{C}]$ sending
`AddMonoidAlgebra.single μ c` to `MonoidAlgebra.single (q ^ (μ 0)) c`. -/
noncomputable def rankOneWeightEval (q : ℂ) [Fact (q ≠ 0)] :
    AddMonoidAlgebra ℤ (Fin 1 → ℤ) →+* MonoidAlgebra ℤ ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (MonoidAlgebra ℤ ℂ))
    (rankOneWeightSingleMonoidHom q) fun c x ↦ by
      rw [eq_intCast]
      exact Int.cast_commute c (rankOneWeightSingleMonoidHom q x)

/-- Unfolding `UqSl2.rankOneWeightEval q`. -/
theorem rankOneWeightEval_def (q : ℂ) [Fact (q ≠ 0)] :
    rankOneWeightEval q =
      AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (MonoidAlgebra ℤ ℂ))
        (rankOneWeightSingleMonoidHom q) (fun c x ↦ by
          rw [eq_intCast]
          exact Int.cast_commute c (rankOneWeightSingleMonoidHom q x)) := by rfl

/-- Evaluation of `rankOneWeightEval q` on a single monomial `AddMonoidAlgebra.single μ c`. -/
@[simp, grind =]
theorem rankOneWeightEval_single (q : ℂ) [Fact (q ≠ 0)] (μ : Fin 1 → ℤ) (c : ℤ) :
    rankOneWeightEval q (AddMonoidAlgebra.single μ c) = MonoidAlgebra.single (q ^ (μ 0)) c := by
  rw [rankOneWeightEval_def, AddMonoidAlgebra.liftNCRingHom_single,
    rankOneWeightSingleMonoidHom_apply, toAdd_ofAdd, eq_intCast, ← zsmul_eq_mul,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Pushing the crystal formal character $\mathrm{ch}(\mathcal{B}(m))$ forward along
`rankOneWeightEval q` recovers the formal character of the positive type-one ladder module
$L_m^+$ of $U_q(\mathfrak{sl}_2)$ for every $q \in \mathbb{C}^\times$. -/
theorem rankOneWeightEval_formalCharacter_rankOneStd (q : ℂ) [Fact (q ≠ 0)] (m : ℕ) :
    rankOneWeightEval q (rankOneStd m).formalCharacter =
      formalCharacter q (LadderModule q m 1) := by
  rw [NormalCrystal.formalCharacter_def, map_sum, formalCharacter_ladderModule]
  simp_rw [rankOneWeightEval_single, rankOneStd_wt_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ MonoidAlgebra.single (q ^ ((m : ℤ) - 2 * (j : ℤ))) (1 : ℤ)) (m + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Crystal proof of the Clebsch–Gordan formal character identity for positive ladder modules
$L_m^+$ and $L_n^+$ at every nonzero parameter $q \in \mathbb{C}^\times$ (including roots of
unity): the product of their formal characters equals the sum of the formal characters of
$L_{m + n - 2 j}^+$ for $0 \le j \le \min(m, n)$. -/
theorem formalCharacter_ladderModule_mul_eq_sum (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) :
    formalCharacter q (LadderModule q m 1) * formalCharacter q (LadderModule q n 1) =
      ∑ j : Fin (min m n + 1), formalCharacter q (LadderModule q (m + n - 2 * (j : ℕ)) 1) := by
  simp_rw [← rankOneWeightEval_formalCharacter_rankOneStd, ← map_mul, ← map_sum,
    formalCharacter_tensor_rankOneStd]

/-- Combined with `formalCharacter_tensor_of_isWeightModule` and `LadderModule.isTypeOne`, the
formal character of the tensor product module $L_m^+ \otimes L_n^+$ decomposes at every nonzero
$q \in \mathbb{C}^\times$ as $\sum_{j = 0}^{\min(m, n)} \mathrm{ch}(L_{m + n - 2 j}^+)$. -/
theorem formalCharacter_tensor_ladderModule_eq_sum (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) :
    formalCharacter q (BialgebraModule.Tensor ℂ (UqSl2 q) (LadderModule q m 1)
        (LadderModule q n 1)) =
      ∑ j : Fin (min m n + 1), formalCharacter q (LadderModule q (m + n - 2 * (j : ℕ)) 1) := by
  rw [formalCharacter_tensor_of_isWeightModule LadderModule.isTypeOne LadderModule.isTypeOne,
    formalCharacter_ladderModule_mul_eq_sum]

/-- Concrete non-vacuity witness: for $m \ge 1$, the standard rank-one crystal $\mathcal{B}(m)$
has a nontrivial underlying carrier and non-identity self-duality map `rankOneStdDualIso m`. -/
theorem nontrivial_rankOneStd_of_pos {m : ℕ} (hm : 0 < m) :
    Nontrivial (Fin (m + 1)) ∧ rankOneStdDualIso m (0 : Fin (m + 1)) ≠ 0 := by
  refine ⟨⟨⟨0, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩⟩, fun h ↦ ?_⟩
  rw [rankOneStdDualIso_apply, Fin.ext_iff, Fin.val_rev, Fin.val_zero] at h
  omega

end UqSl2

end PaperLib
