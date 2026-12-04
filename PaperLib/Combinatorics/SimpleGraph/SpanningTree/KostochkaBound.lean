module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.SimpleGraph.SpanningTree.OneOutDigraph
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Kostochka's Spanning-Tree Lower Bound

For any connected finite simple graph `G` on `n = |V|` vertices with minimum degree at least
`d ≥ 2`, Kostochka's spanning-tree lower bound shows that the number of spanning trees
`Nat.card G.SpanningTree` is at least the vertex-degree product `∏ v, d_G(v)` times a
subexponential factor `exp (-C * ((log d)^2 / d) * n)` for a universal constant `C > 0`
(here proved explicitly with `C = 32`). Combined with the upper bound
`PaperLib.SimpleGraph.natCard_spanningTree_le_prod_div_pred`, this gives two-sided bounds on the
number of spanning trees of high-minimum-degree connected graphs under standard Lean axioms.

## Proof overview

1. **Functional loopless digraphs and cycle decomposition**: for any 1-out-directed choice
   `D : OneOutChoice G`, every connected component of `D.toSimpleGraph` contains a unique periodic
   cycle of length at least `2`, and the number of connected components equals
   `∑ v periodic, 1 / minPeriod D.target v`.
2. **Cycle counting and Markov bound**: for any fixed vertex `v` and period `k ≥ 2`, varying the
   outgoing choice at `D.target^[k - 1] v` yields an injection showing that at most
   `|OneOutChoice G| / d` choices have `v` periodic of minimal period `k`. Summing over `v` and
   `2 ≤ k ≤ d` and bounding the harmonic sum by `Real.log d` gives an average component count at
   most `((1 + Real.log d) / d) * n`, so at least half of all choices in `OneOutChoice G` have at
   most `M' = min ⌊2 (1 + log d) / d * n⌋ ⌊n / 2⌋` connected components.
3. **Cycle-breaking forests and spanning-tree fibers**: deleting the outgoing edge from one chosen
   periodic root per component produces an acyclic subgraph `F ≤ G` with the same connected
   components. Each `D` is determined by `F` together with the root and its outgoing target in each
   component, giving a fiber bound `∏ K, |K|^2 ≤ (n / c)^(2 c)` by AM-GM. Extending `F` to a
   spanning tree `T` of `G` and counting `(c - 1)`-edge deletions from `T` bounds the good choices
   by `Nat.card G.SpanningTree * ∑_{c=1}^{M'} C(n - 1, c - 1) * (n / c)^(2 c)`.
4. **Elementary analytic estimate**: bounding `C(n - 1, c - 1) ≤ (e * n / c)^c`, monotonicity of
   `x ↦ x * (1 + 3 * log (n / x))` on `(0, n / 2]`, and `log n ≤ (15 / 4) * ((log d)^2 / d) * n`
   yields the explicit constant `C = 32`.

## Main declarations

- `PaperLib.SimpleGraph.kostochkaConst`, `PaperLib.SimpleGraph.kostochkaConst_def`,
  `PaperLib.SimpleGraph.kostochkaConst_pos`
- `PaperLib.SimpleGraph.kostochka_spanningTree_lower_bound_explicit`
- `PaperLib.SimpleGraph.kostochka_spanningTree_lower_bound`
- `PaperLib.SimpleGraph.kostochka_spanningTree_bounds_explicit`
- `PaperLib.SimpleGraph.kostochka_spanningTree_bounds`
- `PaperLib.SimpleGraph.kostochka_spanningTree_bounds_top_fin_three`

## References

- N. Alon, "The number of spanning trees in regular graphs," *Random Structures and Algorithms*,
  Wiley, 1990, `doi:10.1002/rsa.3240010204`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
- P. Dankelmann and R. C. Entringer, "Average distance, minimum degree, and spanning trees,"
  *Journal of Graph Theory*, Wiley, 2000,
  `doi:10.1002/(sici)1097-0118(200001)33:1<1::aid-jgt1>3.0.co;2-l`.
- R. Diestel, *Graph Theory*, Springer, 2025, `doi:10.1007/978-3-662-70107-2`.
- J. R. Griggs and M. Wu, "Spanning trees in graphs of minimum degree 4 or 5,"
  *Discrete Mathematics*, Elsevier, 1992, `doi:10.1016/0012-365x(92)90331-9`.
- A. V. Kostochka, "The number of spanning trees in graphs with a given degree sequence,"
  *Random Structures and Algorithms*, Wiley, 1995, `doi:10.1002/rsa.3240060214`.
-/

public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Universal explicit constant `C = 32` in Kostochka's spanning-tree lower bound. -/
def kostochkaConst : ℝ := 32

/-- Definitional expansion of `PaperLib.SimpleGraph.kostochkaConst`. -/
theorem kostochkaConst_def : kostochkaConst = 32 := by rfl

/-- The explicit Kostochka constant is strictly positive. -/
@[simp]
theorem kostochkaConst_pos : 0 < kostochkaConst := by
  rw [kostochkaConst_def]; norm_num

/-! ### Functional Loopless Digraphs and Periodic Cycle Decomposition -/

section FunctionalCycles

variable {V : Type*}

/-- A vertex `v` is periodic under `f : V → V` if `f^[k] v = v` for some `k ≥ 1`. -/
private def IsPeriodic (f : V → V) (v : V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ f^[k] v = v

/-- On a finite vertex type, every orbit under `f` eventually hits a periodic vertex. -/
private theorem exists_iterate_isPeriodic [Finite V] (f : V → V) (v : V) :
    ∃ m : ℕ, IsPeriodic f (f^[m] v) := by
  cases nonempty_fintype V
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (Fintype.card V + 1) ↦ f^[m.1] v) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact ⟨i.1, j.1 - i.1, by omega, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt h), heq]⟩
  · exact ⟨j.1, i.1 - j.1, by omega, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt h), heq]⟩

/-- The minimal positive period of a vertex `v` under `f` (or `0` if `v` is not periodic). -/
private noncomputable def minPeriod (f : V → V) (v : V) : ℕ :=
  @dite _ (IsPeriodic f v) (Classical.dec _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

private theorem one_le_minPeriod {f : V → V} {v : V} (hv : IsPeriodic f v) :
    1 ≤ minPeriod f v := by
  simp only [minPeriod, hv, ↓reduceDIte]
  exact (@Nat.find_spec _ (Classical.decPred _) hv).1

private theorem iterate_minPeriod {f : V → V} {v : V} (hv : IsPeriodic f v) :
    f^[minPeriod f v] v = v := by
  simp only [minPeriod, hv, ↓reduceDIte]
  exact (@Nat.find_spec _ (Classical.decPred _) hv).2

private theorem minPeriod_le {f : V → V} {v : V} (hv : IsPeriodic f v) {k : ℕ}
    (hk1 : 1 ≤ k) (hfk : f^[k] v = v) : minPeriod f v ≤ k := by
  simp only [minPeriod, hv, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) hv k ⟨hk1, hfk⟩

private theorem iterate_ne_of_lt_minPeriod {f : V → V} {v : V} (hv : IsPeriodic f v)
    {m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < minPeriod f v) : f^[m] v ≠ v := fun heq ↦ by
  have := minPeriod_le hv hm1 heq; omega

private theorem two_le_minPeriod {f : V → V} {v : V} (hf : ∀ u, f u ≠ u)
    (hv : IsPeriodic f v) : 2 ≤ minPeriod f v := by
  have h1 := one_le_minPeriod hv
  by_contra hlt
  have heq : minPeriod f v = 1 := by omega
  have hfv := iterate_minPeriod hv
  rw [heq, Function.iterate_one] at hfv
  exact hf v hfv

private theorem iterate_inj_lt_minPeriod {f : V → V} {v : V} (hv : IsPeriodic f v)
    {i j : ℕ} (hi : i < minPeriod f v) (hj : j < minPeriod f v)
    (heq : f^[i] v = f^[j] v) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (by omega)
  set k := minPeriod f v
  have hfix : f^[k - j + i] v = v := by
    rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (le_of_lt hj)]
    exact iterate_minPeriod hv
  exact iterate_ne_of_lt_minPeriod hv (by omega) (by omega) hfix

private theorem iterate_mod_minPeriod {f : V → V} {v : V} (hv : IsPeriodic f v) (m : ℕ) :
    f^[m] v = f^[m % minPeriod f v] v := by
  set k := minPeriod f v
  have hmul : ∀ q : ℕ, f^[q * k] v = v := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, iterate_minPeriod hv, ih]
  have hdiv : m % k + (m / k) * k = m := by have := Nat.div_add_mod m k; nlinarith
  conv_lhs => rw [← hdiv]
  rw [Function.iterate_add_apply, hmul]

private theorem exists_iterate_back_of_isPeriodic {f : V → V} {v : V} (hv : IsPeriodic f v)
    (m : ℕ) : ∃ c : ℕ, f^[c] (f^[m] v) = v := by
  set k := minPeriod f v
  have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_minPeriod hv)
  refine ⟨k - m % k, ?_⟩
  rw [iterate_mod_minPeriod hv m, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (le_of_lt (Nat.mod_lt m hk))]
  exact iterate_minPeriod hv

private theorem isPeriodic_apply {f : V → V} {v : V} (hv : IsPeriodic f v) :
    IsPeriodic f (f v) :=
  ⟨minPeriod f v, one_le_minPeriod hv, by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', iterate_minPeriod hv]⟩

private theorem minPeriod_apply {f : V → V} {v : V} (hv : IsPeriodic f v) :
    minPeriod f (f v) = minPeriod f v := by
  have hfv : IsPeriodic f (f v) := isPeriodic_apply hv
  apply le_antisymm
  · exact minPeriod_le hfv (one_le_minPeriod hv) (by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', iterate_minPeriod hv])
  · refine minPeriod_le hv (one_le_minPeriod hfv) ?_
    set k := minPeriod f v
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (one_le_minPeriod hv)
    calc f^[minPeriod f (f v)] v
        = f^[minPeriod f (f v)] (f^[k - 1 + 1] v) := by rw [hk_eq, iterate_minPeriod hv]
      _ = f^[minPeriod f (f v)] (f^[k - 1] (f v)) := by rw [Function.iterate_succ_apply]
      _ = f^[k - 1] (f^[minPeriod f (f v)] (f v)) := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      _ = f^[k - 1] (f v) := by rw [iterate_minPeriod hfv]
      _ = f^[k - 1 + 1] v := (Function.iterate_succ_apply f (k - 1) v).symm
      _ = v := by rw [hk_eq, iterate_minPeriod hv]

private theorem isPeriodic_iterate {f : V → V} {v : V} (hv : IsPeriodic f v) (m : ℕ) :
    IsPeriodic f (f^[m] v) := by
  induction m with
  | zero => exact hv
  | succ m ih => rw [Function.iterate_succ_apply']; exact isPeriodic_apply ih

private theorem minPeriod_iterate {f : V → V} {v : V} (hv : IsPeriodic f v) (m : ℕ) :
    minPeriod f (f^[m] v) = minPeriod f v := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', minPeriod_apply (isPeriodic_iterate hv m), ih]

private theorem reachable_iterate_toSimpleGraph {G : SimpleGraph V} (D : OneOutChoice G)
    (v : V) (m : ℕ) : D.toSimpleGraph.Reachable v (D.target^[m] v) := by
  induction m with
  | zero => exact Reachable.refl v
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Adj.reachable ((D.toSimpleGraph_adj _ _).mpr (.inl rfl)))

private theorem reachable_toSimpleGraph_iff {G : SimpleGraph V} (D : OneOutChoice G) {u v : V} :
    D.toSimpleGraph.Reachable u v ↔ ∃ a b : ℕ, D.target^[a] u = D.target^[b] v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨0, 0, rfl⟩
    | @cons u w v hadj q ih =>
      obtain ⟨a, b, hab⟩ := ih
      rcases (D.toSimpleGraph_adj u w).mp hadj with rfl | rfl
      · exact ⟨a + 1, b, by rw [Function.iterate_succ_apply, hab]⟩
      · cases a with
        | zero =>
          simp only [Function.iterate_zero_apply] at hab
          exact ⟨0, b + 1, by rw [Function.iterate_zero_apply, Function.iterate_succ_apply', hab]⟩
        | succ a' => exact ⟨a', b, by simpa [Function.iterate_succ_apply] using hab⟩
  · rintro ⟨a, b, hab⟩
    exact (reachable_iterate_toSimpleGraph D u a).trans
      (hab ▸ (reachable_iterate_toSimpleGraph D v b).symm)

private theorem exists_iterate_eq_of_reachable_isPeriodic {G : SimpleGraph V}
    (D : OneOutChoice G) {r x : V} (hr : IsPeriodic D.target r)
    (hreach : D.toSimpleGraph.Reachable r x) : ∃ m : ℕ, D.target^[m] x = r := by
  obtain ⟨a, b, hab⟩ := (reachable_toSimpleGraph_iff D).mp hreach
  obtain ⟨c, hc⟩ := exists_iterate_back_of_isPeriodic hr a
  exact ⟨c + b, by rw [Function.iterate_add_apply, ← hab, hc]⟩

private theorem exists_periodic_in_component [Finite V] {G : SimpleGraph V}
    (D : OneOutChoice G) (K : D.toSimpleGraph.ConnectedComponent) :
    ∃ r : V, r ∈ K ∧ IsPeriodic D.target r := by
  obtain ⟨v, hv⟩ := K.exists_rep
  obtain ⟨m, hm⟩ := exists_iterate_isPeriodic D.target v
  exact ⟨D.target^[m] v,
    hv ▸ ConnectedComponent.sound (reachable_iterate_toSimpleGraph D v m).symm, hm⟩

private theorem mem_periodic_comp_iff {G : SimpleGraph V}
    (D : OneOutChoice G) {r : V} (hr : IsPeriodic D.target r) (v : V) :
    (D.toSimpleGraph.Reachable r v ∧ IsPeriodic D.target v) ↔
      ∃ j : Fin (minPeriod D.target r), D.target^[j.1] r = v := by
  constructor
  · rintro ⟨hreach, hv⟩
    obtain ⟨m, hm⟩ := exists_iterate_eq_of_reachable_isPeriodic D hv hreach.symm
    have hlt : m % minPeriod D.target r < minPeriod D.target r :=
      Nat.mod_lt m (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_minPeriod hr))
    exact ⟨⟨m % minPeriod D.target r, hlt⟩, by rw [← iterate_mod_minPeriod hr m, hm]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨reachable_iterate_toSimpleGraph D r j.1, isPeriodic_iterate hr j.1⟩

private theorem ncard_periodic_in_component {G : SimpleGraph V}
    (D : OneOutChoice G) (K : D.toSimpleGraph.ConnectedComponent) {r : V}
    (hrK : r ∈ K) (hr : IsPeriodic D.target r) :
    ({v : V | v ∈ K ∧ IsPeriodic D.target v}).ncard = minPeriod D.target r := by
  classical
  have hcomp : ∀ v : V, v ∈ K ↔ D.toSimpleGraph.Reachable r v := fun v ↦ by
    have hr_eq : D.toSimpleGraph.connectedComponentMk r = K := hrK
    rw [← hr_eq]
    exact ⟨fun hv ↦ ConnectedComponent.exact hv.symm, fun h ↦ ConnectedComponent.sound h.symm⟩
  have hset : {v : V | v ∈ K ∧ IsPeriodic D.target v} =
      (fun j : Fin (minPeriod D.target r) ↦ D.target^[j.1] r) '' Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, hcomp,
      mem_periodic_comp_iff D hr v]
  rw [hset, Set.ncard_image_of_injective _ (fun i j hij ↦
    Fin.ext (iterate_inj_lt_minPeriod hr i.2 j.2 hij)), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The number of connected components of `D.toSimpleGraph` equals the sum of
`1 / minPeriod D.target v` over all periodic vertices `v`. -/
private theorem natCard_connectedComponent_eq_sum_inv_minPeriod [Fintype V] {G : SimpleGraph V}
    (D : OneOutChoice G) [DecidablePred (IsPeriodic D.target)] :
    (Nat.card D.toSimpleGraph.ConnectedComponent : ℝ) =
      ∑ v ∈ Finset.univ.filter (IsPeriodic D.target),
        (1 : ℝ) / (minPeriod D.target v : ℝ) := by
  classical
  let _ : Fintype D.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hpart : ∀ K : D.toSimpleGraph.ConnectedComponent,
      ∑ v ∈ (Finset.univ.filter (IsPeriodic D.target)).filter
          (fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K),
        (1 : ℝ) / (minPeriod D.target v : ℝ) = 1 := by
    intro K
    obtain ⟨r, hrK, hr⟩ := exists_periodic_in_component D K
    have hper_eq : ∀ v ∈ (Finset.univ.filter (IsPeriodic D.target)).filter
        (fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K),
        minPeriod D.target v = minPeriod D.target r := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hreach : D.toSimpleGraph.Reachable r v :=
        ConnectedComponent.exact
          ((hrK : D.toSimpleGraph.connectedComponentMk r = K).trans hv.2.symm)
      obtain ⟨j, rfl⟩ := (mem_periodic_comp_iff D hr v).mp ⟨hreach, hv.1⟩
      exact minPeriod_iterate hr j.1
    have hcard : ((Finset.univ.filter (IsPeriodic D.target)).filter
        (fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K)).card =
        minPeriod D.target r := by
      rw [← ncard_periodic_in_component D K hrK hr, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hper_eq v hv], Finset.sum_const, hcard,
      nsmul_eq_mul]
    have hpos : (minPeriod D.target r : ℝ) ≠ 0 := by
      exact_mod_cast (by have := one_le_minPeriod hr; omega : minPeriod D.target r ≠ 0)
    field_simp [hpos]
  calc (Fintype.card D.toSimpleGraph.ConnectedComponent : ℝ)
      = ∑ K : D.toSimpleGraph.ConnectedComponent,
          ∑ v ∈ (Finset.univ.filter (IsPeriodic D.target)).filter
              (fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K),
            (1 : ℝ) / (minPeriod D.target v : ℝ) := by
        simp_rw [hpart]; simp
    _ = ∑ v ∈ Finset.univ.filter (IsPeriodic D.target), (1 : ℝ) / (minPeriod D.target v : ℝ) :=
        Finset.sum_fiberwise_of_maps_to (g := D.toSimpleGraph.connectedComponentMk)
          (fun _ _ ↦ Finset.mem_univ _) _

private theorem two_mul_natCard_connectedComponent_le [Fintype V] {G : SimpleGraph V}
    (D : OneOutChoice G) :
    2 * Nat.card D.toSimpleGraph.ConnectedComponent ≤ Fintype.card V := by
  classical
  let _ : Fintype D.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hpart : ∀ K : D.toSimpleGraph.ConnectedComponent,
      2 ≤ (Finset.univ.filter fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K).card := by
    intro K
    obtain ⟨r, hrK, hr⟩ := exists_periodic_in_component D K
    have hsub : {v : V | v ∈ K ∧ IsPeriodic D.target v} ⊆
        {v : V | D.toSimpleGraph.connectedComponentMk v = K} := fun _ hv ↦ hv.1
    calc 2 ≤ minPeriod D.target r := two_le_minPeriod D.target_ne hr
      _ = ({v : V | v ∈ K ∧ IsPeriodic D.target v}).ncard :=
          (ncard_periodic_in_component D K hrK hr).symm
      _ ≤ ({v : V | D.toSimpleGraph.connectedComponentMk v = K}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (Finset.univ.filter fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K).card := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext v; simp
  calc 2 * Fintype.card D.toSimpleGraph.ConnectedComponent
      = ∑ _K : D.toSimpleGraph.ConnectedComponent, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ K : D.toSimpleGraph.ConnectedComponent,
          (Finset.univ.filter fun v : V ↦ D.toSimpleGraph.connectedComponentMk v = K).card :=
        Finset.sum_le_sum fun K _ ↦ hpart K
    _ = Fintype.card V := by
        rw [← Finset.card_univ (α := V)]
        exact (Finset.card_eq_sum_card_fiberwise (f := D.toSimpleGraph.connectedComponentMk)
          fun _ _ ↦ Finset.mem_univ _).symm

private theorem one_le_natCard_connectedComponent [Finite V] [Nonempty V] {G : SimpleGraph V}
    (D : OneOutChoice G) : 1 ≤ Nat.card D.toSimpleGraph.ConnectedComponent := by
  have : Nonempty D.toSimpleGraph.ConnectedComponent :=
    ⟨D.toSimpleGraph.connectedComponentMk (Classical.arbitrary V)⟩
  exact Nat.card_pos

end FunctionalCycles

/-! ### Cycle Counting and Markov Bound -/

section CycleCounting

variable {V : Type*}

/-- Updating a 1-out-directed choice `D` at a single vertex `w` to a new neighbor `y`. -/
private noncomputable def updateOutChoice {G : SimpleGraph V} (D : OneOutChoice G) (w : V)
    (y : G.neighborSet w) : OneOutChoice G where
  outNeighbor u := by
    classical
    exact if h : u = w then h ▸ y else D.outNeighbor u

private theorem target_updateOutChoice_of_ne {G : SimpleGraph V} (D : OneOutChoice G) {w u : V}
    (y : G.neighborSet w) (hu : u ≠ w) :
    (updateOutChoice D w y).target u = D.target u := by
  classical simp [OneOutChoice.target_def, updateOutChoice, hu]

private theorem outNeighbor_updateOutChoice_self {G : SimpleGraph V} (D : OneOutChoice G)
    (w : V) (y : G.neighborSet w) :
    (updateOutChoice D w y).outNeighbor w = y := by
  classical simp [updateOutChoice]

/-- **Cycle-counting bound**: for any fixed vertex `v` and `k ≥ 2`, the number of 1-out-directed
choices in `G` for which `v` is periodic of minimal period `k` is at most
`|OneOutChoice G| / d`. -/
private theorem mul_ncard_periodEq_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : ∀ u : V, d ≤ (G.neighborSet u).ncard) (v : V) {k : ℕ} (hk : 2 ≤ k) :
    d * ({D : OneOutChoice G | IsPeriodic D.target v ∧ minPeriod D.target v = k}).ncard ≤
      Fintype.card (OneOutChoice G) := by
  classical
  set S : Set (OneOutChoice G) := {D | IsPeriodic D.target v ∧ minPeriod D.target v = k}
  let φ : (Σ D : S, G.neighborSet (D.1.target^[k - 1] v)) → OneOutChoice G :=
    fun ⟨D, y⟩ ↦ updateOutChoice D.1 (D.1.target^[k - 1] v) y
  have hiter_eq : ∀ (D : S) (y : G.neighborSet (D.1.target^[k - 1] v)) (j : ℕ),
      j ≤ k - 1 → (φ ⟨D, y⟩).target^[j] v = D.1.target^[j] v := by
    intro D y j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hDk : minPeriod D.1.target v = k := D.2.2
      have hne : D.1.target^[j] v ≠ D.1.target^[k - 1] v := fun heq ↦ by
        have := iterate_inj_lt_minPeriod D.2.1 (by omega) (by omega) heq; omega
      rw [Function.iterate_succ_apply', ih (by omega),
        target_updateOutChoice_of_ne D.1 y hne, Function.iterate_succ_apply']
  have hinj : Function.Injective φ := by
    rintro ⟨D₁, y₁⟩ ⟨D₂, y₂⟩ heq
    have hw : D₁.1.target^[k - 1] v = D₂.1.target^[k - 1] v := by
      calc D₁.1.target^[k - 1] v
          = (φ ⟨D₁, y₁⟩).target^[k - 1] v := (hiter_eq D₁ y₁ (k - 1) le_rfl).symm
        _ = (φ ⟨D₂, y₂⟩).target^[k - 1] v := by rw [heq]
        _ = D₂.1.target^[k - 1] v := hiter_eq D₂ y₂ (k - 1) le_rfl
    have hD_eq : D₁ = D₂ := by
      apply Subtype.ext; apply OneOutChoice.ext_target; intro u
      by_cases hu : u = D₁.1.target^[k - 1] v
      · have hstep : ∀ D : S, D.1.target (D.1.target^[k - 1] v) = v := fun D ↦ by
          have hk_eq : k - 1 + 1 = k := by omega
          calc D.1.target (D.1.target^[k - 1] v)
              = D.1.target^[k - 1 + 1] v := (Function.iterate_succ_apply' D.1.target (k - 1) v).symm
            _ = D.1.target^[minPeriod D.1.target v] v := by rw [hk_eq, D.2.2]
            _ = v := iterate_minPeriod D.2.1
        rw [hu, hstep D₁, hw, hstep D₂]
      · have hu2 : u ≠ D₂.1.target^[k - 1] v := hw ▸ hu
        calc D₁.1.target u
            = (φ ⟨D₁, y₁⟩).target u := (target_updateOutChoice_of_ne D₁.1 y₁ hu).symm
          _ = (φ ⟨D₂, y₂⟩).target u := by rw [heq]
          _ = D₂.1.target u := target_updateOutChoice_of_ne D₂.1 y₂ hu2
    subst hD_eq
    have hy : y₁ = y₂ := by
      calc y₁ = (φ ⟨D₁, y₁⟩).outNeighbor (D₁.1.target^[k - 1] v) :=
              (outNeighbor_updateOutChoice_self D₁.1 _ y₁).symm
        _ = (φ ⟨D₁, y₂⟩).outNeighbor (D₁.1.target^[k - 1] v) := by rw [heq]
        _ = y₂ := outNeighbor_updateOutChoice_self D₁.1 _ y₂
    rw [hy]
  rw [← Set.fintypeCard_eq_ncard S]
  calc d * Fintype.card S
      = ∑ _D : S, d := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ D : S, Fintype.card (G.neighborSet (D.1.target^[k - 1] v)) :=
          Finset.sum_le_sum fun D _ ↦ by rw [Set.fintypeCard_eq_ncard]; exact hdeg _
    _ = Fintype.card (Σ D : S, G.neighborSet (D.1.target^[k - 1] v)) := Fintype.card_sigma.symm
    _ ≤ Fintype.card (OneOutChoice G) := Fintype.card_le_of_injective φ hinj

/-- Elementary harmonic-sum bound `∑_{k=2}^{d} 1 / k ≤ log d` for `d ≥ 2`. -/
private theorem harmonic_Icc_two_le_log {d : ℕ} (hd : 2 ≤ d) :
    ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ) ≤ Real.log d := by
  have htelesc : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih (by omega)]; simp
  calc ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 2 d, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hkm_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm_pos)
        rw [Real.log_div hk_pos.ne' hkm_pos.ne', inv_div] at hlog
        have hident : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
          rw [hkm_eq]; field_simp [hk_pos.ne']; ring
        linarith
    _ = Real.log d := htelesc d hd

/-- Expected connected-component bound summed over all 1-out-directed choices. -/
private theorem sum_natCard_connectedComponent_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) :
    ∑ D : OneOutChoice G, (Nat.card D.toSimpleGraph.ConnectedComponent : ℝ) ≤
      ((1 + Real.log d) / (d : ℝ)) * (Fintype.card V : ℝ) *
        (Fintype.card (OneOutChoice G) : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD_bound : ∀ D : OneOutChoice G,
      (Nat.card D.toSimpleGraph.ConnectedComponent : ℝ) ≤
        (Fintype.card V : ℝ) / (d : ℝ) +
          ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ) *
            ((Finset.univ.filter fun v : V ↦
              IsPeriodic D.target v ∧ minPeriod D.target v = k).card : ℝ) := by
    intro D
    rw [natCard_connectedComponent_eq_sum_inv_minPeriod D]
    let P := Finset.univ.filter (fun v : V ↦ IsPeriodic D.target v)
    have hsplit : ∑ v ∈ P, (1 : ℝ) / (minPeriod D.target v : ℝ) =
        (∑ v ∈ P.filter (fun v ↦ d < minPeriod D.target v),
          (1 : ℝ) / (minPeriod D.target v : ℝ)) +
        (∑ v ∈ P.filter (fun v ↦ minPeriod D.target v ≤ d),
          (1 : ℝ) / (minPeriod D.target v : ℝ)) := by
      simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not P
        (fun v ↦ d < minPeriod D.target v) (fun v ↦ (1 : ℝ) / (minPeriod D.target v : ℝ))).symm
    change ∑ v ∈ P, (1 : ℝ) / (minPeriod D.target v : ℝ) ≤ _
    rw [hsplit]
    apply add_le_add
    · calc ∑ v ∈ P.filter (fun v ↦ d < minPeriod D.target v),
              (1 : ℝ) / (minPeriod D.target v : ℝ)
          ≤ ∑ _v ∈ P.filter (fun v ↦ d < minPeriod D.target v), (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ one_div_le_one_div_of_le hd_pos
              (by exact_mod_cast le_of_lt (Finset.mem_filter.mp hv).2)
        _ ≤ (Fintype.card V : ℝ) / (d : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hd_pos.le
    · have hmaps : ∀ v ∈ P.filter (fun v ↦ minPeriod D.target v ≤ d),
          minPeriod D.target v ∈ Finset.Icc 2 d := fun v hv ↦ by
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_Icc.mpr
          ⟨two_le_minPeriod D.target_ne (Finset.mem_filter.mp hv'.1).2, hv'.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hfilt : (P.filter (fun v ↦ minPeriod D.target v ≤ d)).filter
          (fun v ↦ minPeriod D.target v = k) =
          Finset.univ.filter (fun v : V ↦
            IsPeriodic D.target v ∧ minPeriod D.target v = k) := by
        ext v; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ (Finset.mem_Icc.mp hk).2⟩, h2⟩⟩
      rw [hfilt, Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2.2],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ D : OneOutChoice G, (Nat.card D.toSimpleGraph.ConnectedComponent : ℝ)
      ≤ ∑ D : OneOutChoice G, ((Fintype.card V : ℝ) / (d : ℝ) +
          ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ) *
            ((Finset.univ.filter fun v : V ↦
              IsPeriodic D.target v ∧ minPeriod D.target v = k).card : ℝ)) :=
        Finset.sum_le_sum fun D _ ↦ hD_bound D
    _ = (Fintype.card (OneOutChoice G) : ℝ) * ((Fintype.card V : ℝ) / (d : ℝ)) +
          ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ) *
            ∑ v : V, ((Finset.univ.filter fun D : OneOutChoice G ↦
              IsPeriodic D.target v ∧ minPeriod D.target v = k).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_comm
    _ ≤ (Fintype.card (OneOutChoice G) : ℝ) * ((Fintype.card V : ℝ) / (d : ℝ)) +
          ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ) *
            ((Fintype.card V : ℝ) * ((Fintype.card (OneOutChoice G) : ℝ) / (d : ℝ))) := by
        gcongr with k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        calc ∑ v : V, ((Finset.univ.filter fun D : OneOutChoice G ↦
                IsPeriodic D.target v ∧ minPeriod D.target v = k).card : ℝ)
            ≤ ∑ _v : V, ((Fintype.card (OneOutChoice G) : ℝ) / (d : ℝ)) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              rw [le_div_iff₀ hd_pos, mul_comm]
              have hcard : (Finset.univ.filter fun D : OneOutChoice G ↦
                  IsPeriodic D.target v ∧ minPeriod D.target v = k).card =
                  ({D : OneOutChoice G |
                    IsPeriodic D.target v ∧ minPeriod D.target v = k}).ncard := by
                rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
                congr 1; ext D; simp
              rw [hcard]; exact_mod_cast mul_ncard_periodEq_le hdeg v hk2
          _ = (Fintype.card V : ℝ) * ((Fintype.card (OneOutChoice G) : ℝ) / (d : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (1 + ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ)) / (d : ℝ) *
          (Fintype.card V : ℝ) * (Fintype.card (OneOutChoice G) : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ ((1 + Real.log d) / (d : ℝ)) * (Fintype.card V : ℝ) *
          (Fintype.card (OneOutChoice G) : ℝ) := by
        have hharm := harmonic_Icc_two_le_log hd
        have hfac : 0 ≤ (Fintype.card V : ℝ) * (Fintype.card (OneOutChoice G) : ℝ) := by positivity
        have hdiv : (1 + ∑ k ∈ Finset.Icc 2 d, (1 : ℝ) / (k : ℝ)) / (d : ℝ) ≤
            (1 + Real.log d) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hd_pos.le
        nlinarith

/-- **Markov counting bound**: at least half of all 1-out-directed choices have at most
`min ⌊2 (1 + log d) / d * n⌋ (n / 2)` connected components. -/
private theorem markov_good_choices_ge [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) :
    (Fintype.card (OneOutChoice G) : ℝ) / 2 ≤
      (({D : OneOutChoice G | Nat.card D.toSimpleGraph.ConnectedComponent ≤
          min (Nat.floor (2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ)))
            (Fintype.card V / 2)}).ncard : ℝ) := by
  classical
  set M := Nat.floor (2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ))
  set M' := min M (Fintype.card V / 2)
  set Sgood := Finset.univ.filter fun D : OneOutChoice G ↦
    Nat.card D.toSimpleGraph.ConnectedComponent ≤ M'
  set Sbad := Finset.univ.filter fun D : OneOutChoice G ↦
    M < Nat.card D.toSimpleGraph.ConnectedComponent
  have hncard_eq : ({D : OneOutChoice G |
      Nat.card D.toSimpleGraph.ConnectedComponent ≤ M'}).ncard = Sgood.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext D; simp [Sgood]
  rw [hncard_eq]
  have hSgood_eq : Sgood = Finset.univ.filter fun D : OneOutChoice G ↦
      Nat.card D.toSimpleGraph.ConnectedComponent ≤ M := by
    ext D
    simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and, M', le_min_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have := two_mul_natCard_connectedComponent_le D; omega⟩⟩
  have hsum_card : Sgood.card + Sbad.card = Fintype.card (OneOutChoice G) := by
    have hdisj : Disjoint Sgood Sbad := by
      rw [hSgood_eq, Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : Sgood ∪ Sbad = Finset.univ := by
      ext D; simp only [hSgood_eq, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact le_or_gt _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hMlt : 2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ) < ((M + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hbad : ((M + 1 : ℕ) : ℝ) * (Sbad.card : ℝ) ≤
      ((1 + Real.log d) / (d : ℝ)) * (Fintype.card V : ℝ) *
        (Fintype.card (OneOutChoice G) : ℝ) := by
    calc ((M + 1 : ℕ) : ℝ) * (Sbad.card : ℝ)
        = ∑ _D ∈ Sbad, ((M + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ D ∈ Sbad, (Nat.card D.toSimpleGraph.ConnectedComponent : ℝ) :=
          Finset.sum_le_sum fun D hD ↦ by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp hD).2
      _ ≤ ∑ D : OneOutChoice G, (Nat.card D.toSimpleGraph.ConnectedComponent : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ ≤ ((1 + Real.log d) / (d : ℝ)) * (Fintype.card V : ℝ) *
            (Fintype.card (OneOutChoice G) : ℝ) :=
          sum_natCard_connectedComponent_le hd hdeg
  have hbad2 : 2 * (Sbad.card : ℝ) ≤ (Fintype.card (OneOutChoice G) : ℝ) := by
    have hmul : ((M + 1 : ℕ) : ℝ) * (2 * (Sbad.card : ℝ)) ≤
        ((M + 1 : ℕ) : ℝ) * (Fintype.card (OneOutChoice G) : ℝ) := by
      have _hcard_nonneg : (0 : ℝ) ≤ (Fintype.card (OneOutChoice G) : ℝ) := by positivity
      have hring : 2 * (((1 + Real.log d) / (d : ℝ)) * (Fintype.card V : ℝ)) =
          2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ) := by ring
      have _h1 : 2 * (((1 + Real.log d) / (d : ℝ)) * (Fintype.card V : ℝ)) ≤
          ((M + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    exact le_of_mul_le_mul_left hmul hMpos
  have hsum_real : (Sgood.card : ℝ) + (Sbad.card : ℝ) = (Fintype.card (OneOutChoice G) : ℝ) := by
    exact_mod_cast hsum_card
  linarith

end CycleCounting

/-! ### Cycle-Breaking Forests and Spanning-Tree Fiber Bounds -/

section CycleBreaking

variable {V : Type*}

/-- Choose a canonical periodic root vertex in each connected component of `D.toSimpleGraph`. -/
private noncomputable def compRoot [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    (K : D.toSimpleGraph.ConnectedComponent) : V :=
  (exists_periodic_in_component D K).choose

private theorem compRoot_mem [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    (K : D.toSimpleGraph.ConnectedComponent) : compRoot D K ∈ K :=
  (exists_periodic_in_component D K).choose_spec.1

private theorem compRoot_isPeriodic [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    (K : D.toSimpleGraph.ConnectedComponent) : IsPeriodic D.target (compRoot D K) :=
  (exists_periodic_in_component D K).choose_spec.2

/-- The chosen root in the connected component of `u`. -/
private noncomputable def rootOf [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) (u : V) : V :=
  compRoot D (D.toSimpleGraph.connectedComponentMk u)

private theorem rootOf_eq_of_reachable [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    {u v : V} (h : D.toSimpleGraph.Reachable u v) : rootOf D u = rootOf D v := by
  simp only [rootOf, ConnectedComponent.sound h]

private theorem rootOf_target [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) (u : V) :
    rootOf D (D.target u) = rootOf D u :=
  rootOf_eq_of_reachable D (Adj.reachable ((D.toSimpleGraph_adj _ _).mpr (.inr rfl)))

private theorem exists_iterate_eq_rootOf [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    (u : V) : ∃ m : ℕ, D.target^[m] u = rootOf D u := by
  have hreach : D.toSimpleGraph.Reachable (rootOf D u) u :=
    ConnectedComponent.exact (compRoot_mem D (D.toSimpleGraph.connectedComponentMk u))
  exact exists_iterate_eq_of_reachable_isPeriodic D (compRoot_isPeriodic D _) hreach

/-- Distance in directed `D.target`-steps from `u` to the chosen root `rootOf D u`. -/
private noncomputable def rootHeight [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    (u : V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_iterate_eq_rootOf D u)

private theorem iterate_rootHeight [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) (u : V) :
    D.target^[rootHeight D u] u = rootOf D u :=
  @Nat.find_spec _ (Classical.decPred _) (exists_iterate_eq_rootOf D u)

private theorem rootHeight_le [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) {u : V}
    {m : ℕ} (hm : D.target^[m] u = rootOf D u) : rootHeight D u ≤ m :=
  @Nat.find_min' _ (Classical.decPred _) (exists_iterate_eq_rootOf D u) m hm

private theorem rootHeight_eq_zero_iff [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    (u : V) : rootHeight D u = 0 ↔ u = rootOf D u :=
  ⟨fun h ↦ by simpa [h] using iterate_rootHeight D u,
    fun h ↦ Nat.eq_zero_of_le_zero (rootHeight_le D (by simpa using h))⟩

private theorem rootHeight_target_add_one [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    {u : V} (hu : u ≠ rootOf D u) : rootHeight D (D.target u) + 1 = rootHeight D u := by
  have hpos : 1 ≤ rootHeight D u := by
    have h0 : rootHeight D u ≠ 0 := mt (rootHeight_eq_zero_iff D u).mp hu; omega
  apply le_antisymm
  · have hle : rootHeight D (D.target u) ≤ rootHeight D u - 1 := by
      refine rootHeight_le D ?_
      have hk : rootHeight D u - 1 + 1 = rootHeight D u := Nat.sub_add_cancel hpos
      calc D.target^[rootHeight D u - 1] (D.target u)
          = D.target^[rootHeight D u - 1 + 1] u :=
            (Function.iterate_succ_apply D.target (rootHeight D u - 1) u).symm
        _ = rootOf D u := by rw [hk, iterate_rootHeight D u]
        _ = rootOf D (D.target u) := (rootOf_target D u).symm
    omega
  · exact rootHeight_le D (by
      rw [Function.iterate_succ_apply, iterate_rootHeight D (D.target u), rootOf_target])

/-- The cycle-breaking subgraph of `D.toSimpleGraph` obtained by removing the outgoing arc from
each component root `rootOf D u`. -/
private def breakCycles [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) : SimpleGraph V where
  Adj u v := (u ≠ rootOf D u ∧ D.target u = v) ∨ (v ≠ rootOf D v ∧ D.target v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ h.elim (fun h' ↦ D.target_ne v h'.2) (fun h' ↦ D.target_ne v h'.2)⟩

private theorem breakCycles_le_toSimpleGraph [Finite V] {G : SimpleGraph V}
    (D : OneOutChoice G) : breakCycles D ≤ D.toSimpleGraph := fun _ _ h ↦
  h.elim (fun h' ↦ (D.toSimpleGraph_adj _ _).mpr (.inl h'.2))
    (fun h' ↦ (D.toSimpleGraph_adj _ _).mpr (.inr h'.2))

private theorem breakCycles_le [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) :
    breakCycles D ≤ G :=
  (breakCycles_le_toSimpleGraph D).trans D.toSimpleGraph_le

private theorem breakCycles_reachable_rootOf [Finite V] {G : SimpleGraph V}
    (D : OneOutChoice G) (u : V) : (breakCycles D).Reachable u (rootOf D u) := by
  suffices ∀ h u, rootHeight D u = h → (breakCycles D).Reachable u (rootOf D u) from
    this _ u rfl
  intro h
  induction h with
  | zero => intro u hu; exact (rootHeight_eq_zero_iff D u).mp hu ▸ Reachable.refl u
  | succ k ih =>
    intro u hu
    have hne : u ≠ rootOf D u := fun h0 ↦ by have := (rootHeight_eq_zero_iff D u).mpr h0; omega
    have hr := ih (D.target u) (by have := rootHeight_target_add_one D hne; omega)
    rw [rootOf_target] at hr
    exact (Adj.reachable (Or.inl ⟨hne, rfl⟩)).trans hr

private theorem breakCycles_reachable_iff [Finite V] {G : SimpleGraph V}
    (D : OneOutChoice G) {u v : V} :
    (breakCycles D).Reachable u v ↔ D.toSimpleGraph.Reachable u v := by
  refine ⟨Reachable.mono (breakCycles_le_toSimpleGraph D), fun h ↦ ?_⟩
  have hru := breakCycles_reachable_rootOf D u
  rw [rootOf_eq_of_reachable D h] at hru
  exact hru.trans (breakCycles_reachable_rootOf D v).symm

private theorem natCard_connectedComponent_breakCycles [Finite V] {G : SimpleGraph V}
    (D : OneOutChoice G) :
    Nat.card (breakCycles D).ConnectedComponent =
      Nat.card D.toSimpleGraph.ConnectedComponent := by
  refine Nat.card_congr
    { toFun := ConnectedComponent.lift (fun v ↦ D.toSimpleGraph.connectedComponentMk v)
        (fun _ _ h _ ↦ ConnectedComponent.sound ((breakCycles_reachable_iff D).mp ⟨h⟩))
      invFun := ConnectedComponent.lift (fun v ↦ (breakCycles D).connectedComponentMk v)
        (fun _ _ h _ ↦ ConnectedComponent.sound ((breakCycles_reachable_iff D).mpr ⟨h⟩))
      left_inv := fun K ↦ by obtain ⟨v, rfl⟩ := K.exists_rep; rfl
      right_inv := fun K ↦ by obtain ⟨v, rfl⟩ := K.exists_rep; rfl }

private theorem breakCycles_adj_height [Finite V] {G : SimpleGraph V} (D : OneOutChoice G)
    {u v : V} (hadj : (breakCycles D).Adj u v) :
    (rootHeight D v + 1 = rootHeight D u ∧ u ≠ rootOf D u ∧ D.target u = v) ∨
      (rootHeight D u + 1 = rootHeight D v ∧ v ≠ rootOf D v ∧ D.target v = u) := by
  rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact .inl ⟨rootHeight_target_add_one D hu, hu, rfl⟩
  · exact .inr ⟨rootHeight_target_add_one D hv, hv, rfl⟩

/-- The cycle-breaking subgraph `breakCycles D` is acyclic (a forest). -/
private theorem breakCycles_isAcyclic [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) :
    (breakCycles D).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro w c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image (Finset.range c.length)
    (fun j ↦ rootHeight D (c.getVert j)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hi_lt : i < c.length := Finset.mem_range.mp hi_mem
  let j₁ : ℕ := (i + 1) % c.length
  let j₂ : ℕ := (i + c.length - 1) % c.length
  have hj₁_lt : j₁ < c.length := Nat.mod_lt _ (by omega)
  have hj₂_lt : j₂ < c.length := Nat.mod_lt _ (by omega)
  have hadj₁ : (breakCycles D).Adj (c.getVert i) (c.getVert j₁) := by
    have hstep := c.adj_getVert_succ hi_lt
    by_cases hlast : i + 1 = c.length
    · have hj₁_zero : j₁ = 0 := by simp [j₁, hlast]
      rw [hj₁_zero, Walk.getVert_zero]; rwa [hlast, Walk.getVert_length] at hstep
    · rwa [show j₁ = i + 1 from Nat.mod_eq_of_lt (by omega)]
  have hadj₂ : (breakCycles D).Adj (c.getVert i) (c.getVert j₂) := by
    by_cases hi0 : i = 0
    · have hj₂_eq : j₂ = c.length - 1 := by
        simp only [j₂, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := c.adj_getVert_succ (i := c.length - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hstep
      rw [hi0, Walk.getVert_zero, hj₂_eq]; exact hstep.symm
    · have hj₂_eq : j₂ = i - 1 := by
        have hsum : i + c.length - 1 = (i - 1) + c.length := by omega
        simp only [j₂, hsum, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := c.adj_getVert_succ (i := i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hstep
      rw [hj₂_eq]; exact hstep.symm
  have hmax₁ := hi_max j₁ (Finset.mem_range.mpr hj₁_lt)
  have hmax₂ := hi_max j₂ (Finset.mem_range.mpr hj₂_lt)
  have htar₁ : D.target (c.getVert i) = c.getVert j₁ := by
    rcases breakCycles_adj_height D hadj₁ with ⟨_, _, h⟩ | ⟨_, _, _⟩
    · exact h
    · omega
  have htar₂ : D.target (c.getVert i) = c.getVert j₂ := by
    rcases breakCycles_adj_height D hadj₂ with ⟨_, _, h⟩ | ⟨_, _, _⟩
    · exact h
    · omega
  have hveq : c.getVert j₁ = c.getVert j₂ := htar₁.symm.trans htar₂
  have hjne : j₁ ≠ j₂ := by
    by_cases hi0 : i = 0
    · have h1 : j₁ = 1 := by simp only [j₁, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : j₂ = c.length - 1 := by
        simp only [j₂, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have h2 : j₂ = i - 1 := by
        have hsum : i + c.length - 1 = (i - 1) + c.length := by omega
        simp only [j₂, hsum, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlast : i + 1 = c.length
      · have h1 : j₁ = 0 := by simp [j₁, hlast]
        omega
      · have h1 : j₁ = i + 1 := Nat.mod_eq_of_lt (by omega)
        omega
  have hinj : ∀ a b : ℕ, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b := by
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have htail_len : c.support.tail.length = c.length := by simp [Walk.length_support]
    have htail_get : ∀ m (hm : m < c.length),
        c.support.tail[m]'(by omega) = c.getVert (m + 1) := fun m hm ↦ by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
    have hnodup_idx : ∀ m₁ m₂ (hm₁ : m₁ < c.length) (hm₂ : m₂ < c.length),
        c.support.tail[m₁]'(by omega) = c.support.tail[m₂]'(by omega) → m₁ = m₂ :=
      fun m₁ m₂ hm₁ hm₂ heq ↦ congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨m₁, by omega⟩) (a₂ := ⟨m₂, by omega⟩) heq)
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    by_cases ha0 : a = 0
    · subst ha0
      have h1 : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using htail_get (b - 1) (by omega)
      have h2 : c.support.tail[c.length - 1]'(by omega) = c.getVert 0 := by
        have hlen_get := htail_get (c.length - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hlen_get
        exact hlen_get.trans (Walk.getVert_zero c).symm
      have heq_idx := hnodup_idx (b - 1) (c.length - 1) (by omega) (by omega) (by rw [h1, h2, hab])
      omega
    · have h1 : c.support.tail[a - 1]'(by omega) = c.getVert a := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ a)] using htail_get (a - 1) (by omega)
      have h2 : c.support.tail[b - 1]'(by omega) = c.getVert b := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using htail_get (b - 1) (by omega)
      have heq_idx := hnodup_idx (a - 1) (b - 1) (by omega) (by omega) (by rw [h1, h2, hab])
      omega
  exact hjne (hinj j₁ j₂ hj₁_lt hj₂_lt hveq)

/-- The canonical directed path in `breakCycles D` from `u` to `rootOf D u`. -/
private noncomputable def walkToRoot [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) :
    ∀ (h : ℕ) (u : V), rootHeight D u = h → (breakCycles D).Walk u (rootOf D u)
  | 0, u, hu => Walk.copy Walk.nil rfl ((rootHeight_eq_zero_iff D u).mp hu)
  | k + 1, u, hu =>
    have hne : u ≠ rootOf D u := fun h0 ↦ by have := (rootHeight_eq_zero_iff D u).mpr h0; omega
    have hadj : (breakCycles D).Adj u (D.target u) := Or.inl ⟨hne, rfl⟩
    have hht : rootHeight D (D.target u) = k := by
      have := rootHeight_target_add_one D hne; omega
    Walk.cons hadj (Walk.copy (walkToRoot D k (D.target u) hht) rfl (rootOf_target D u))

private theorem walkToRoot_height_le [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) :
    ∀ (h : ℕ) (u : V) (hu : rootHeight D u = h) (w : V),
      w ∈ (walkToRoot D h u hu).support → rootHeight D w ≤ h
  | 0, u, hu, w, hw => by
    have hmem : w = u := by simpa [walkToRoot, Walk.support_copy] using hw
    subst hmem; exact le_of_eq hu
  | k + 1, u, hu, w, hw => by
    change w ∈ u :: (Walk.copy (walkToRoot D k (D.target u) _) rfl (rootOf_target D u)).support
      at hw
    rw [List.mem_cons, Walk.support_copy] at hw
    rcases hw with rfl | hw
    · exact le_of_eq hu
    · exact Nat.le_succ_of_le (walkToRoot_height_le D k (D.target u) _ w hw)

private theorem walkToRoot_isPath [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) :
    ∀ (h : ℕ) (u : V) (hu : rootHeight D u = h), (walkToRoot D h u hu).IsPath
  | 0, u, hu => by rw [Walk.isPath_def]; simp [walkToRoot, Walk.support_copy]
  | k + 1, u, hu => by
    have hne : u ≠ rootOf D u := fun h0 ↦ by have := (rootHeight_eq_zero_iff D u).mpr h0; omega
    have hht : rootHeight D (D.target u) = k := by
      have := rootHeight_target_add_one D hne; omega
    have ih := walkToRoot_isPath D k (D.target u) hht
    have ih_copy : (Walk.copy (walkToRoot D k (D.target u) hht) rfl (rootOf_target D u)).IsPath :=
      by rw [Walk.isPath_def, Walk.support_copy]; exact ih.support_nodup
    refine Walk.IsPath.cons ih_copy ?_
    intro hmem; rw [Walk.support_copy] at hmem
    have := walkToRoot_height_le D k (D.target u) hht u hmem; omega

private theorem walkToRoot_snd_of_pos [Finite V] {G : SimpleGraph V} (D : OneOutChoice G) :
    ∀ (h : ℕ) (u : V) (hu : rootHeight D u = h), 1 ≤ h →
      (walkToRoot D h u hu).snd = D.target u
  | 0, _, _, hh => by omega
  | k + 1, u, hu, _ => by
      simp only [walkToRoot, Walk.snd]
      exact Walk.getVert_zero _

/-- **Forest fiber and AM-GM bound**: for any fixed graph `F : SimpleGraph V`, the number of
1-out-directed choices `D` with `breakCycles D = F` is at most `(n / c)^(2 c)`, where
`c = Nat.card F.ConnectedComponent`. -/
private theorem natCard_fiber_breakCycles_le_pow [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (F : SimpleGraph V) :
    (Nat.card {D : OneOutChoice G // breakCycles D = F} : ℝ) ≤
      ((Fintype.card V : ℝ) / (Nat.card F.ConnectedComponent : ℝ)) ^
        (2 * Nat.card F.ConnectedComponent) := by
  classical
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ K : F.ConnectedComponent, Fintype {v : V // v ∈ K} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {D : OneOutChoice G // breakCycles D = F} := Fintype.ofFinite _
  by_cases hF : F.IsAcyclic
  · let ψ : {D : OneOutChoice G // breakCycles D = F} →
        ∀ K : F.ConnectedComponent, {v : V // v ∈ K} × {v : V // v ∈ K} := fun ⟨D, hDF⟩ K ↦
      have hK_rep : ∀ u v : V, F.Reachable u v → rootOf D u = rootOf D v := fun u v h ↦
        rootOf_eq_of_reachable D ((breakCycles_reachable_iff D).mp (hDF ▸ h))
      let r : V := K.lift (rootOf D) fun u v h _ ↦ hK_rep u v ⟨h⟩
      have hrK : r ∈ K := by
        obtain ⟨u, rfl⟩ := K.exists_rep
        exact ConnectedComponent.sound (hDF ▸ (breakCycles_reachable_rootOf D u).symm)
      have htK : D.target r ∈ K := by
        have hreach : F.Reachable r (D.target r) :=
          hDF ▸ (breakCycles_reachable_iff D).mpr
            (Adj.reachable ((D.toSimpleGraph_adj _ _).mpr (.inl rfl)))
        exact (ConnectedComponent.sound hreach.symm).trans hrK
      (⟨r, hrK⟩, ⟨D.target r, htK⟩)
    have hinj : Function.Injective ψ := by
      rintro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ hψ
      apply Subtype.ext; apply OneOutChoice.ext_target; intro u
      let K : F.ConnectedComponent := F.connectedComponentMk u
      have hK := congrFun hψ K
      have hr_eq : rootOf D₁ u = rootOf D₂ u := congrArg (fun p ↦ p.1.1) hK
      have ht_eq : D₁.target (rootOf D₁ u) = D₂.target (rootOf D₂ u) :=
        congrArg (fun p ↦ p.2.1) hK
      by_cases hu : u = rootOf D₁ u
      · rw [hu, ht_eq, ← hr_eq]
      · have hu₂ : u ≠ rootOf D₂ u := hr_eq ▸ hu
        have hpos₁ : 1 ≤ rootHeight D₁ u := by
          have := mt (rootHeight_eq_zero_iff D₁ u).mp hu; omega
        have hpos₂ : 1 ≤ rootHeight D₂ u := by
          have := mt (rootHeight_eq_zero_iff D₂ u).mp hu₂; omega
        let p₁ : F.Walk u (rootOf D₁ u) :=
          (walkToRoot D₁ (rootHeight D₁ u) u rfl).mapLe (le_of_eq hD₁)
        let p₂ : F.Walk u (rootOf D₁ u) :=
          ((walkToRoot D₂ (rootHeight D₂ u) u rfl).mapLe (le_of_eq hD₂)).copy rfl hr_eq.symm
        have hp₁ : p₁.IsPath := by
          rw [Walk.isPath_def]
          simpa [p₁, Walk.support_map] using (walkToRoot_isPath D₁ _ u rfl).support_nodup
        have hp₂ : p₂.IsPath := by
          rw [Walk.isPath_def]
          simpa [p₂, Walk.support_copy, Walk.support_map] using
            (walkToRoot_isPath D₂ _ u rfl).support_nodup
        have hpath_eq : p₁ = p₂ :=
          congrArg Subtype.val ((hF.subsingleton_path u (rootOf D₁ u)).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
        have hsnd₁ : p₁.snd = D₁.target u := by
          simp [p₁, walkToRoot_snd_of_pos D₁ _ u rfl hpos₁]
        have hsnd₂ : p₂.snd = D₂.target u := by
          simp [p₂, walkToRoot_snd_of_pos D₂ _ u rfl hpos₂]
        rw [← hsnd₁, hpath_eq, hsnd₂]
    have hfib : (Nat.card {D : OneOutChoice G // breakCycles D = F} : ℝ) ≤
        ∏ K : F.ConnectedComponent, ((Nat.card {v : V // v ∈ K} : ℝ) ^ 2) := by
      have hnat : Nat.card {D : OneOutChoice G // breakCycles D = F} ≤
          ∏ K : F.ConnectedComponent, (Nat.card {v : V // v ∈ K}) ^ 2 := by
        rw [Nat.card_eq_fintype_card]
        calc Fintype.card {D : OneOutChoice G // breakCycles D = F}
            ≤ Fintype.card (∀ K : F.ConnectedComponent, {v : V // v ∈ K} × {v : V // v ∈ K}) :=
              Fintype.card_le_of_injective ψ hinj
          _ = ∏ K : F.ConnectedComponent, (Nat.card {v : V // v ∈ K}) ^ 2 := by
              rw [Fintype.card_pi]
              refine Finset.prod_congr rfl fun K _ ↦ ?_
              rw [Fintype.card_prod, sq, Nat.card_eq_fintype_card]
      exact_mod_cast hnat
    -- Apply AM-GM to the component sizes.
    have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary V)⟩
    set c := Nat.card F.ConnectedComponent
    have hc_eq : Fintype.card F.ConnectedComponent = c := Nat.card_eq_fintype_card.symm
    have hc_real : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Nat.card_pos (α := F.ConnectedComponent))
    have hsum_nat : ∑ K : F.ConnectedComponent, Nat.card {v : V // v ∈ K} = Fintype.card V := by
      simp_rw [Nat.card_eq_fintype_card]; rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun p ↦ p.2.1
          invFun := fun v ↦ ⟨F.connectedComponentMk v, ⟨v, rfl⟩⟩
          left_inv := fun ⟨K, ⟨v, hv⟩⟩ ↦ by
            have hv' : F.connectedComponentMk v = K := hv; subst hv'; rfl
          right_inv := fun _ ↦ rfl }
    have hw_sum : ∑ _K ∈ (Finset.univ : Finset F.ConnectedComponent), (1 : ℝ) / (c : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, hc_eq, nsmul_eq_mul]; field_simp [hc_real.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : F.ConnectedComponent ↦ (1 : ℝ) / (c : ℝ))
      (fun K : F.ConnectedComponent ↦ (Nat.card {v : V // v ∈ K} : ℝ))
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ by positivity)
    have hrhs : ∑ K : F.ConnectedComponent,
        (1 : ℝ) / (c : ℝ) * (Nat.card {v : V // v ∈ K} : ℝ) = (Fintype.card V : ℝ) / (c : ℝ) := by
      rw [← Finset.mul_sum]
      have hsum_real : ∑ K : F.ConnectedComponent, (Nat.card {v : V // v ∈ K} : ℝ) =
          (Fintype.card V : ℝ) := by exact_mod_cast hsum_nat
      rw [hsum_real]; ring
    rw [hrhs] at hamgm
    have hpow : (∏ K : F.ConnectedComponent, (Nat.card {v : V // v ∈ K} : ℝ)) ≤
        ((Fintype.card V : ℝ) / (c : ℝ)) ^ c := by
      have hpow' := pow_le_pow_left₀
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hamgm c
      rw [← Finset.prod_pow] at hpow'
      have hterm : ∀ K : F.ConnectedComponent,
          ((Nat.card {v : V // v ∈ K} : ℝ) ^ ((1 : ℝ) / (c : ℝ))) ^ c =
            (Nat.card {v : V // v ∈ K} : ℝ) := fun K ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hmul : (1 : ℝ) / (c : ℝ) * (c : ℝ) = 1 := by field_simp [hc_real.ne']
        rw [hmul, Real.rpow_one]
      simp_rw [hterm] at hpow'; exact hpow'
    refine hfib.trans ?_
    calc ∏ K : F.ConnectedComponent, ((Nat.card {v : V // v ∈ K} : ℝ) ^ 2)
        = (∏ K : F.ConnectedComponent, (Nat.card {v : V // v ∈ K} : ℝ)) ^ 2 := by
          rw [Finset.prod_pow]
      _ ≤ (((Fintype.card V : ℝ) / (c : ℝ)) ^ c) ^ 2 :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity) hpow 2
      _ = ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by rw [← pow_mul, mul_comm]
  · have : IsEmpty {D : OneOutChoice G // breakCycles D = F} :=
      ⟨fun ⟨D, hD⟩ ↦ hF (hD ▸ breakCycles_isAcyclic D)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
    positivity

/-- For a fixed spanning tree `T : G.SpanningTree` and `1 ≤ c`, the number of subgraphs
`F ≤ T.toSimpleGraph` with `c` connected components is at most `(n - 1).choose (c - 1)`. -/
private theorem natCard_subforests_le_choose [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree)
    {c : ℕ} (hc : 1 ≤ c) :
    Nat.card {F : SimpleGraph V //
      F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c} ≤
      (Fintype.card V - 1).choose (c - 1) := by
  classical
  let _ : Fintype {F : SimpleGraph V //
    F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c} := Fintype.ofFinite _
  let E_T := T.toSimpleGraph.edgeFinset
  have hET_card : E_T.card = Fintype.card V - 1 := by
    have htree := T.isTree.card_edgeFinset
    change E_T.card + 1 = Fintype.card V at htree; omega
  have hmap_mem : ∀ F : {F : SimpleGraph V //
      F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c},
      E_T \ F.1.edgeFinset ∈ E_T.powersetCard (c - 1) := by
    intro ⟨F, hFT, hFc⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset, ?_⟩
    have hF_edges := (T.isTree.isAcyclic.anti hFT).ncard_edgeSet_add_card_connectedComponent
    rw [hFc, Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hF_edges
    have hsub : F.edgeFinset ⊆ E_T := edgeFinset_mono hFT
    have hcard_F : F.edgeFinset.card + c = Fintype.card V := by simpa [edgeFinset] using hF_edges
    rw [Finset.card_sdiff_of_subset hsub]; omega
  let φ : {F : SimpleGraph V // F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c} →
      E_T.powersetCard (c - 1) := fun F ↦ ⟨E_T \ F.1.edgeFinset, hmap_mem F⟩
  have hinj : Function.Injective φ := by
    rintro ⟨F₁, hF₁T, _⟩ ⟨F₂, hF₂T, _⟩ heq
    have hsdiff : E_T \ F₁.edgeFinset = E_T \ F₂.edgeFinset := congrArg Subtype.val heq
    have hefin : F₁.edgeFinset = F₂.edgeFinset := by
      rw [← Finset.sdiff_sdiff_eq_self (edgeFinset_mono hF₁T),
        ← Finset.sdiff_sdiff_eq_self (edgeFinset_mono hF₂T), hsdiff]
    exact Subtype.ext (edgeSet_injective (by rw [← coe_edgeFinset F₁, ← coe_edgeFinset F₂, hefin]))
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {F : SimpleGraph V // F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c}
      ≤ Fintype.card (E_T.powersetCard (c - 1)) := Fintype.card_le_of_injective φ hinj
    _ = E_T.card.choose (c - 1) := by rw [Fintype.card_coe, Finset.card_powersetCard]
    _ = (Fintype.card V - 1).choose (c - 1) := by rw [hET_card]

/-- Counting bound relating `Fintype.card (OneOutChoice G)` to `Nat.card G.SpanningTree` via
cycle-breaking forests and spanning-tree extensions. -/
private theorem oneOutChoice_div_two_le_spanningTree_mul_sum [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hd : 2 ≤ d) (hG : G.Connected) (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) :
    (Fintype.card (OneOutChoice G) : ℝ) / 2 ≤
      (Nat.card G.SpanningTree : ℝ) *
        ∑ c ∈ Finset.Icc 1
            (min (Nat.floor (2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ)))
              (Fintype.card V / 2)),
          ((Fintype.card V - 1).choose (c - 1) : ℝ) *
            ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by
  classical
  have : Nonempty V := hG.nonempty
  set M' := min (Nat.floor (2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ)))
    (Fintype.card V / 2)
  set Sgood := Finset.univ.filter fun D : OneOutChoice G ↦
    Nat.card D.toSimpleGraph.ConnectedComponent ≤ M'
  have hext : ∀ F : SimpleGraph V, F ≤ G → F.IsAcyclic →
      ∃ T : G.SpanningTree, F ≤ T.toSimpleGraph := fun F hFG hF ↦ by
    obtain ⟨T, hFT, hTG, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hF
    exact ⟨⟨T, hTG, hT⟩, hFT⟩
  let extTree : OneOutChoice G → G.SpanningTree := fun D ↦
    (hext (breakCycles D) (breakCycles_le D) (breakCycles_isAcyclic D)).choose
  have hle_extTree : ∀ D : OneOutChoice G, breakCycles D ≤ (extTree D).toSimpleGraph := fun D ↦
    (hext (breakCycles D) (breakCycles_le D) (breakCycles_isAcyclic D)).choose_spec
  have hgood_bound : (Sgood.card : ℝ) ≤
      (Nat.card G.SpanningTree : ℝ) *
        ∑ c ∈ Finset.Icc 1 M',
          ((Fintype.card V - 1).choose (c - 1) : ℝ) *
            ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by
    have hmaps : ∀ D ∈ Sgood, Nat.card D.toSimpleGraph.ConnectedComponent ∈ Finset.Icc 1 M' :=
      fun D hD ↦ Finset.mem_Icc.mpr
        ⟨one_le_natCard_connectedComponent D, (Finset.mem_filter.mp hD).2⟩
    have hsplit_c : (Sgood.card : ℝ) = ∑ c ∈ Finset.Icc 1 M',
        ((Sgood.filter fun D ↦ Nat.card D.toSimpleGraph.ConnectedComponent = c).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsplit_c, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    set Sc := Sgood.filter fun D ↦ Nat.card D.toSimpleGraph.ConnectedComponent = c
    have hsplit_T : (Sc.card : ℝ) = ∑ T : G.SpanningTree,
        ((Sc.filter fun D ↦ extTree D = T).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := extTree) fun _ _ ↦ Finset.mem_univ _
    rw [hsplit_T, Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    set ScT := Sc.filter fun D ↦ extTree D = T
    let FT : Finset (SimpleGraph V) :=
      Finset.univ.filter fun F : SimpleGraph V ↦
        F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c
    have hmaps_F : ∀ D ∈ ScT, breakCycles D ∈ FT := fun D hD ↦ by
      simp only [ScT, Sc, Finset.mem_filter] at hD
      simp only [FT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hD.2 ▸ hle_extTree D, (natCard_connectedComponent_breakCycles D).trans hD.1.2⟩
    have hsplit_F : (ScT.card : ℝ) = ∑ F ∈ FT,
        ((ScT.filter fun D ↦ breakCycles D = F).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps_F
    rw [hsplit_F]
    calc ∑ F ∈ FT, ((ScT.filter fun D ↦ breakCycles D = F).card : ℝ)
        ≤ ∑ _F ∈ FT, ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by
          refine Finset.sum_le_sum fun F hF ↦ ?_
          have hFc : Nat.card F.ConnectedComponent = c := (Finset.mem_filter.mp hF).2.2
          have hle_fib : (ScT.filter fun D ↦ breakCycles D = F).card ≤
              Nat.card {D : OneOutChoice G // breakCycles D = F} := by
            let _ : Fintype {D : OneOutChoice G // breakCycles D = F} := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            exact Finset.card_le_card fun D hD ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢; exact hD.2
          calc ((ScT.filter fun D ↦ breakCycles D = F).card : ℝ)
              ≤ (Nat.card {D : OneOutChoice G // breakCycles D = F} : ℝ) := by
                exact_mod_cast hle_fib
            _ ≤ ((Fintype.card V : ℝ) / (Nat.card F.ConnectedComponent : ℝ)) ^
                  (2 * Nat.card F.ConnectedComponent) := natCard_fiber_breakCycles_le_pow (G := G) F
            _ = ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by rw [hFc]
      _ = (FT.card : ℝ) * ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V - 1).choose (c - 1) : ℝ) *
            ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c) := by
          gcongr
          let _ : Fintype {F : SimpleGraph V //
            F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c} := Fintype.ofFinite _
          have hFT_card : FT.card = Nat.card {F : SimpleGraph V //
              F ≤ T.toSimpleGraph ∧ Nat.card F.ConnectedComponent = c} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hFT_card]
          exact_mod_cast natCard_subforests_le_choose T hc1
  have hncard_eq : ({D : OneOutChoice G |
      Nat.card D.toSimpleGraph.ConnectedComponent ≤ M'}).ncard = Sgood.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext D; simp [Sgood]
  have hmk := markov_good_choices_ge hd hdeg
  rw [hncard_eq] at hmk
  exact hmk.trans hgood_bound

end CycleBreaking

/-! ### Elementary Analytic Estimates -/

section AnalyticBounds

/-- Elementary binomial-exponential estimate:
`C(n - 1, c - 1) * (n / c)^(2 c) ≤ exp (c * (1 + 3 * log (n / c)))` for `1 ≤ c ≤ n`. -/
private theorem choose_mul_pow_le_exp {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) :
    ((n - 1).choose (c - 1) : ℝ) * ((n : ℝ) / (c : ℝ)) ^ (2 * c) ≤
      Real.exp ((c : ℝ) * (1 + 3 * Real.log ((n : ℝ) / (c : ℝ)))) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnc_pos : 0 < (n : ℝ) / (c : ℝ) := div_pos hn_pos hc_pos
  have hchoose_le : (n - 1).choose (c - 1) ≤ n.choose c := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]; omega
  have hdesc : n.choose c * c.factorial ≤ n ^ c := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n c
  have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos c
  have hchoose_div : ((n - 1).choose (c - 1) : ℝ) ≤ (n : ℝ) ^ c / (c.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    calc ((n - 1).choose (c - 1) : ℝ) * (c.factorial : ℝ)
        ≤ (n.choose c : ℝ) * (c.factorial : ℝ) := by gcongr
      _ ≤ (n : ℝ) ^ c := by exact_mod_cast hdesc
  have hexp_c : (c : ℝ) ^ c / (c.factorial : ℝ) ≤ Real.exp (c : ℝ) :=
    Real.pow_div_factorial_le_exp (c : ℝ) hc_pos.le c
  have hchoose_exp : ((n - 1).choose (c - 1) : ℝ) ≤
      Real.exp (c : ℝ) * ((n : ℝ) / (c : ℝ)) ^ c := by
    calc ((n - 1).choose (c - 1) : ℝ)
        ≤ (n : ℝ) ^ c / (c.factorial : ℝ) := hchoose_div
      _ = ((c : ℝ) ^ c / (c.factorial : ℝ)) * ((n : ℝ) / (c : ℝ)) ^ c := by
          rw [div_pow]; field_simp [hc_pos.ne']
      _ ≤ Real.exp (c : ℝ) * ((n : ℝ) / (c : ℝ)) ^ c := by gcongr
  have hpow_exp : ((n : ℝ) / (c : ℝ)) ^ (3 * c) =
      Real.exp ((c : ℝ) * (3 * Real.log ((n : ℝ) / (c : ℝ)))) := by
    calc ((n : ℝ) / (c : ℝ)) ^ (3 * c)
        = (Real.exp (Real.log ((n : ℝ) / (c : ℝ)))) ^ (3 * c) := by rw [Real.exp_log hnc_pos]
      _ = Real.exp (((3 * c : ℕ) : ℝ) * Real.log ((n : ℝ) / (c : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp ((c : ℝ) * (3 * Real.log ((n : ℝ) / (c : ℝ)))) := by push_cast; ring_nf
  calc ((n - 1).choose (c - 1) : ℝ) * ((n : ℝ) / (c : ℝ)) ^ (2 * c)
      ≤ Real.exp (c : ℝ) * ((n : ℝ) / (c : ℝ)) ^ c * ((n : ℝ) / (c : ℝ)) ^ (2 * c) := by gcongr
    _ = Real.exp (c : ℝ) * ((n : ℝ) / (c : ℝ)) ^ (3 * c) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
    _ = Real.exp (c : ℝ) * Real.exp ((c : ℝ) * (3 * Real.log ((n : ℝ) / (c : ℝ)))) := by
        rw [hpow_exp]
    _ = Real.exp ((c : ℝ) * (1 + 3 * Real.log ((n : ℝ) / (c : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Monotonicity of `x ↦ x * (1 + 3 * log (n / x))` on `(0, n / 2]`, proved purely from
`Real.log_le_sub_one_of_pos` and `2 / 3 ≤ Real.log 2`. -/
private theorem mul_one_add_three_log_div_mono {n x y : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ n / 2) :
    x * (1 + 3 * Real.log (n / x)) ≤ y * (1 + 3 * Real.log (n / y)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have ht_pos : 0 < y / x := div_pos hy_pos hx
  have ht_ge : 1 ≤ y / x := (one_le_div hx).mpr hxy
  have hny_ge : 2 ≤ n / y := by rw [le_div_iff₀ hy_pos]; linarith
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ny : (2 : ℝ) / 3 ≤ Real.log (n / y) :=
    hlog2.trans (Real.log_le_log (by norm_num) hny_ge)
  have hlog_split : Real.log (n / x) = Real.log (n / y) + Real.log (y / x) := by
    have hmul : n / x = (n / y) * (y / x) := by field_simp [hx.ne', hy_pos.ne']
    rw [hmul, Real.log_mul (div_pos hn hy_pos).ne' ht_pos.ne']
  have hlog_t : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hdiv : 1 + 3 * Real.log (n / x) ≤ (y / x) * (1 + 3 * Real.log (n / y)) := by
    rw [hlog_split]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hdiv hx.le
  have hxy_cancel : x * ((y / x) * (1 + 3 * Real.log (n / y))) =
      y * (1 + 3 * Real.log (n / y)) := by field_simp [hx.ne']
  linarith

/-- Final analytic upper bound on the combinatorial sum with explicit constant
`kostochkaConst = 32`. -/
private theorem two_mul_sum_le_exp_kostochka {n d M' : ℕ} (hd : 2 ≤ d) (hn : d + 1 ≤ n)
    (hM'1 : (M' : ℝ) ≤ 2 * (1 + Real.log d) / (d : ℝ) * (n : ℝ)) (hM'2 : M' ≤ n / 2) :
    2 * ∑ c ∈ Finset.Icc 1 M',
        ((n - 1).choose (c - 1) : ℝ) * ((n : ℝ) / (c : ℝ)) ^ (2 * c) ≤
      Real.exp (kostochkaConst * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d ≤ n)
  have hlogd_ge : (2 : ℝ) / 3 ≤ Real.log d :=
    (by linarith [Real.log_two_gt_d9] : (2 : ℝ) / 3 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
  have _hlogd_pos : 0 < Real.log d := by linarith
  set r : ℝ := 2 * (1 + Real.log d) / (d : ℝ) * (n : ℝ)
  set x₀ : ℝ := min r ((n : ℝ) / 2)
  have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
  have hx₀_le_half : x₀ ≤ (n : ℝ) / 2 := min_le_right _ _
  have hx₀_le_rate : x₀ ≤ r := min_le_left _ _
  have hM'_le_x₀ : (M' : ℝ) ≤ x₀ :=
    le_min hM'1 (by have : (2 : ℝ) * (M' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * M' ≤ n)
                    linarith)
  have hnx₀_le_d : (n : ℝ) / x₀ ≤ (d : ℝ) := by
    rw [div_le_iff₀ hx₀_pos]
    rcases le_total r ((n : ℝ) / 2) with h | h
    · have hx₀_eq : x₀ = r := min_eq_left h
      rw [hx₀_eq]
      have h1 : (d : ℝ) * r = 2 * (1 + Real.log d) * (n : ℝ) := by
        simp only [r]; field_simp [hd_pos.ne']
      rw [h1]; nlinarith
    · have hx₀_eq : x₀ = (n : ℝ) / 2 := min_eq_right h
      rw [hx₀_eq]
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
  have hlog_nx₀ : Real.log ((n : ℝ) / x₀) ≤ Real.log d :=
    Real.log_le_log (div_pos hn_pos hx₀_pos) hnx₀_le_d
  have hgx₀ : x₀ * (1 + 3 * Real.log ((n : ℝ) / x₀)) ≤
      (45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / x₀ := (one_le_div hx₀_pos).mpr (by linarith)
    have h1 : 0 ≤ 1 + 3 * Real.log ((n : ℝ) / x₀) := by linarith [Real.log_nonneg hge1]
    have h2 : x₀ * (1 + 3 * Real.log ((n : ℝ) / x₀)) ≤ r * (1 + 3 * Real.log d) :=
      (mul_le_mul_of_nonneg_right hx₀_le_rate h1).trans (by gcongr)
    have h3 : 2 * (1 + Real.log d) * (1 + 3 * Real.log d) ≤ (45 / 2 : ℝ) * (Real.log d) ^ 2 := by
      nlinarith
    have h4 : r * (1 + 3 * Real.log d) =
        (2 * (1 + Real.log d) * (1 + 3 * Real.log d)) * ((n : ℝ) / (d : ℝ)) := by
      simp only [r]; ring
    have h5 : (45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ) =
        ((45 / 2 : ℝ) * (Real.log d) ^ 2) * ((n : ℝ) / (d : ℝ)) := by ring
    rw [h4] at h2; rw [h5]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (div_pos hn_pos hd_pos).le)
  have hterm : ∀ c ∈ Finset.Icc 1 M',
      ((n - 1).choose (c - 1) : ℝ) * ((n : ℝ) / (c : ℝ)) ^ (2 * c) ≤
        Real.exp ((45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := fun c hc ↦ by
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hcM : c ≤ M' := (Finset.mem_Icc.mp hc).2
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    exact (choose_mul_pow_le_exp hc1 (by omega)).trans <|
      (Real.exp_le_exp.mpr (mul_one_add_three_log_div_mono hn_pos hc_pos
        (le_trans (by exact_mod_cast hcM) hM'_le_x₀) hx₀_le_half)).trans
        (Real.exp_le_exp.mpr hgx₀)
  have hn_exp : (n : ℝ) ≤ Real.exp ((15 / 4 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by
    have hnd_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
    have hnd_ge1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_n
    have hsplit : Real.log (n : ℝ) = Real.log d + Real.log ((n : ℝ) / (d : ℝ)) := by
      have hmul : (n : ℝ) = (d : ℝ) * ((n : ℝ) / (d : ℝ)) := by field_simp [hd_pos.ne']
      conv_lhs => rw [hmul]
      rw [Real.log_mul hd_pos.ne' hnd_pos.ne']
    have hlog_nd : Real.log ((n : ℝ) / (d : ℝ)) ≤ (n : ℝ) / (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hnd_pos]
    have hquad : 1 + Real.log d ≤ (15 / 4 : ℝ) * (Real.log d) ^ 2 := by nlinarith
    have hlogn : Real.log (n : ℝ) ≤ (15 / 4 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ) := by
      calc Real.log (n : ℝ) = Real.log d + Real.log ((n : ℝ) / (d : ℝ)) := hsplit
        _ ≤ (1 + Real.log d) * ((n : ℝ) / (d : ℝ)) := by nlinarith
        _ ≤ ((15 / 4 : ℝ) * (Real.log d) ^ 2) * ((n : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hquad hnd_pos.le
        _ = (15 / 4 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ) := by ring
    exact (Real.exp_log hn_pos).symm.le.trans (Real.exp_le_exp.mpr hlogn)
  have h2M' : 2 * (M' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * M' ≤ n)
  calc 2 * ∑ c ∈ Finset.Icc 1 M',
          ((n - 1).choose (c - 1) : ℝ) * ((n : ℝ) / (c : ℝ)) ^ (2 * c)
      ≤ 2 * ∑ _c ∈ Finset.Icc 1 M',
          Real.exp ((45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by
        gcongr with c hc; exact hterm c hc
    _ = 2 * (M' : ℝ) * Real.exp ((45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc]; simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
    _ ≤ (n : ℝ) * Real.exp ((45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by gcongr
    _ ≤ Real.exp ((15 / 4 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) *
          Real.exp ((45 / 2 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by gcongr
    _ = Real.exp ((105 / 4 : ℝ) * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (kostochkaConst * ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ)) := by
        rw [kostochkaConst_def]
        refine Real.exp_le_exp.mpr ?_
        have hfac : 0 ≤ ((Real.log d) ^ 2 / (d : ℝ)) * (n : ℝ) := by positivity
        nlinarith

end AnalyticBounds

/-! ### Kostochka's Spanning-Tree Lower Bound and Two-Sided Bounds -/

section MainTheorems

/-- Every connected graph with minimum degree at least `d` has at least `d + 1` vertices. -/
private theorem succ_le_card_of_connected_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hG : G.Connected) (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) :
    d + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := hG.nonempty
  have hsub : G.neighborSet v ⊆ ({v} : Set V)ᶜ := fun w hw hEq ↦ by
    have hEq' : w = v := Set.mem_singleton_iff.mp hEq
    subst hEq'
    exact G.loopless.irrefl w hw
  have hle : (G.neighborSet v).ncard ≤ (({v} : Set V)ᶜ).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hdv := hdeg v
  omega

/-- **Kostochka's spanning-tree lower bound** (explicit constant `kostochkaConst = 32`): for every
connected simple graph `G` on a finite vertex type `V` with minimum degree at least `d ≥ 2`,
`(∏ v, d_G(v)) * exp (-32 * ((log d)^2 / d) * |V|) ≤ Nat.card G.SpanningTree`. -/
theorem kostochka_spanningTree_lower_bound_explicit {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d) (hG : G.Connected)
    (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) :
    (∏ v : V, ((G.neighborSet v).ncard : ℝ)) *
        Real.exp (-kostochkaConst * ((Real.log d) ^ 2 / (d : ℝ)) * (Fintype.card V : ℝ)) ≤
      (Nat.card G.SpanningTree : ℝ) := by
  have hn : d + 1 ≤ Fintype.card V := succ_le_card_of_connected_minDegree hG hdeg
  have hcomb := oneOutChoice_div_two_le_spanningTree_mul_sum hd hG hdeg
  set M' := min (Nat.floor (2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ)))
    (Fintype.card V / 2)
  have hM'1 : (M' : ℝ) ≤ 2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ) := by
    have _hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hnonneg : 0 ≤ 2 * (1 + Real.log d) / (d : ℝ) * (Fintype.card V : ℝ) := by positivity
    exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hnonneg)
  have hana := two_mul_sum_le_exp_kostochka hd hn hM'1 (min_le_right _ _)
  have hprod_eq : (Fintype.card (OneOutChoice G) : ℝ) =
      ∏ v : V, ((G.neighborSet v).ncard : ℝ) := by
    rw [fintypeCard_oneOutChoice, Nat.cast_prod]
  set E : ℝ := kostochkaConst * ((Real.log d) ^ 2 / (d : ℝ)) * (Fintype.card V : ℝ)
  have hmain : (∏ v : V, ((G.neighborSet v).ncard : ℝ)) ≤
      (Nat.card G.SpanningTree : ℝ) * Real.exp E := by
    rw [← hprod_eq]
    calc (Fintype.card (OneOutChoice G) : ℝ)
        ≤ (Nat.card G.SpanningTree : ℝ) *
            (2 * ∑ c ∈ Finset.Icc 1 M',
              ((Fintype.card V - 1).choose (c - 1) : ℝ) *
                ((Fintype.card V : ℝ) / (c : ℝ)) ^ (2 * c)) := by linarith
      _ ≤ (Nat.card G.SpanningTree : ℝ) * Real.exp E := by gcongr
  have hneg : -kostochkaConst * ((Real.log d) ^ 2 / (d : ℝ)) * (Fintype.card V : ℝ) = -E := by
    simp only [E]; ring
  rw [hneg]
  calc (∏ v : V, ((G.neighborSet v).ncard : ℝ)) * Real.exp (-E)
      ≤ ((Nat.card G.SpanningTree : ℝ) * Real.exp E) * Real.exp (-E) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ = (Nat.card G.SpanningTree : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Kostochka's spanning-tree lower bound** (universal existential constant form). -/
theorem kostochka_spanningTree_lower_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      2 ≤ d → G.Connected → (∀ v : V, d ≤ (G.neighborSet v).ncard) →
        (∏ v : V, ((G.neighborSet v).ncard : ℝ)) *
            Real.exp (-C * ((Real.log d) ^ 2 / (d : ℝ)) * (Fintype.card V : ℝ)) ≤
          (Nat.card G.SpanningTree : ℝ) :=
  ⟨kostochkaConst, kostochkaConst_pos, fun _ _ hd hG hdeg ↦
    kostochka_spanningTree_lower_bound_explicit hd hG hdeg⟩

/-- **Kostochka's two-sided spanning-tree bounds** (explicit constant `kostochkaConst = 32`):
combines the lower bound `kostochka_spanningTree_lower_bound_explicit` with the upper bound
`natCard_spanningTree_le_prod_div_pred`. -/
theorem kostochka_spanningTree_bounds_explicit {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d) (hG : G.Connected)
    (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) :
    (∏ v : V, ((G.neighborSet v).ncard : ℝ)) *
        Real.exp (-kostochkaConst * ((Real.log d) ^ 2 / (d : ℝ)) * (Fintype.card V : ℝ)) ≤
      (Nat.card G.SpanningTree : ℝ) ∧
    (Nat.card G.SpanningTree : ℝ) ≤
      (∏ v : V, ((G.neighborSet v).ncard : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  have hn : 2 ≤ Fintype.card V := by
    have := succ_le_card_of_connected_minDegree hG hdeg; omega
  exact ⟨kostochka_spanningTree_lower_bound_explicit hd hG hdeg,
    natCard_spanningTree_le_prod_div_pred G hn⟩

/-- **Kostochka's two-sided spanning-tree bounds** (universal existential constant form). -/
theorem kostochka_spanningTree_bounds.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      2 ≤ d → G.Connected → (∀ v : V, d ≤ (G.neighborSet v).ncard) →
        (∏ v : V, ((G.neighborSet v).ncard : ℝ)) *
            Real.exp (-C * ((Real.log d) ^ 2 / (d : ℝ)) * (Fintype.card V : ℝ)) ≤
          (Nat.card G.SpanningTree : ℝ) ∧
        (Nat.card G.SpanningTree : ℝ) ≤
          (∏ v : V, ((G.neighborSet v).ncard : ℝ)) / ((Fintype.card V : ℝ) - 1) :=
  ⟨kostochkaConst, kostochkaConst_pos, fun _ _ hd hG hdeg ↦
    kostochka_spanningTree_bounds_explicit hd hG hdeg⟩

/-- Non-vacuity witness on the complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`, `d = 2`, `n = 3`):
all hypotheses of Kostochka's two-sided theorem hold jointly, and both bounds hold explicitly. -/
theorem kostochka_spanningTree_bounds_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    (∀ v : Fin 3, 2 ≤ ((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard) ∧
    (∏ v : Fin 3, (((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard : ℝ)) *
        Real.exp (-kostochkaConst * ((Real.log 2) ^ 2 / (2 : ℝ)) * (Fintype.card (Fin 3) : ℝ)) ≤
      (Nat.card (⊤ : SimpleGraph (Fin 3)).SpanningTree : ℝ) ∧
    (Nat.card (⊤ : SimpleGraph (Fin 3)).SpanningTree : ℝ) ≤
      (∏ v : Fin 3, (((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard : ℝ)) /
        ((Fintype.card (Fin 3) : ℝ) - 1) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · rw [h]
    · exact Adj.reachable h
  have hdeg : ∀ v : Fin 3, 2 ≤ ((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard := fun v ↦ by
    rw [neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hbounds := kostochka_spanningTree_bounds_explicit (d := 2) le_rfl hconn hdeg
  exact ⟨hconn, hdeg, hbounds.1, hbounds.2⟩

end MainTheorems

end PaperLib.SimpleGraph
