module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Dynamics.Minimal.Gottschalk
import Mathlib.Logic.Encodable.Pi
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Topological Multiple Recurrence and the Furstenberg--Weiss Theorem

This module develops discrete-time topological multiple recurrence for finite commuting families of
continuous self-maps on compact metric spaces: sequential Birkhoff recurrence, the multiple
recurrence predicate and its metric characterizations, the topological natural extension lifting
commuting continuous surjections to commuting homeomorphisms, the Furstenberg--Weiss
$\varepsilon$-recurrence and sequential multiple recurrence theorems, their direct Baire-category
universal equivalence, density of multiply recurrent points on minimal compact metric systems, and
concrete `[Nontrivial]` non-vacuity and sharpness witnesses on `unitInterval` and $\mathbb{R}$.

## Main declarations

- `Dynamics.IsMultipleRecurrent`, `Dynamics.isMultipleRecurrent_def`,
  `Dynamics.isMultipleRecurrent_iff`, `Dynamics.IsMultipleRecurrent.isRecurrentPt`,
  `Dynamics.IsMultipleRecurrent.of_semiconj`, `Dynamics.isMultipleRecurrent_iff_forall_pos_ge`,
  `Dynamics.isMultipleRecurrent_iff_forall_pos`, `Dynamics.isMultipleRecurrent_fin_one_iff`,
  `Dynamics.isRecurrentPt_iff_exists_strictMono_tendsto`, `Dynamics.exists_birkhoff_recurrent`.
- `Dynamics.NaturalExtension`, `Dynamics.compactSpace_naturalExtension`,
  `Dynamics.metrizableSpace_naturalExtension`, `Dynamics.naturalExtensionProj`,
  `Dynamics.continuous_naturalExtensionProj`, `Dynamics.surjective_naturalExtensionProj`,
  `Dynamics.nonempty_naturalExtension`, `Dynamics.naturalExtensionLift`,
  `Dynamics.naturalExtensionProj_lift`, `Dynamics.commute_naturalExtensionLift`.
- `Dynamics.exists_multiple_eps_recurrence`, `Dynamics.furstenbergWeissSequential_iff_eps`,
  `Dynamics.exists_isMultipleRecurrent`, `Dynamics.dense_isMultipleRecurrent_of_minimal`.
- `Dynamics.exists_nontrivial_isMultipleRecurrent`,
  `Dynamics.exists_nontrivial_not_isMultipleRecurrent_noncompact`,
  `Dynamics.exists_nontrivial_not_isMultipleRecurrent_noncommuting`.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter Metric
open scoped Topology

/-! ### Section 1: Multiple Recurrence and Sequential Birkhoff Recurrence -/

section MultipleRecurrenceDefs

private lemma exists_pos_le_finset {ι : Type*} (P : Finset ι) {r : ℝ} (hr : 0 < r)
    (f : ∀ p ∈ P, ℝ) (hf : ∀ p hp, 0 < f p hp) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ p hp, δ ≤ f p hp := by
  classical
  let S : Finset ℝ := insert r (P.attach.image fun p ↦ f p.1 p.2)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr fun t ht ↦ ?_,
    Finset.min'_le S r (Finset.mem_insert_self _ _), fun p hp ↦
      Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩))⟩
  rcases Finset.mem_insert.mp ht with rfl | ht'
  · exact hr
  · rcases Finset.mem_image.mp ht' with ⟨q, _, rfl⟩; exact hf q.1 q.2

section Topological

variable {X : Type*} [TopologicalSpace X] {l : ℕ}

/-- A point $x \in X$ is *multiply recurrent* for a finite family $T : \mathrm{Fin}\,l \to X \to X$
if there exists a strictly increasing sequence of positive integers $n : \mathbb{N} \to \mathbb{N}$
such that $(T_i)^{[n(k)]}(x) \to x$ as $k \to \infty$ for every $i \in \mathrm{Fin}\,l$. -/
def IsMultipleRecurrent (T : Fin l → X → X) (x : X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∀ i : Fin l, Tendsto (fun k ↦ (T i)^[n k] x) atTop (𝓝 x)

/-- Definitional unfolding of `Dynamics.IsMultipleRecurrent`. -/
lemma isMultipleRecurrent_def (T : Fin l → X → X) (x : X) :
    IsMultipleRecurrent T x =
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧
        ∀ i : Fin l, Tendsto (fun k ↦ (T i)^[n k] x) atTop (𝓝 x)) := rfl

/-- Simp characterization of `Dynamics.IsMultipleRecurrent`. -/
@[simp, grind =]
lemma isMultipleRecurrent_iff {T : Fin l → X → X} {x : X} :
    IsMultipleRecurrent T x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧
        ∀ i : Fin l, Tendsto (fun k ↦ (T i)^[n k] x) atTop (𝓝 x) := Iff.rfl

/-- Every multiply recurrent point for a family $T$ is individually recurrent for each map $T_i$. -/
theorem IsMultipleRecurrent.isRecurrentPt {T : Fin l → X → X} {x : X}
    (hx : IsMultipleRecurrent T x) (i : Fin l) : IsRecurrentPt (T i) x := by
  rcases hx with ⟨n, hmono, _, htend⟩
  rw [isRecurrentPt_iff_forall_nhds]; intro U hU M
  rcases Filter.eventually_atTop.mp (htend i hU) with ⟨K, hK⟩
  exact ⟨n (max K M), (le_max_right K M).trans (hmono.id_le _), hK _ (le_max_left K M)⟩

/-- Multiple recurrence pushes forward along any continuous semiconjugacy $\pi : Y \to X$
intertwining two families $S$ and $T$. -/
theorem IsMultipleRecurrent.of_semiconj {Y : Type*} [TopologicalSpace Y] {S : Fin l → Y → Y}
    {T : Fin l → X → X} {π : Y → X} (hπ : Continuous π)
    (hsemi : ∀ i, Function.Semiconj π (S i) (T i)) {y : Y} (hy : IsMultipleRecurrent S y) :
    IsMultipleRecurrent T (π y) := by
  rcases hy with ⟨n, hmono, hpos, htend⟩
  refine ⟨n, hmono, hpos, fun i ↦ ?_⟩
  rw [show (fun k ↦ (T i)^[n k] (π y)) = fun k ↦ π ((S i)^[n k] y) from
    funext fun k ↦ ((hsemi i).iterate_right (n k) y).symm]
  exact (hπ.tendsto y).comp (htend i)

end Topological

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {l : ℕ}

/-- Cofinal metric characterization of `Dynamics.IsMultipleRecurrent` on a pseudometric space:
$x$ is multiply recurrent for $T$ if and only if for every $\varepsilon > 0$ and every $N \in
\mathbb{N}$, there exists $n \ge N$ with $n > 0$ such that $d((T_i)^{[n]}(x), x) < \varepsilon$
for all $i \in \mathrm{Fin}\,l$. -/
theorem isMultipleRecurrent_iff_forall_pos_ge {T : Fin l → X → X} {x : X} :
    IsMultipleRecurrent T x ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ ∀ i : Fin l, dist ((T i)^[n] x) x < ε := by
  constructor
  · rintro ⟨n, hmono, hpos, htend⟩ ε hε N
    rcases Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun i ↦
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (htend i) ε hε)) with ⟨K, hK⟩
    exact ⟨n (max K N), (le_max_right K N).trans (hmono.id_le _), hpos _, hK _ (le_max_left K N)⟩
  · intro h
    choose g hg_ge hg_pos hg_dist using fun (k M : ℕ) ↦ h (1 / (k + 1 : ℝ)) (by positivity) M
    let n : ℕ → ℕ := Nat.rec (g 0 1) (fun k prev ↦ g (k + 1) (prev + 1))
    refine ⟨n, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hg_ge (k + 1) (n k + 1)),
      fun k ↦ by cases k with | zero => exact hg_pos 0 1 | succ j => exact hg_pos (j + 1) _,
      fun i ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ (lt_of_lt_of_le ?_
      (by gcongr : (1 : ℝ) / (k + 1) ≤ 1 / (K + 1))).trans hK⟩
    cases k with | zero => exact hg_dist 0 1 i | succ j => exact hg_dist (j + 1) (n j + 1) i

/-- For a single map ($l = 1$) on a pseudometric space, `Dynamics.IsMultipleRecurrent` coincides
with `Dynamics.IsRecurrentPt`. -/
theorem isMultipleRecurrent_fin_one_iff {f : X → X} {x : X} :
    IsMultipleRecurrent (fun _ : Fin 1 ↦ f) x ↔ IsRecurrentPt f x := by
  refine ⟨fun hx ↦ hx.isRecurrentPt 0, fun hx ↦ isMultipleRecurrent_iff_forall_pos_ge.mpr ?_⟩
  intro ε hε N
  rcases isRecurrentPt_iff_forall_nhds.mp hx (ball x ε) (ball_mem_nhds x hε) (max N 1) with
    ⟨n, hn, hball⟩
  exact ⟨n, (le_max_left N 1).trans hn,
    Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn), fun _ ↦ mem_ball.mp hball⟩

/-- Sequential characterization of `Dynamics.IsRecurrentPt` on a pseudometric space: $x \in X$ is
recurrent for $f : X \to X$ if and only if there exists a strictly increasing sequence of positive
integers $n : \mathbb{N} \to \mathbb{N}$ such that $f^{[n(k)]}(x) \to x$ as $k \to \infty$. -/
theorem isRecurrentPt_iff_exists_strictMono_tendsto {f : X → X} {x : X} :
    IsRecurrentPt f x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧
        Tendsto (fun k ↦ f^[n k] x) atTop (𝓝 x) := by
  rw [← isMultipleRecurrent_fin_one_iff, isMultipleRecurrent_iff]
  exact ⟨fun ⟨n, hm, hp, ht⟩ ↦ ⟨n, hm, hp, ht 0⟩, fun ⟨n, hm, hp, ht⟩ ↦ ⟨n, hm, hp, fun _ ↦ ht⟩⟩

/-- **Birkhoff Sequential Recurrence Theorem**: every continuous self-map $f : X \to X$ on a
nonempty compact pseudometric space admits a point $x \in X$ and a strictly increasing sequence of
positive integers $n : \mathbb{N} \to \mathbb{N}$ with $f^{[n(k)]}(x) \to x$. -/
theorem exists_birkhoff_recurrent [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) :
    ∃ (x : X) (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
      Tendsto (fun k ↦ f^[n k] x) atTop (𝓝 x) :=
  let ⟨x, hx⟩ := nonempty_recurrentSet hf; ⟨x, isRecurrentPt_iff_exists_strictMono_tendsto.mp hx⟩

end PseudoMetric

/-- Metric $\varepsilon$-return characterization of `Dynamics.IsMultipleRecurrent`: on a metric
space $(X, d)$, $x$ is multiply recurrent for $T : \mathrm{Fin}\,l \to X \to X$ if and only if for
every $\varepsilon > 0$ there exists $n > 0$ such that $d((T_i)^{[n]}(x), x) < \varepsilon$ for
all $i \in \mathrm{Fin}\,l$. -/
theorem isMultipleRecurrent_iff_forall_pos {X : Type*} [MetricSpace X] {l : ℕ}
    {T : Fin l → X → X} {x : X} :
    IsMultipleRecurrent T x ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ i : Fin l, dist ((T i)^[n] x) x < ε := by
  refine ⟨fun hx ε hε ↦ let ⟨n, _, hp, hd⟩ := isMultipleRecurrent_iff_forall_pos_ge.mp hx ε hε 1;
    ⟨n, hp, hd⟩, fun h ↦ ?_⟩
  by_cases hper : ∃ m : ℕ, 0 < m ∧ ∀ i : Fin l, (T i)^[m] x = x
  · rcases hper with ⟨m, hm, hfix⟩
    refine ⟨fun k ↦ (k + 1) * m, strictMono_nat_of_lt_succ fun k ↦ by nlinarith,
      fun k ↦ Nat.mul_pos (Nat.succ_pos k) hm, fun i ↦ ?_⟩
    have hconst : ∀ k : ℕ, (T i)^[(k + 1) * m] x = x := fun k ↦
      (Function.IsPeriodicPt.trans_dvd (hfix i) ⟨k + 1, by rw [mul_comm]⟩).eq
    simp_rw [hconst]; exact tendsto_const_nhds
  · push Not at hper
    rw [isMultipleRecurrent_iff_forall_pos_ge]; intro ε hε N
    have hex : ∀ m ∈ Finset.Ico 1 N, ∃ i : Fin l, 0 < dist ((T i)^[m] x) x := fun m hm ↦ by
      rcases hper m (Finset.mem_Ico.mp hm).1 with ⟨i, hi⟩; exact ⟨i, dist_pos.mpr hi⟩
    choose idx hidx using hex
    rcases exists_pos_le_finset (Finset.Ico 1 N) hε
      (fun m hm ↦ dist ((T (idx m hm))^[m] x) x) hidx with ⟨δ, hδ_pos, hδ_le_ε, hδ_le⟩
    rcases h δ hδ_pos with ⟨n, hn_pos, hn_dist⟩
    refine ⟨n, ?_, hn_pos, fun i ↦ (hn_dist i).trans_le hδ_le_ε⟩
    by_contra hlt; push Not at hlt
    have hn_mem : n ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hn_pos, hlt⟩
    exact (hn_dist (idx n hn_mem)).not_ge (hδ_le n hn_mem)

end MultipleRecurrenceDefs

/-! ### Section 2: Internal Multi-Index Action and Minimal-Subset Infrastructure -/

section MultiIndexHelpers

section Algebraic

variable {X : Type*} {l : ℕ}

private def foldFamily (T : Fin l → X → X) : List (Fin l) → (Fin l → ℕ) → X → X
  | [], _ => id
  | i :: L, m => (T i)^[m i] ∘ foldFamily T L m

private def iterFamily (T : Fin l → X → X) (m : Fin l → ℕ) : X → X :=
  foldFamily T (List.finRange l) m

private lemma iterFamily_zero (T : Fin l → X → X) : iterFamily T 0 = id := by
  unfold iterFamily; induction List.finRange l with
  | nil => rfl | cons _ _ ih => simp [foldFamily, ih]

private lemma foldFamily_single_of_notMem (T : Fin l → X → X) {L : List (Fin l)} {i : Fin l}
    (hi : i ∉ L) (k : ℕ) : foldFamily T L (Pi.single i k) = id := by
  classical
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp [foldFamily, Pi.single_eq_of_ne (fun h : j = i ↦ hi (h ▸ List.mem_cons_self)),
      ih fun h ↦ hi (List.mem_cons_of_mem j h)]

private lemma iterFamily_single (T : Fin l → X → X) (i : Fin l) (k : ℕ) :
    iterFamily T (Pi.single i k) = (T i)^[k] := by
  classical
  suffices ∀ {L : List (Fin l)}, L.Nodup → i ∈ L → foldFamily T L (Pi.single i k) = (T i)^[k] from
    this (List.nodup_finRange l) (List.mem_finRange i)
  intro L hnd hi; induction L with
  | nil => cases hi
  | cons j L ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi with rfl | hiL
    · simp [foldFamily, foldFamily_single_of_notMem T hnd.1 k]
    · simp [foldFamily, Pi.single_eq_of_ne (fun h : j = i ↦ hnd.1 (h ▸ hiL)), ih hnd.2 hiL]

private lemma commute_foldFamily_iterate {T : Fin l → X → X}
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (L : List (Fin l)) (m : Fin l → ℕ)
    (j : Fin l) (k : ℕ) : Function.Commute ((T j)^[k]) (foldFamily T L m) := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons i L ih => exact ((hcomm j i).iterate_left k |>.iterate_right (m i)).comp_right ih

private lemma iterFamily_add {T : Fin l → X → X} (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (m n : Fin l → ℕ) : iterFamily T (m + n) = iterFamily T m ∘ iterFamily T n := by
  unfold iterFamily; induction List.finRange l with
  | nil => rfl
  | cons i L ih =>
    funext x; simp only [foldFamily, Pi.add_apply, Function.comp_apply, ih]
    rw [Function.iterate_add_apply]
    exact congrArg (T i)^[m i] (commute_foldFamily_iterate hcomm L m i (n i) (foldFamily T L n x))

private lemma iterFamily_add_single {T : Fin l → X → X}
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (m : Fin l → ℕ) (i : Fin l) (k : ℕ) (x : X) :
    iterFamily T (m + Pi.single i k) x = (T i)^[k] (iterFamily T m x) := by
  rw [add_comm, iterFamily_add hcomm, iterFamily_single, Function.comp_apply]

private lemma commute_iterFamily_apply {T : Fin l → X → X}
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (m : Fin l → ℕ) (i : Fin l) (k : ℕ) :
    Function.Commute (iterFamily T m) ((T i)^[k]) :=
  (commute_foldFamily_iterate hcomm (List.finRange l) m i k).symm

private lemma surjective_iterFamily {T : Fin l → X → X} (hsurj : ∀ i, Surjective (T i))
    (m : Fin l → ℕ) : Surjective (iterFamily T m) := by
  unfold iterFamily; induction List.finRange l with
  | nil => exact surjective_id | cons i _ ih => exact ((hsurj i).iterate (m i)).comp ih

@[instance_reducible]
private def familyAddAction (T : Fin l → X → X)
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) : AddAction (Fin l → ℕ) X where
  vadd m x := iterFamily T m x
  zero_vadd x := congrFun (iterFamily_zero T) x
  add_vadd m n x := congrFun (iterFamily_add hcomm m n) x

private lemma mapsTo_iff_vadd_subset {T : Fin l → X → X}
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (K : Set X) :
    (∀ m : Fin l → ℕ, @VAdd.vadd (Fin l → ℕ) (Set X)
      (@Set.vaddSet (Fin l → ℕ) X (familyAddAction T hcomm).toVAdd) m K ⊆ K) ↔
      ∀ i : Fin l, MapsTo (T i) K K := by
  let _ : AddAction (Fin l → ℕ) X := familyAddAction T hcomm
  constructor
  · intro h i x hx
    have hmem : iterFamily T (Pi.single i 1) x ∈ K := h (Pi.single i 1) ⟨x, hx, rfl⟩
    simpa [iterFamily_single] using hmem
  · intro h m; rintro _ ⟨x, hx, rfl⟩
    change iterFamily T m x ∈ K; unfold iterFamily
    induction List.finRange l with
    | nil => exact hx | cons i _ ih => exact (h i).iterate (m i) ih

end Algebraic

section Topological

variable {X : Type*} [TopologicalSpace X] {l : ℕ}

private lemma continuous_iterFamily {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (m : Fin l → ℕ) : Continuous (iterFamily T m) := by
  unfold iterFamily; induction List.finRange l with
  | nil => exact continuous_id | cons i _ ih => exact ((hcont i).iterate (m i)).comp ih

private lemma exists_minimal_family_subset [CompactSpace X] [Nonempty X] {T : Fin l → X → X}
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ M : Set X, M.Nonempty ∧ IsClosed M ∧ (∀ i, MapsTo (T i) M M) ∧
      ∀ K : Set X, K ⊆ M → K.Nonempty → IsClosed K → (∀ i, MapsTo (T i) K K) → K = M := by
  let _ : AddAction (Fin l → ℕ) X := familyAddAction T hcomm
  rcases AddAction.exists_isMinimalSet_univ (Fin l → ℕ) X with ⟨M, hM⟩
  exact ⟨M, hM.nonempty, hM.isClosed, (mapsTo_iff_vadd_subset hcomm M).mp hM.vadd_subset,
    fun K hKM hKne hKcl hKinv ↦ hM.eq_of_subset hKM hKne hKcl
      ((mapsTo_iff_vadd_subset hcomm K).mpr hKinv)⟩

private lemma image_eq_of_minimal_family [T2Space X] {T : Fin l → X → X}
    (hcont : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) {M : Set X}
    (hMne : M.Nonempty) (hMcpt : IsCompact M) (hMinv : ∀ i, MapsTo (T i) M M)
    (hMmin : ∀ K : Set X, K ⊆ M → K.Nonempty → IsClosed K → (∀ i, MapsTo (T i) K K) → K = M)
    (i : Fin l) : T i '' M = M := by
  refine hMmin (T i '' M) (image_subset_iff.mpr (hMinv i)) (hMne.image (T i))
    (hMcpt.image (hcont i)).isClosed fun j ↦ ?_
  rintro _ ⟨x, hxM, rfl⟩; exact ⟨T j x, hMinv j hxM, (hcomm j i x).symm⟩

private lemma minimal_subtype_univ [CompactSpace X] [T2Space X] {T : Fin l → X → X} {M : Set X}
    (hMcl : IsClosed M)
    (hMmin : ∀ K : Set X, K ⊆ M → K.Nonempty → IsClosed K → (∀ i, MapsTo (T i) K K) → K = M)
    {TM : Fin l → M → M} (hTM : ∀ i (x : M), (TM i x).1 = T i x.1) :
    ∀ K : Set M, K.Nonempty → IsClosed K → (∀ i, MapsTo (TM i) K K) → K = Set.univ := by
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hMcl.isCompact
  intro K hKne hKcl hKinv
  have hKimg_inv : ∀ i, MapsTo (T i) ((Subtype.val : M → X) '' K) ((Subtype.val : M → X) '' K) := by
    intro i; rintro _ ⟨y, hyK, rfl⟩; exact ⟨TM i y, hKinv i hyK, hTM i y⟩
  have heq : (Subtype.val : M → X) '' K = M :=
    hMmin _ (Subtype.coe_image_subset M K) (hKne.image _)
      (hKcl.isCompact.image continuous_subtype_val).isClosed hKimg_inv
  ext y; simp only [mem_univ, iff_true]
  have hy : y.1 ∈ (Subtype.val : M → X) '' K := heq.symm ▸ y.2
  rcases hy with ⟨z, hzK, hzy⟩; exact Subtype.ext hzy ▸ hzK

private lemma exists_finset_cover_of_minimal_univ [CompactSpace X] [Nonempty X]
    {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hmin : ∀ K : Set X, K.Nonempty → IsClosed K → (∀ i, MapsTo (T i) K K) → K = Set.univ)
    {V : Set X} (hVo : IsOpen V) (hVne : V.Nonempty) :
    ∃ F : Finset (Fin l → ℕ), ∀ y : X, ∃ m ∈ F, iterFamily T m y ∈ V := by
  let _ : AddAction (Fin l → ℕ) X := familyAddAction T hcomm
  have _ : ContinuousConstVAdd (Fin l → ℕ) X := ⟨fun m ↦ continuous_iterFamily hcont m⟩
  have hM : AddAction.IsMinimalSet (Fin l → ℕ) (Set.univ : Set X) :=
    ⟨univ_nonempty, isClosed_univ, fun _ ↦ subset_univ _, fun K _ hKne hKcl hKinv ↦
      hmin K hKne hKcl ((mapsTo_iff_vadd_subset hcomm K).mp hKinv)⟩
  rcases hVne with ⟨z, hzV⟩
  have hcover : (Set.univ : Set X) ⊆ ⋃ m : Fin l → ℕ, (iterFamily T m) ⁻¹' V := fun y _ ↦ by
    have hzcl : z ∈ closure (AddAction.orbit (Fin l → ℕ) y) := by
      rw [hM.closure_orbit_eq (mem_univ y)]; exact mem_univ z
    rcases mem_closure_iff.mp hzcl V hVo hzV with ⟨_, hwV, ⟨m, rfl⟩⟩; exact mem_iUnion.mpr ⟨m, hwV⟩
  rcases isCompact_univ.elim_finite_subcover (fun m : Fin l → ℕ ↦ (iterFamily T m) ⁻¹' V)
    (fun m ↦ hVo.preimage (continuous_iterFamily hcont m)) hcover with ⟨F, hF⟩
  refine ⟨F, fun y ↦ ?_⟩
  rcases mem_iUnion₂.mp (hF (mem_univ y)) with ⟨m, hmF, hmy⟩; exact ⟨m, hmF, hmy⟩

end Topological

private lemma exists_pos_forall_mem_finset_dist_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Type*} (F : Finset ι) (g : ι → X → X) (hg : ∀ m ∈ F, Continuous (g m))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v : X, dist u v < η → ∀ m ∈ F, dist (g m u) (g m v) < δ := by
  choose η hη_pos hη_dist using fun m (hm : m ∈ F) ↦ Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hg m hm)) δ hδ
  rcases exists_pos_le_finset F zero_lt_one η hη_pos with ⟨η₀, hη₀, _, hle⟩
  exact ⟨η₀, hη₀, fun _ _ huv m hm ↦ hη_dist m hm (huv.trans_le (hle m hm))⟩

end MultiIndexHelpers

/-! ### Section 3: Topological Natural Extension (Inverse Limit) -/

section NaturalExtension

/-- The topological natural extension (inverse limit) of a finite family of self-maps
$T : \mathrm{Fin}\,l \to X \to X$, consisting of coherent backwards-indexed histories
$y : (\mathrm{Fin}\,l \to \mathbb{N}) \to X$ satisfying $T_i(y(m + e_i)) = y(m)$ for all
$i \in \mathrm{Fin}\,l$ and $m \in \mathbb{N}^l$. -/
abbrev NaturalExtension {X : Type*} {l : ℕ} (T : Fin l → X → X) : Type _ :=
  {y : (Fin l → ℕ) → X // ∀ (i : Fin l) (m : Fin l → ℕ), T i (y (m + Pi.single i 1)) = y m}

/-- The canonical coordinate projection $\pi : \mathrm{NaturalExtension}(T) \to X$ sending a
coherent history $y$ to its zero-index coordinate $y(0)$. -/
def naturalExtensionProj {X : Type*} {l : ℕ} (T : Fin l → X → X) : NaturalExtension T → X :=
  fun y ↦ y.1 0

/-- Definitional unfolding of `Dynamics.naturalExtensionProj`. -/
lemma naturalExtensionProj_def {X : Type*} {l : ℕ} (T : Fin l → X → X) (y : NaturalExtension T) :
    naturalExtensionProj T y = y.1 0 := rfl

/-- The natural extension of a finite family of self-maps on a metric space is metrizable. -/
theorem metrizableSpace_naturalExtension {X : Type*} [MetricSpace X] {l : ℕ}
    (T : Fin l → X → X) : TopologicalSpace.MetrizableSpace (NaturalExtension T) := by
  let _ : MetricSpace ((Fin l → ℕ) → X) := PiCountable.metricSpace; exact inferInstance

section Topological

variable {X : Type*} [TopologicalSpace X] {l : ℕ}

/-- The coordinate projection `Dynamics.naturalExtensionProj` is continuous. -/
theorem continuous_naturalExtensionProj (T : Fin l → X → X) :
    Continuous (naturalExtensionProj T) :=
  (continuous_apply (0 : Fin l → ℕ)).comp continuous_subtype_val

/-- The natural extension of a finite family of continuous maps on a compact Hausdorff space is
compact. -/
theorem compactSpace_naturalExtension [CompactSpace X] [T2Space X] {T : Fin l → X → X}
    (hcont : ∀ i, Continuous (T i)) : CompactSpace (NaturalExtension T) := by
  have heq : {y : (Fin l → ℕ) → X |
      ∀ (i : Fin l) (m : Fin l → ℕ), T i (y (m + Pi.single i 1)) = y m} =
      ⋂ (i : Fin l) (m : Fin l → ℕ), {y | T i (y (m + Pi.single i 1)) = y m} := by ext y; simp
  have hcl : IsClosed {y : (Fin l → ℕ) → X |
      ∀ (i : Fin l) (m : Fin l → ℕ), T i (y (m + Pi.single i 1)) = y m} := by
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_iInter fun m ↦
      isClosed_eq ((hcont i).comp (continuous_apply _)) (continuous_apply m)
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- For a finite commuting family of continuous surjections on a compact Hausdorff space, the
natural-extension projection `Dynamics.naturalExtensionProj` is surjective. -/
theorem surjective_naturalExtensionProj [CompactSpace X] [T2Space X] {T : Fin l → X → X}
    (hcont : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hsurj : ∀ i, Surjective (T i)) : Surjective (naturalExtensionProj T) := by
  intro x₀
  choose z hz using fun N : ℕ ↦ surjective_iterFamily hsurj (fun _ ↦ N) x₀
  let u : ℕ → (Fin l → ℕ) → X := fun N m ↦ iterFamily T (fun j ↦ N - m j) (z N)
  have hy_ex : ∃ y ∈ (Set.univ : Set ((Fin l → ℕ) → X)), ClusterPt y (Filter.map u atTop) :=
    isCompact_univ.exists_clusterPt (by simp)
  rcases hy_ex with ⟨y, _, hy⟩
  have hy_map : MapClusterPt y atTop u := hy
  have hy_coh : ∀ (i : Fin l) (m : Fin l → ℕ), T i (y (m + Pi.single i 1)) = y m := by
    intro i m
    refine (isClosed_eq ((hcont i).comp (continuous_apply (m + Pi.single i 1)))
      (continuous_apply m)).mem_of_mapClusterPt hy_map ?_
    filter_upwards [Filter.eventually_gt_atTop (m i)] with N hN
    classical
    let m' : Fin l → ℕ := m + Pi.single i 1
    have hfun : (fun j ↦ N - m j) = (fun j ↦ N - m' j) + Pi.single i 1 := by
      funext j; by_cases hji : j = i
      · subst hji; simp only [m', Pi.add_apply, Pi.single_eq_same]; omega
      · simp [m', Pi.single_eq_of_ne hji]
    change T i (iterFamily T (fun j ↦ N - m' j) (z N)) = iterFamily T (fun j ↦ N - m j) (z N)
    rw [hfun, iterFamily_add_single hcomm, Function.iterate_one]
  refine ⟨⟨y, hy_coh⟩, (isClosed_eq (continuous_apply 0) continuous_const).mem_of_mapClusterPt
    hy_map (Eventually.of_forall fun N ↦ ?_)⟩
  change iterFamily T (fun j ↦ N - (0 : Fin l → ℕ) j) (z N) = x₀
  simpa using hz N

/-- The natural extension of a finite commuting family of continuous surjections on a nonempty
compact Hausdorff space is nonempty. -/
theorem nonempty_naturalExtension [CompactSpace X] [T2Space X] [Nonempty X] {T : Fin l → X → X}
    (hcont : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hsurj : ∀ i, Surjective (T i)) : Nonempty (NaturalExtension T) :=
  let ⟨y, _⟩ := surjective_naturalExtensionProj hcont hcomm hsurj (Classical.arbitrary X); ⟨y⟩

/-- The lifted homeomorphism $\widehat{T}_i : \mathrm{NaturalExtension}(T) \simeq_t
\mathrm{NaturalExtension}(T)$ induced by the $i$-th map $T_i$ of a commuting continuous family. -/
def naturalExtensionLift (T : Fin l → X → X) (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i : Fin l) :
    NaturalExtension T ≃ₜ NaturalExtension T where
  toFun y := ⟨fun m ↦ T i (y.1 m), fun j m ↦ by rw [hcomm j i, y.2 j m]⟩
  invFun y := ⟨fun m ↦ y.1 (m + Pi.single i 1), fun j m ↦ by
    dsimp only; rw [add_right_comm, y.2 j (m + Pi.single i 1)]⟩
  left_inv y := Subtype.ext <| funext fun m ↦ y.2 i m
  right_inv y := Subtype.ext <| funext fun m ↦ y.2 i m
  continuous_toFun :=
    (continuous_pi fun m ↦ (hcont i).comp ((continuous_apply m).comp
      (continuous_subtype_val (p := fun y : (Fin l → ℕ) → X ↦ _)))).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun m ↦ (continuous_apply (m + Pi.single i 1)).comp
      (continuous_subtype_val (p := fun y : (Fin l → ℕ) → X ↦ _))).subtype_mk _

/-- Coordinate evaluation of `Dynamics.naturalExtensionLift`. -/
@[simp]
lemma naturalExtensionLift_apply_val {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i : Fin l) (y : NaturalExtension T)
    (m : Fin l → ℕ) : (naturalExtensionLift T hcont hcomm i y).1 m = T i (y.1 m) := rfl

/-- Coordinate evaluation of the inverse of `Dynamics.naturalExtensionLift`. -/
@[simp]
lemma naturalExtensionLift_symm_apply_val {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i : Fin l) (y : NaturalExtension T)
    (m : Fin l → ℕ) :
    ((naturalExtensionLift T hcont hcomm i).symm y).1 m = y.1 (m + Pi.single i 1) := rfl

/-- The coordinate projection `Dynamics.naturalExtensionProj` semiconjugates each lifted
homeomorphism $\widehat{T}_i$ to $T_i$. -/
@[simp]
theorem naturalExtensionProj_lift {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i : Fin l) (y : NaturalExtension T) :
    naturalExtensionProj T (naturalExtensionLift T hcont hcomm i y) =
      T i (naturalExtensionProj T y) := rfl

/-- The lifted homeomorphisms `Dynamics.naturalExtensionLift` pairwise commute. -/
theorem commute_naturalExtensionLift {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (i j : Fin l) :
    Function.Commute (naturalExtensionLift T hcont hcomm i)
      (naturalExtensionLift T hcont hcomm j) := fun y ↦
  Subtype.ext <| funext fun m ↦ hcomm i j (y.1 m)

end Topological

end NaturalExtension

/-! ### Section 4: Furstenberg--Weiss Multiple Recurrence Theorems -/

section FurstenbergWeiss

private lemma commute_homeo_symm {X : Type*} [TopologicalSpace X] {f : X → X} {e : X ≃ₜ X}
    (h : Function.Commute f e) : Function.Commute f e.symm := fun x ↦ by
  have h1 := h (e.symm x); rw [e.apply_symm_apply] at h1
  exact (e.symm_apply_eq.mpr h1).symm

private lemma homeo_iterate_symm_iterate {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X)
    (n : ℕ) (x : X) : e^[n] (e.symm^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply, ih]

private lemma exists_block_orbit {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    {l : ℕ} (S : Fin (l + 1) → Z ≃ₜ Z) (hcomm : ∀ i j, Function.Commute (S i) (S j))
    (hmin : ∀ K : Set Z, K.Nonempty → IsClosed K → (∀ i, MapsTo (S i) K K) → K = Set.univ)
    (ih : ∀ (R : Fin l → Z → Z), (∀ i, Continuous (R i)) →
      (∀ i j, Function.Commute (R i) (R j)) →
      ∀ η : ℝ, 0 < η → ∃ (y : Z) (q : ℕ), 0 < q ∧ ∀ i, dist ((R i)^[q] y) y < η)
    {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∃ (z : ℕ → Z) (d : ℕ → ℕ), (∀ j < K, 0 < d j) ∧
      ∀ a b : ℕ, a < b → b ≤ K → ∀ i : Fin (l + 1),
        dist ((S i)^[∑ j ∈ Finset.Ico a b, d j] (z b)) (z a) < r := by
  let Sfun : Fin (l + 1) → Z → Z := fun i ↦ S i
  have hScont : ∀ i, Continuous (Sfun i) := fun i ↦ (S i).continuous
  let R : Fin l → Z → Z := fun j ↦ (S j.castSucc) ∘ (S (Fin.last l)).symm
  have hRcont : ∀ j, Continuous (R j) :=
    fun j ↦ (S j.castSucc).continuous.comp (S (Fin.last l)).symm.continuous
  have hS_symm : ∀ i j, Function.Commute (S i) (S j).symm :=
    fun i j ↦ commute_homeo_symm (hcomm i j)
  have hRcomm : ∀ j₁ j₂, Function.Commute (R j₁) (R j₂) := fun j₁ j₂ z ↦ by
    change S j₁.castSucc ((S (Fin.last l)).symm (S j₂.castSucc ((S (Fin.last l)).symm z))) =
      S j₂.castSucc ((S (Fin.last l)).symm (S j₁.castSucc ((S (Fin.last l)).symm z)))
    rw [← hS_symm j₂.castSucc (Fin.last l), hcomm j₁.castSucc j₂.castSucc,
      hS_symm j₁.castSucc (Fin.last l)]
  have hR_iter : ∀ (j : Fin l) (q : ℕ) (z : Z),
      (R j)^[q] z = (S j.castSucc)^[q] ((S (Fin.last l)).symm^[q] z) :=
    fun j q z ↦ congrFun ((hS_symm j.castSucc (Fin.last l)).comp_iterate q) z
  have hiter_comm_R : ∀ (m : Fin (l + 1) → ℕ) (j : Fin l) (q : ℕ),
      Function.Commute (iterFamily Sfun m) ((R j)^[q]) := fun m j q ↦
    (((by simpa using commute_iterFamily_apply hcomm m j.castSucc 1 :
        Function.Commute (iterFamily Sfun m) (S j.castSucc)).comp_right
      (commute_homeo_symm (by
        simpa using commute_iterFamily_apply hcomm m (Fin.last l) 1)))).iterate_right q
  induction K with
  | zero =>
    exact ⟨fun _ ↦ Classical.arbitrary Z, fun _ ↦ 1, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ _ _ ↦ by omega⟩
  | succ K ihK =>
    rcases ihK with ⟨z, d, hd_pos, hdist⟩
    let P := (Finset.range K) ×ˢ (Finset.univ : Finset (Fin (l + 1)))
    have hcont_at : ∀ p ∈ P, ∃ δ > 0, ∀ w : Z, dist w (z K) < δ →
        dist ((S p.2)^[∑ j ∈ Finset.Ico p.1 K, d j] w) (z p.1) < r := fun p hp ↦ by
      have haK : p.1 < K := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      rcases Metric.mem_nhds_iff.mp ((((S p.2).continuous.iterate _).continuousAt)
        (isOpen_ball.mem_nhds (hdist p.1 K haK le_rfl p.2))) with ⟨δ, hδ, hsub⟩
      exact ⟨δ, hδ, fun w hw ↦ hsub hw⟩
    choose δ_f hδ_f_pos hδ_f_spec using hcont_at
    rcases exists_pos_le_finset P hr δ_f hδ_f_pos with ⟨δ, hδ_pos, hδ_le_r, hδ_le⟩
    rcases exists_finset_cover_of_minimal_univ hScont hcomm hmin isOpen_ball
      ⟨z K, mem_ball_self (half_pos hδ_pos)⟩ with ⟨F, hF⟩
    rcases exists_pos_forall_mem_finset_dist_lt F (fun m ↦ iterFamily Sfun m)
      (fun m _ ↦ continuous_iterFamily hScont m) (half_pos hδ_pos) with ⟨η, hη, hη_uc⟩
    rcases ih R hRcont hRcomm η hη with ⟨y, q, hq_pos, hq_dist⟩
    rcases hF y with ⟨m, hmF, hm_ball⟩
    let w : Z := iterFamily Sfun m y
    have hw_dist : dist w (z K) < δ / 2 := mem_ball.mp hm_ball
    let z' : ℕ → Z := fun k ↦ if k = K + 1 then (S (Fin.last l)).symm^[q] w else z k
    let d' : ℕ → ℕ := fun j ↦ if j = K then q else d j
    have hstep_dist : ∀ i : Fin (l + 1), dist ((S i)^[q] (z' (K + 1))) (z K) < δ := fun i ↦ by
      rw [show z' (K + 1) = (S (Fin.last l)).symm^[q] w by simp [z']]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [homeo_iterate_symm_iterate (S (Fin.last l)) q w]
        exact hw_dist.trans (half_lt_self hδ_pos)
      · rw [← hR_iter j q w, (hiter_comm_R m j q y).symm]
        exact (dist_triangle _ w _).trans_lt <|
          (add_lt_add (hη_uc ((R j)^[q] y) y (hq_dist j) m hmF) hw_dist).trans_eq (add_halves δ)
    refine ⟨z', d', fun j hj ↦ by by_cases hjk : j = K <;> simp [d', hjk, hq_pos, hd_pos,
      show ¬j = K → j < K by omega], fun a b hab hb i ↦ ?_⟩
    by_cases hbK : b ≤ K
    · have hsum : ∑ j ∈ Finset.Ico a b, d' j = ∑ j ∈ Finset.Ico a b, d j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := (Finset.mem_Ico.mp hj).2; simp [d', show j ≠ K by omega]
      rw [show z' a = z a by simp [z', show a ≠ K + 1 by omega],
        show z' b = z b by simp [z', show b ≠ K + 1 by omega], hsum]
      exact hdist a b hab hbK i
    · rw [show b = K + 1 by omega, show z' a = z a by simp [z', show a ≠ K + 1 by omega]]
      by_cases haK : a = K
      · rw [haK, show ∑ j ∈ Finset.Ico K (K + 1), d' j = q by simp [d']]
        exact (hstep_dist i).trans_le hδ_le_r
      · have ha_lt : a < K := by omega
        have h1 : ∑ j ∈ Finset.Ico a K, d' j = ∑ j ∈ Finset.Ico a K, d j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have := (Finset.mem_Ico.mp hj).2; simp [d', show j ≠ K by omega]
        rw [show ∑ j ∈ Finset.Ico a (K + 1), d' j = (∑ j ∈ Finset.Ico a K, d j) + q by
          rw [Finset.sum_Ico_succ_top ha_lt.le, h1]; simp [d'], Function.iterate_add_apply]
        have hp : (a, i) ∈ P :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_lt, Finset.mem_univ i⟩
        exact hδ_f_spec (a, i) hp _ ((hstep_dist i).trans_le (hδ_le (a, i) hp))

private lemma furstenbergWeiss_homeo_minimal_step {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] {l : ℕ} (S : Fin (l + 1) → Z ≃ₜ Z)
    (hcomm : ∀ i j, Function.Commute (S i) (S j))
    (hmin : ∀ K : Set Z, K.Nonempty → IsClosed K → (∀ i, MapsTo (S i) K K) → K = Set.univ)
    (ih : ∀ (R : Fin l → Z → Z), (∀ i, Continuous (R i)) →
      (∀ i j, Function.Commute (R i) (R j)) →
      ∀ η : ℝ, 0 < η → ∃ (y : Z) (q : ℕ), 0 < q ∧ ∀ i, dist ((R i)^[q] y) y < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : Z) (n : ℕ), 0 < n ∧ ∀ i : Fin (l + 1), dist ((S i)^[n] z) z < ε := by
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  rcases Metric.totallyBounded_iff.mp (isCompact_univ (X := Z)).totallyBounded
    (r / 2) (half_pos hr) with ⟨t, ht_fin, ht_cov⟩
  let tfin : Finset Z := ht_fin.toFinset
  rcases exists_block_orbit S hcomm hmin ih hr tfin.card with ⟨z, d, hd_pos, hdist⟩
  have hmem_net : ∀ k : Fin (tfin.card + 1), ∃ c : tfin, dist (z k.1) c.1 < r / 2 := fun k ↦ by
    rcases mem_iUnion₂.mp (ht_cov (mem_univ (z k.1))) with ⟨c, hct, hcball⟩
    exact ⟨⟨c, ht_fin.mem_toFinset.mpr hct⟩, mem_ball.mp hcball⟩
  choose c hc using hmem_net
  rcases Fintype.exists_ne_map_eq_of_card_lt c (by simp : Fintype.card tfin <
      Fintype.card (Fin (tfin.card + 1))) with ⟨u, v, huv, hc_eq⟩
  have hpair : ∃ a b : Fin (tfin.card + 1), a.1 < b.1 ∧ c a = c b :=
    (lt_or_gt_of_ne huv).elim (fun h ↦ ⟨u, v, h, hc_eq⟩) (fun h ↦ ⟨v, u, h, hc_eq.symm⟩)
  rcases hpair with ⟨a, b, hab, hcab⟩
  let n : ℕ := ∑ j ∈ Finset.Ico a.1 b.1, d j
  refine ⟨z b.1, n, lt_of_lt_of_le (hd_pos a.1 (hab.trans_le (Nat.le_of_lt_succ b.2)))
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)),
    fun i ↦ ?_⟩
  have hdist_ab : dist (z a.1) (z b.1) < r :=
    (dist_triangle _ (c a).1 _).trans_lt <| by
      have hcb : dist (z b.1) (c a).1 < r / 2 := hcab ▸ hc b
      rw [dist_comm (c a).1 (z b.1)]
      exact (add_lt_add (hc a) hcb).trans_eq (add_halves r)
  exact (dist_triangle _ (z a.1) _).trans_lt <|
    (add_lt_add (hdist a.1 b.1 hab (Nat.le_of_lt_succ b.2) i) hdist_ab).trans_eq (add_halves ε)

/-- **Furstenberg--Weiss Topological Multiple $\varepsilon$-Recurrence Theorem**: for any finite
commuting family of continuous self-maps $T : \mathrm{Fin}\,l \to X \to X$ on a nonempty compact
metric space $X$ and any $\varepsilon > 0$, there exist $x \in X$ and an integer $n > 0$ such that
$d((T_i)^{[n]}(x), x) < \varepsilon$ for all $i \in \mathrm{Fin}\,l$. -/
theorem exists_multiple_eps_recurrence.{u} {l : ℕ} :
    ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
      {T : Fin l → X → X}, (∀ i, Continuous (T i)) →
      (∀ i j, Function.Commute (T i) (T j)) →
      ∀ {ε : ℝ}, 0 < ε → ∃ (x : X) (n : ℕ), 0 < n ∧ ∀ i : Fin l, dist ((T i)^[n] x) x < ε := by
  induction l with
  | zero =>
    intro X _ _ _ _ _ _ _ _
    exact ⟨Classical.arbitrary X, 1, Nat.one_pos, fun i ↦ Fin.elim0 i⟩
  | succ l ih =>
    intro X _ _ _ T hcont hcomm ε hε
    rcases exists_minimal_family_subset hcomm with ⟨M, hMne, hMcl, hMinv, hMmin⟩
    have _ : CompactSpace M := isCompact_iff_compactSpace.mp hMcl.isCompact
    have _ : Nonempty M := hMne.to_subtype
    let TM : Fin (l + 1) → M → M := fun i x ↦ ⟨T i x.1, hMinv i x.2⟩
    have hTMcont : ∀ i, Continuous (TM i) :=
      fun i ↦ ((hcont i).comp continuous_subtype_val).subtype_mk _
    have hTMcomm : ∀ i j, Function.Commute (TM i) (TM j) := fun i j x ↦ Subtype.ext (hcomm i j x.1)
    have hTMsurj : ∀ i, Surjective (TM i) := fun i ⟨y, hyM⟩ ↦ by
      have himg := image_eq_of_minimal_family hcont hcomm hMne hMcl.isCompact hMinv hMmin i
      rcases himg ▸ hyM with ⟨x, hxM, hxy⟩; exact ⟨⟨x, hxM⟩, Subtype.ext hxy⟩
    let _ : MetricSpace ((Fin (l + 1) → ℕ) → M) := PiCountable.metricSpace
    have _ : CompactSpace (NaturalExtension TM) := compactSpace_naturalExtension hTMcont
    have _ : Nonempty (NaturalExtension TM) := nonempty_naturalExtension hTMcont hTMcomm hTMsurj
    let S := naturalExtensionLift TM hTMcont hTMcomm
    have hScomm : ∀ i j, Function.Commute (S i) (S j) :=
      commute_naturalExtensionLift hTMcont hTMcomm
    let π : NaturalExtension TM → X := fun y ↦ (naturalExtensionProj TM y).1
    rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
      (continuous_subtype_val.comp (continuous_naturalExtensionProj TM))) ε hε with
      ⟨ε', hε', hπ_uc⟩
    rcases exists_minimal_family_subset (T := fun i ↦ (S i : NaturalExtension TM → _)) hScomm with
      ⟨Y₀, hY₀ne, hY₀cl, hY₀inv, hY₀min⟩
    have _ : CompactSpace Y₀ := isCompact_iff_compactSpace.mp hY₀cl.isCompact
    have _ : Nonempty Y₀ := hY₀ne.to_subtype
    have hY₀inv_symm : ∀ i, MapsTo (S i).symm Y₀ Y₀ := fun i y hy ↦ by
      have himg := image_eq_of_minimal_family (fun i ↦ (S i).continuous) hScomm hY₀ne
        hY₀cl.isCompact hY₀inv hY₀min i
      rcases himg ▸ hy with ⟨w, hw, rfl⟩; simpa using hw
    let S₀ : Fin (l + 1) → Y₀ ≃ₜ Y₀ := fun i ↦
      { toFun := fun y ↦ ⟨S i y.1, hY₀inv i y.2⟩
        invFun := fun y ↦ ⟨(S i).symm y.1, hY₀inv_symm i y.2⟩
        left_inv := fun y ↦ Subtype.ext ((S i).symm_apply_apply y.1)
        right_inv := fun y ↦ Subtype.ext ((S i).apply_symm_apply y.1)
        continuous_toFun := ((S i).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((S i).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    rcases furstenbergWeiss_homeo_minimal_step S₀ (fun i j y ↦ Subtype.ext (hScomm i j y.1))
      (minimal_subtype_univ (T := fun i ↦ (S i : NaturalExtension TM → _)) hY₀cl hY₀min
        (TM := fun i ↦ (S₀ i : Y₀ → Y₀)) (fun _ _ ↦ rfl))
      (fun R hRc hRcm η hη ↦ ih hRc hRcm hη) hε' with ⟨z, n, hn_pos, hz_dist⟩
    refine ⟨π z.1, n, hn_pos, fun i ↦ ?_⟩
    have hsemi : Function.Semiconj π (S i) (T i) := fun _ ↦ rfl
    have hsub : Function.Semiconj (Subtype.val : Y₀ → NaturalExtension TM) (S₀ i) (S i) :=
      fun _ ↦ rfl
    rw [show (T i)^[n] (π z.1) = π ((S₀ i)^[n] z).1 by
      rw [hsub.iterate_right n z, hsemi.iterate_right n z.1]]
    exact hπ_uc (hz_dist i)

private lemma dense_isMultipleRecurrent_of_minimal_of_eps {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {l : ℕ} {T : Fin l → X → X}
    (hcont : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hmin : ∀ K : Set X, K.Nonempty → IsClosed K → (∀ i, MapsTo (T i) K K) → K = Set.univ)
    (heps : ∀ ε : ℝ, 0 < ε → ∃ (y : X) (n : ℕ), 0 < n ∧ ∀ i, dist ((T i)^[n] y) y < ε) :
    Dense {x : X | IsMultipleRecurrent T x} := by
  let U : ℕ → Set X := fun k ↦
    {x : X | ∃ n : ℕ, 0 < n ∧ ∀ i : Fin l, dist ((T i)^[n] x) x < 1 / (k + 1 : ℝ)}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ by
    have heq : U k = ⋃ (n : ℕ) (_ : 0 < n),
        ⋂ i : Fin l, {x : X | dist ((T i)^[n] x) x < 1 / (k + 1 : ℝ)} := by ext x; simp [U]
    rw [heq]
    exact isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_lt (Continuous.dist ((hcont i).iterate n) continuous_id) continuous_const
  have hU_dense : ∀ k : ℕ, Dense (U k) := fun k ↦ dense_iff_inter_open.mpr fun V hVo hVne ↦ by
    rcases exists_finset_cover_of_minimal_univ hcont hcomm hmin hVo hVne with ⟨F, hF⟩
    rcases exists_pos_forall_mem_finset_dist_lt F (fun m ↦ iterFamily T m)
      (fun m _ ↦ continuous_iterFamily hcont m) (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) with
      ⟨δ, hδ, hδ_uc⟩
    rcases heps δ hδ with ⟨y, n, hn_pos, hy_dist⟩
    rcases hF y with ⟨m, hmF, hmyV⟩
    refine ⟨iterFamily T m y, hmyV, n, hn_pos, fun i ↦ ?_⟩
    rw [(commute_iterFamily_apply hcomm m i n y).symm]
    exact hδ_uc ((T i)^[n] y) y (hy_dist i) m hmF
  refine (dense_iInter_of_isOpen hU_open hU_dense).mono fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, isMultipleRecurrent_iff_forall_pos]
  intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rcases mem_iInter.mp hx k with ⟨n, hn_pos, hn_dist⟩
  exact ⟨n, hn_pos, fun i ↦ (hn_dist i).trans hk⟩

/-- Direct universal equivalence between the sequential and $\varepsilon$-recurrence forms of the
Furstenberg--Weiss theorem for any fixed family size $l \in \mathbb{N}$ (proved directly via Baire
category on a minimal compact invariant subset). -/
theorem furstenbergWeissSequential_iff_eps.{u} (l : ℕ) :
    (∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : Fin l → X → X), (∀ i, Continuous (T i)) →
        (∀ i j, Function.Commute (T i) (T j)) →
        ∃ x : X, IsMultipleRecurrent T x) ↔
    (∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : Fin l → X → X), (∀ i, Continuous (T i)) →
        (∀ i j, Function.Commute (T i) (T j)) →
        ∀ ε : ℝ, 0 < ε → ∃ (x : X) (n : ℕ), 0 < n ∧ ∀ i, dist ((T i)^[n] x) x < ε) := by
  refine ⟨fun hseq X _ _ _ T hc hcm ε hε ↦
    let ⟨x, hx⟩ := hseq X T hc hcm
    let ⟨n, hn, hd⟩ := isMultipleRecurrent_iff_forall_pos.mp hx ε hε; ⟨x, n, hn, hd⟩,
    fun heps X _ _ _ T hcont hcomm ↦ ?_⟩
  rcases exists_minimal_family_subset hcomm with ⟨M, hMne, hMcl, hMinv, hMmin⟩
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hMcl.isCompact
  have _ : Nonempty M := hMne.to_subtype
  let TM : Fin l → M → M := fun i x ↦ ⟨T i x.1, hMinv i x.2⟩
  have hTMcont : ∀ i, Continuous (TM i) :=
    fun i ↦ ((hcont i).comp continuous_subtype_val).subtype_mk _
  have hTMcomm : ∀ i j, Function.Commute (TM i) (TM j) := fun i j x ↦ Subtype.ext (hcomm i j x.1)
  rcases (dense_isMultipleRecurrent_of_minimal_of_eps hTMcont hTMcomm
    (minimal_subtype_univ hMcl hMmin (TM := TM) (fun _ _ ↦ rfl))
    (heps M TM hTMcont hTMcomm)).nonempty with ⟨x, hx⟩
  exact ⟨x.1, hx.of_semiconj continuous_subtype_val (fun _ _ ↦ rfl)⟩

/-- **Furstenberg--Weiss Sequential Multiple Recurrence Theorem**: for any finite commuting family
of continuous self-maps $T : \mathrm{Fin}\,l \to X \to X$ on a nonempty compact metric space $X$,
there exists a multiply recurrent point $x \in X$, i.e., a strictly increasing sequence of positive
integers $n : \mathbb{N} \to \mathbb{N}$ such that $(T_i)^{[n(k)]}(x) \to x$ for all
$i \in \mathrm{Fin}\,l$. -/
theorem exists_isMultipleRecurrent {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {l : ℕ} {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) : ∃ x : X, IsMultipleRecurrent T x :=
  (furstenbergWeissSequential_iff_eps l).mpr
    (fun _ _ _ _ _ hc hcm _ hε ↦ exists_multiple_eps_recurrence hc hcm hε) X T hcont hcomm

/-- On a minimal nonempty compact metric system $(X, T)$ for a finite commuting family of
continuous self-maps $T : \mathrm{Fin}\,l \to X \to X$, the set of multiply recurrent points is
dense in $X$. -/
theorem dense_isMultipleRecurrent_of_minimal {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {l : ℕ} {T : Fin l → X → X} (hcont : ∀ i, Continuous (T i))
    (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (hmin : ∀ K : Set X, K.Nonempty → IsClosed K → (∀ i, MapsTo (T i) K K) → K = Set.univ) :
    Dense {x : X | IsMultipleRecurrent T x} :=
  dense_isMultipleRecurrent_of_minimal_of_eps hcont hcomm hmin
    (fun _ hε ↦ exists_multiple_eps_recurrence hcont hcomm hε)

end FurstenbergWeiss

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` non-vacuity witness for `Dynamics.IsMultipleRecurrent`: on the compact
metric space `unitInterval`, the commuting family $(x \mapsto 1 - x, \mathrm{id})$ admits the
non-fixed multiply recurrent point $0$ (with return sequence $n(k) = 2(k + 1)$). -/
theorem exists_nontrivial_isMultipleRecurrent :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X)
      (T : Fin 2 → X → X) (x : X),
      (∀ i, Continuous (T i)) ∧ (∀ i j, Function.Commute (T i) (T j)) ∧
      T 0 x ≠ x ∧ IsMultipleRecurrent T x := by
  let T : Fin 2 → unitInterval → unitInterval := ![unitInterval.symm, id]
  refine ⟨unitInterval, inferInstance, inferInstance, inferInstance, T, 0,
    fun i ↦ by fin_cases i; exacts [unitInterval.continuous_symm, continuous_id],
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun h ↦ by have hval := congrArg Subtype.val h; simp [T] at hval,
    fun k ↦ 2 * (k + 1),
    strictMono_nat_of_lt_succ fun k ↦ Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) Nat.two_pos,
    fun k ↦ Nat.mul_pos Nat.two_pos (Nat.succ_pos k), fun i ↦ ?_⟩
  fin_cases i
  · have hper : Function.IsPeriodicPt unitInterval.symm 2 (0 : unitInterval) :=
      unitInterval.symm_symm 0
    have hev : ∀ k : ℕ, unitInterval.symm^[2 * (k + 1)] (0 : unitInterval) = 0 :=
      fun k ↦ (hper.trans_dvd ⟨k + 1, rfl⟩).eq
    simp [T, hev]
  · simp [T]

/-- Negative `[Nontrivial]` sharpness witness for compactness: on $\mathbb{R}$, the commuting
continuous family $(x \mapsto x + 1, \mathrm{id})$ admits no multiply recurrent point. -/
theorem exists_nontrivial_not_isMultipleRecurrent_noncompact :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (T : Fin 2 → X → X),
      (∀ i, Continuous (T i)) ∧ (∀ i j, Function.Commute (T i) (T j)) ∧
      ∀ x : X, ¬ IsMultipleRecurrent T x := by
  let T : Fin 2 → ℝ → ℝ := ![fun x ↦ x + 1, id]
  refine ⟨ℝ, inferInstance, inferInstance, T,
    fun i ↦ by fin_cases i; exacts [continuous_id.add continuous_const, continuous_id],
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
  rcases isMultipleRecurrent_iff_forall_pos.mp hx 1 zero_lt_one with ⟨n, hn, hdist⟩
  have h0 := hdist 0
  have hiter : ∀ m : ℕ, (fun y : ℝ ↦ y + 1)^[m] x = x + (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  have hge : (1 : ℝ) ≤ dist ((T 0)^[n] x) x := by
    change (1 : ℝ) ≤ dist ((fun y : ℝ ↦ y + 1)^[n] x) x
    rw [hiter n, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast hn
  linarith

/-- Negative `[Nontrivial]` sharpness witness for commutativity: on the compact metric space
`unitInterval`, the non-commuting continuous constant maps $x \mapsto 0$ and $x \mapsto 1$ admit no
multiply recurrent point (and violate $\frac{1}{2}$-recurrence). -/
theorem exists_nontrivial_not_isMultipleRecurrent_noncommuting :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X)
      (T : Fin 2 → X → X),
      (∀ i, Continuous (T i)) ∧ ∀ x : X, ¬ IsMultipleRecurrent T x := by
  let T : Fin 2 → unitInterval → unitInterval := ![fun _ ↦ 0, fun _ ↦ 1]
  refine ⟨unitInterval, inferInstance, inferInstance, inferInstance, T,
    fun i ↦ by fin_cases i <;> exact continuous_const, fun x hx ↦ ?_⟩
  rcases isMultipleRecurrent_iff_forall_pos.mp hx (1 / 2) (by norm_num) with ⟨n, hn, hdist⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h0 : dist (0 : unitInterval) x < 1 / 2 := by
    simpa [T, Function.iterate_succ_apply'] using hdist 0
  have h1 : dist (1 : unitInterval) x < 1 / 2 := by
    simpa [T, Function.iterate_succ_apply'] using hdist 1
  have htri : dist (0 : unitInterval) 1 < 1 :=
    (dist_triangle (0 : unitInterval) x 1).trans_lt <| by
      rw [dist_comm x 1]; linarith
  have h01 : dist (0 : unitInterval) 1 = 1 := by simp [Subtype.dist_eq]
  linarith

end Witnesses

end Dynamics
