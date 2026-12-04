module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.Chain
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Lattice

/-!
# Kinneberg's Discrete Length–Volume Inequality

This module develops open-cover chains, combinatorial distance between subsets with respect to a
weighted open cover, and Kinneberg's discrete length–volume inequality on the unit hypercube
$[0, 1]^d$ (both in $\mathrm{Fin}(d) \to \mathbb{R}$ and in
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$). The proof proceeds by compactness
reduction to a finite subcover, capped prefix combinatorial distances, a continuous bump cover on
$[0, 1]^d$, the Poincaré–Miranda zero theorem (`exists_zero_poincare_miranda_unitCube`), and
product Lebesgue measure comparison.

## Main definitions

- `PaperLib.MeasureTheory.IsOpenCoverChain`: nonempty finite index lists whose consecutively
  indexed sets intersect.
- `PaperLib.MeasureTheory.ConnectsByChain`: open-cover chains whose endpoints meet two given
  subsets.
- `PaperLib.MeasureTheory.combDist`: infimal total weight of chains connecting two subsets.

## Main results

- `PaperLib.MeasureTheory.combDist_le_of_connectsByChain`,
  `PaperLib.MeasureTheory.combDist_mono_weight`, `PaperLib.MeasureTheory.combDist_anti_left`,
  `PaperLib.MeasureTheory.combDist_anti_right`,
  `PaperLib.MeasureTheory.combDist_le_combDist_subcover`,
  `PaperLib.MeasureTheory.exists_connectsByChain_of_isPreconnected`: core order, subcover
  comparison, and preconnectedness chain-existence API.
- `PaperLib.MeasureTheory.kinneberg_prod_combDist_le_pi`,
  `PaperLib.MeasureTheory.kinneberg_prod_combDist_le`: Kinneberg's discrete length–volume
  inequality on $\mathrm{Fin}(d) \to \mathbb{R}$ and on
  $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$.

## References

- K. Kinneberg, *Discrete length-volume inequalities and lower volume bounds in metric spaces*,
  *Math. Z.* 282 (2016), 747–768.
-/

public section

open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section OpenCoverChains

variable {X ι : Type*}

/-- A nonempty finite list of indices from a family `U : ι → Set X` is an open-cover chain if every
pair of consecutive indexed sets has nonempty intersection. -/
def IsOpenCoverChain (U : ι → Set X) (c : List ι) : Prop :=
  c ≠ [] ∧ c.IsChain (fun i j ↦ (U i ∩ U j).Nonempty)

/-- Unfolding equality for `PaperLib.MeasureTheory.IsOpenCoverChain`. -/
lemma isOpenCoverChain_def (U : ι → Set X) (c : List ι) :
    IsOpenCoverChain U c = (c ≠ [] ∧ c.IsChain (fun i j ↦ (U i ∩ U j).Nonempty)) := by
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsOpenCoverChain`. -/
@[grind =]
lemma isOpenCoverChain_iff {U : ι → Set X} {c : List ι} :
    IsOpenCoverChain U c ↔ c ≠ [] ∧ c.IsChain (fun i j ↦ (U i ∩ U j).Nonempty) := by
  rfl

/-- Every singleton index list forms an open-cover chain. -/
lemma isOpenCoverChain_singleton (U : ι → Set X) (i : ι) :
    IsOpenCoverChain U [i] :=
  ⟨List.cons_ne_nil i [], List.isChain_singleton i⟩

/-- A finite list of indices from `U : ι → Set X` connects subsets `E` and `F` by a chain if it is
nonempty, consecutive indexed sets intersect, `E` meets the first set, and `F` meets the last. -/
@[expose]
def ConnectsByChain (U : ι → Set X) (E F : Set X) (c : List ι) : Prop :=
  ∃ hne : c ≠ [],
    c.IsChain (fun i j ↦ (U i ∩ U j).Nonempty) ∧
      (E ∩ U (c.head hne)).Nonempty ∧ (F ∩ U (c.getLast hne)).Nonempty

/-- Unfolding equality for `PaperLib.MeasureTheory.ConnectsByChain`. -/
lemma connectsByChain_def (U : ι → Set X) (E F : Set X) (c : List ι) :
    ConnectsByChain U E F c =
      (∃ hne : c ≠ [],
        c.IsChain (fun i j ↦ (U i ∩ U j).Nonempty) ∧
          (E ∩ U (c.head hne)).Nonempty ∧ (F ∩ U (c.getLast hne)).Nonempty) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.ConnectsByChain`. -/
@[grind =]
lemma connectsByChain_iff {U : ι → Set X} {E F : Set X} {c : List ι} :
    ConnectsByChain U E F c ↔
      ∃ hne : c ≠ [],
        c.IsChain (fun i j ↦ (U i ∩ U j).Nonempty) ∧
          (E ∩ U (c.head hne)).Nonempty ∧ (F ∩ U (c.getLast hne)).Nonempty :=
  Iff.rfl

/-- Any chain connecting `E` and `F` is in particular an open-cover chain. -/
lemma ConnectsByChain.isOpenCoverChain {U : ι → Set X} {E F : Set X} {c : List ι}
    (hc : ConnectsByChain U E F c) : IsOpenCoverChain U c :=
  let ⟨hne, hchain, _, _⟩ := hc
  ⟨hne, hchain⟩

/-- Chain connectivity is monotone in both endpoint sets `E` and `F`. -/
lemma ConnectsByChain.mono {U : ι → Set X} {E E' F F' : Set X} {c : List ι}
    (hc : ConnectsByChain U E F c) (hE : E ⊆ E') (hF : F ⊆ F') :
    ConnectsByChain U E' F' c := by
  rcases hc with ⟨hne, hchain, ⟨x, hxE, hxU⟩, ⟨y, hyF, hyU⟩⟩
  exact ⟨hne, hchain, ⟨x, hE hxE, hxU⟩, ⟨y, hF hyF, hyU⟩⟩

/-- A singleton chain `[i]` connects `E` and `F` if and only if `U i` intersects both `E`
and `F`. -/
lemma connectsByChain_singleton_iff {U : ι → Set X} {E F : Set X} {i : ι} :
    ConnectsByChain U E F [i] ↔ (E ∩ U i).Nonempty ∧ (F ∩ U i).Nonempty := by
  constructor
  · rintro ⟨_, _, hE, hF⟩
    exact ⟨hE, hF⟩
  · rintro ⟨hE, hF⟩
    exact ⟨List.cons_ne_nil i [], List.isChain_singleton i, hE, hF⟩

/-- Combinatorial distance between subsets `E` and `F` with respect to an indexed family of sets
`U : ι → Set X` and weight function `w : ι → ℝ≥0∞`: the infimum of total chain weights over all
chains in `U` connecting `E` to `F`. -/
noncomputable def combDist (U : ι → Set X) (w : ι → ℝ≥0∞) (E F : Set X) : ℝ≥0∞ :=
  ⨅ (c : List ι) (_ : ConnectsByChain U E F c), (c.map w).sum

/-- Unfolding equality for `PaperLib.MeasureTheory.combDist`. -/
lemma combDist_def (U : ι → Set X) (w : ι → ℝ≥0∞) (E F : Set X) :
    combDist U w E F = ⨅ (c : List ι) (_ : ConnectsByChain U E F c), (c.map w).sum := by
  rfl

/-- Lower-bound characterization for `PaperLib.MeasureTheory.combDist`. -/
lemma le_combDist_iff {U : ι → Set X} {w : ι → ℝ≥0∞} {E F : Set X} {r : ℝ≥0∞} :
    r ≤ combDist U w E F ↔ ∀ c : List ι, ConnectsByChain U E F c → r ≤ (c.map w).sum := by
  simp only [combDist_def, le_iInf_iff]

/-- The combinatorial distance from the empty set is `⊤`. -/
@[simp]
lemma combDist_empty_left (U : ι → Set X) (w : ι → ℝ≥0∞) (F : Set X) :
    combDist U w ∅ F = ⊤ := by
  rw [eq_top_iff, le_combDist_iff]
  intro c ⟨_, _, hE, _⟩
  simp only [Set.empty_inter, Set.not_nonempty_empty] at hE

/-- The combinatorial distance to the empty set is `⊤`. -/
@[simp]
lemma combDist_empty_right (U : ι → Set X) (w : ι → ℝ≥0∞) (E : Set X) :
    combDist U w E ∅ = ⊤ := by
  rw [eq_top_iff, le_combDist_iff]
  intro c ⟨_, _, _, hF⟩
  simp only [Set.empty_inter, Set.not_nonempty_empty] at hF

/-- Any chain connecting `E` and `F` yields an upper bound on `PaperLib.MeasureTheory.combDist`. -/
lemma combDist_le_of_connectsByChain {U : ι → Set X} {w : ι → ℝ≥0∞} {E F : Set X} {c : List ι}
    (hc : ConnectsByChain U E F c) :
    combDist U w E F ≤ (c.map w).sum :=
  iInf₂_le c hc

/-- Combinatorial distance is monotone with respect to pointwise order on weights. -/
lemma combDist_mono_weight {U : ι → Set X} {w₁ w₂ : ι → ℝ≥0∞} {E F : Set X}
    (hw : ∀ i, w₁ i ≤ w₂ i) :
    combDist U w₁ E F ≤ combDist U w₂ E F := by
  refine le_combDist_iff.mpr fun c hc ↦ (combDist_le_of_connectsByChain hc).trans ?_
  have hsum : ∀ l : List ι, (l.map w₁).sum ≤ (l.map w₂).sum := fun l ↦ by
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, le_refl]
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hw a) ih
  exact hsum c

/-- Combinatorial distance is antitone in its left endpoint set. -/
lemma combDist_anti_left {U : ι → Set X} {w : ι → ℝ≥0∞} {E₁ E₂ F : Set X} (hE : E₁ ⊆ E₂) :
    combDist U w E₂ F ≤ combDist U w E₁ F :=
  le_combDist_iff.mpr fun _ hc ↦ combDist_le_of_connectsByChain (hc.mono hE Set.Subset.rfl)

/-- Combinatorial distance is antitone in its right endpoint set. -/
lemma combDist_anti_right {U : ι → Set X} {w : ι → ℝ≥0∞} {E F₁ F₂ : Set X} (hF : F₁ ⊆ F₂) :
    combDist U w E F₂ ≤ combDist U w E F₁ :=
  le_combDist_iff.mpr fun _ hc ↦ combDist_le_of_connectsByChain (hc.mono Set.Subset.rfl hF)

/-- Restricting an indexed family of sets to a finite subcollection `J : Finset ι` cannot decrease
combinatorial distance. -/
theorem combDist_le_combDist_subcover (U : ι → Set X) (w : ι → ℝ≥0∞)
    (E F : Set X) (J : Finset ι) :
    combDist U w E F ≤ combDist (fun j : J ↦ U j.1) (fun j : J ↦ w j.1) E F := by
  refine le_combDist_iff.mpr fun c hc ↦ ?_
  rcases hc with ⟨hne, hchain, hE, hF⟩
  have hne' : c.map Subtype.val ≠ [] := by
    cases c with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hchain' : (c.map Subtype.val).IsChain (fun i j ↦ (U i ∩ U j).Nonempty) :=
    (List.isChain_map Subtype.val).mpr hchain
  have hE' : (E ∩ U ((c.map Subtype.val).head hne')).Nonempty := by
    simpa only [List.head_map] using hE
  have hF' : (F ∩ U ((c.map Subtype.val).getLast hne')).Nonempty := by
    simpa only [List.getLast_map] using hF
  have hle := combDist_le_of_connectsByChain (w := w) ⟨hne', hchain', hE', hF'⟩
  simpa only [List.map_map, Function.comp_def] using hle

/-- In any topological space, if a preconnected set `S` is covered by open sets `U i`, then any two
nonempty subsets `E, F ⊆ S` are connected by an open-cover chain in `U`. -/
theorem exists_connectsByChain_of_isPreconnected [TopologicalSpace X]
    {S E F : Set X} {U : ι → Set X}
    (hS : IsPreconnected S) (hU_open : ∀ i, IsOpen (U i)) (hcover : S ⊆ ⋃ i, U i)
    (hES : E ⊆ S) (hFS : F ⊆ S) (hE : E.Nonempty) (hF : F.Nonempty) :
    ∃ c : List ι, ConnectsByChain U E F c := by
  let Reach : ι → Prop := fun i ↦
    ∃ c : List ι, ∃ hne : c ≠ [],
      c.IsChain (fun a b ↦ (U a ∩ U b).Nonempty) ∧
        (E ∩ U (c.head hne)).Nonempty ∧ c.getLast hne = i
  let A : Set X := ⋃ (i : ι) (_ : Reach i), U i
  let B : Set X := ⋃ (i : ι) (_ : ¬ Reach i), U i
  have hA_open : IsOpen A := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hU_open i
  have hB_open : IsOpen B := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hU_open i
  have hSAB : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    by_cases hR : Reach i
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, hR, hi⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hR, hi⟩)
  have hSA_ne : (S ∩ A).Nonempty := by
    obtain ⟨x, hxE⟩ := hE
    have hxS : x ∈ S := hES hxE
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxS)
    have hRi : Reach i :=
      ⟨[i], List.cons_ne_nil i [], List.isChain_singleton i, ⟨x, hxE, hi⟩, rfl⟩
    exact ⟨x, hxS, Set.mem_iUnion₂.mpr ⟨i, hRi, hi⟩⟩
  have hAB_empty : A ∩ B = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxA hxB
    obtain ⟨i, hRi, hxi⟩ := Set.mem_iUnion₂.mp hxA
    obtain ⟨j, hRj, hxj⟩ := Set.mem_iUnion₂.mp hxB
    rcases hRi with ⟨c, hne, hchain, hhead, hlast⟩
    apply hRj
    refine ⟨c ++ [j], List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil j []), ?_, ?_, ?_⟩
    · refine List.isChain_append.mpr ⟨hchain, List.isChain_singleton j, ?_⟩
      intro a ha b hb
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      subst ha; subst hb
      rw [hlast]
      exact ⟨x, hxi, hxj⟩
    · simpa only [List.head_append_of_ne_nil hne] using hhead
    · exact List.getLast_concat
  have hSB_empty : ¬ (S ∩ B).Nonempty := by
    intro hSB_ne
    obtain ⟨x, _, hxAB⟩ := hS A B hA_open hB_open hSAB hSA_ne hSB_ne
    rw [hAB_empty] at hxAB
    exact hxAB
  obtain ⟨y, hyF⟩ := hF
  have hyS : y ∈ S := hFS hyF
  have hyA : y ∈ A := by
    rcases hSAB hyS with hyA | hyB
    · exact hyA
    · exact False.elim (hSB_empty ⟨y, hyS, hyB⟩)
  obtain ⟨i, ⟨c, hne, hchain, hhead, hlast⟩, hyi⟩ := Set.mem_iUnion₂.mp hyA
  refine ⟨c, hne, hchain, hhead, ?_⟩
  rw [hlast]
  exact ⟨y, hyF, hyi⟩

end OpenCoverChains

section KinnebergHelpers

/-- The unit hypercube $[0, 1]^d$ in $\mathrm{Fin}(d) \to \mathbb{R}$. -/
private def unitCubePi (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1

/-- The $k$-th lower face $\{x \in [0, 1]^d : x_k = 0\}$. -/
private def cubeFaceZero (d : ℕ) (k : Fin d) : Set (Fin d → ℝ) :=
  {x ∈ unitCubePi d | x k = 0}

/-- The $k$-th upper face $\{x \in [0, 1]^d : x_k = 1\}$. -/
private def cubeFaceOne (d : ℕ) (k : Fin d) : Set (Fin d → ℝ) :=
  {x ∈ unitCubePi d | x k = 1}

private lemma zero_mem_unitCubePi (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCubePi d :=
  fun _ _ ↦ ⟨le_refl 0, zero_le_one⟩

private lemma one_mem_unitCubePi (d : ℕ) : (fun _ : Fin d ↦ (1 : ℝ)) ∈ unitCubePi d :=
  fun _ _ ↦ ⟨zero_le_one, le_refl 1⟩

private lemma list_map_coe_sum_ne_top {ι : Type*} (w : ι → ℝ≥0) (c : List ι) :
    (c.map (fun i ↦ (w i : ℝ≥0∞))).sum ≠ ⊤ := by
  induction c with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ih⟩

private lemma combDist_ne_top_of_continuousOn_unitCube {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    {g : (Fin d → ℝ) → X} (hg : ContinuousOn g (unitCubePi d))
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cover : g '' unitCubePi d ⊆ ⋃ i, U i)
    (w : Fin d → ι → ℝ≥0) (k : Fin d) :
    combDist U (fun i ↦ (w k i : ℝ≥0∞)) (g '' cubeFaceZero d k) (g '' cubeFaceOne d k) ≠ ⊤ := by
  have hQ_pre : IsPreconnected (unitCubePi d) :=
    isPreconnected_univ_pi fun _ ↦ isPreconnected_Icc
  have hgQ_pre : IsPreconnected (g '' unitCubePi d) := hQ_pre.image g hg
  have hF0_ne : (g '' cubeFaceZero d k).Nonempty :=
    ⟨g 0, 0, ⟨zero_mem_unitCubePi d, rfl⟩, rfl⟩
  have hF1_ne : (g '' cubeFaceOne d k).Nonempty :=
    ⟨g (fun _ ↦ 1), fun _ ↦ 1, ⟨one_mem_unitCubePi d, rfl⟩, rfl⟩
  have hF0_sub : g '' cubeFaceZero d k ⊆ g '' unitCubePi d :=
    Set.image_mono fun _ hx ↦ hx.1
  have hF1_sub : g '' cubeFaceOne d k ⊆ g '' unitCubePi d :=
    Set.image_mono fun _ hx ↦ hx.1
  obtain ⟨c, hc⟩ := exists_connectsByChain_of_isPreconnected hgQ_pre hU_open hU_cover
    hF0_sub hF1_sub hF0_ne hF1_ne
  exact ne_top_of_le_ne_top (list_map_coe_sum_ne_top (w k) c) (combDist_le_of_connectsByChain hc)

/-- Predicate asserting that `c` is a chain starting at a set meeting `E` and ending at index `i`.
-/
private def ChainFromTo {X ι : Type*} (U : ι → Set X) (E : Set X) (i : ι) (c : List ι) : Prop :=
  ∃ hne : c ≠ [],
    c.IsChain (fun a b ↦ (U a ∩ U b).Nonempty) ∧
      (E ∩ U (c.head hne)).Nonempty ∧ c.getLast hne = i

/-- Uncapped prefix combinatorial distance from `E` to index `i` (excluding the weight of `i`). -/
private noncomputable def rawPrefixDist {X ι : Type*} (U : ι → Set X) (w : ι → ℝ≥0)
    (E : Set X) (i : ι) : ℝ≥0∞ :=
  ⨅ (c : List ι) (_ : ChainFromTo U E i c), ((c.dropLast).map (fun j ↦ (w j : ℝ≥0∞))).sum

private lemma rawPrefixDist_eq_zero_of_inter {X ι : Type*} {U : ι → Set X} {w : ι → ℝ≥0}
    {E : Set X} {i : ι} (hinter : (E ∩ U i).Nonempty) :
    rawPrefixDist U w E i = 0 := by
  refine le_antisymm ?_ bot_le
  have hc : ChainFromTo U E i [i] :=
    ⟨List.cons_ne_nil i [], List.isChain_singleton i, hinter, rfl⟩
  calc
    rawPrefixDist U w E i ≤ (([i].dropLast).map (fun j ↦ (w j : ℝ≥0∞))).sum := iInf₂_le [i] hc
    _ = 0 := by simp only [List.dropLast_singleton, List.map_nil, List.sum_nil]

private lemma list_sum_map_eq_dropLast_add_getLast {ι : Type*} (f : ι → ℝ≥0∞) {c : List ι}
    (hne : c ≠ []) :
    (c.map f).sum = ((c.dropLast).map f).sum + f (c.getLast hne) := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]

private lemma combDist_le_rawPrefixDist_add {X ι : Type*} {U : ι → Set X} {w : ι → ℝ≥0}
    {E F : Set X} {i : ι} (hinter : (F ∩ U i).Nonempty) :
    combDist U (fun j ↦ (w j : ℝ≥0∞)) E F ≤ rawPrefixDist U w E i + (w i : ℝ≥0∞) := by
  rw [← tsub_le_iff_right]
  refine le_iInf₂ fun c hc ↦ ?_
  rw [tsub_le_iff_right]
  rcases hc with ⟨hne, hchain, hhead, hlast⟩
  have hconn : ConnectsByChain U E F c := by
    refine ⟨hne, hchain, hhead, ?_⟩
    rw [hlast]
    exact hinter
  calc
    combDist U (fun j ↦ (w j : ℝ≥0∞)) E F
        ≤ (c.map (fun j ↦ (w j : ℝ≥0∞))).sum := combDist_le_of_connectsByChain hconn
    _ = ((c.dropLast).map (fun j ↦ (w j : ℝ≥0∞))).sum + (w i : ℝ≥0∞) := by
          rw [list_sum_map_eq_dropLast_add_getLast _ hne, hlast]

private lemma rawPrefixDist_le_add_of_inter {X ι : Type*} {U : ι → Set X} {w : ι → ℝ≥0}
    {E : Set X} {i j : ι} (hij : (U i ∩ U j).Nonempty) :
    rawPrefixDist U w E i ≤ rawPrefixDist U w E j + (w j : ℝ≥0∞) := by
  rw [← tsub_le_iff_right]
  refine le_iInf₂ fun c hc ↦ ?_
  rw [tsub_le_iff_right]
  rcases hc with ⟨hne, hchain, hhead, hlast⟩
  have hne' : c ++ [i] ≠ [] := List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil i [])
  have hc' : ChainFromTo U E i (c ++ [i]) := by
    refine ⟨hne', ?_, ?_, List.getLast_concat⟩
    · refine List.isChain_append.mpr ⟨hchain, List.isChain_singleton i, ?_⟩
      intro a ha b hb
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      subst ha; subst hb
      rw [hlast]
      exact Set.inter_comm (U i) (U j) ▸ hij
    · simpa only [List.head_append_of_ne_nil hne] using hhead
  calc
    rawPrefixDist U w E i
        ≤ (((c ++ [i]).dropLast).map (fun m ↦ (w m : ℝ≥0∞))).sum := iInf₂_le (c ++ [i]) hc'
    _ = (c.map (fun m ↦ (w m : ℝ≥0∞))).sum := by rw [List.dropLast_concat]
    _ = ((c.dropLast).map (fun m ↦ (w m : ℝ≥0∞))).sum + (w j : ℝ≥0∞) := by
          rw [list_sum_map_eq_dropLast_add_getLast _ hne, hlast]

/-- Continuous normalized bump cover `φ : ι → ↥(unitCubePi d) → ℝ` subordinate to an open cover
of `g '' unitCubePi d` indexed by a finite nonempty type `ι`. -/
private lemma exists_continuous_bump_cover {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    [Finite ι] [Nonempty ι] {g : (Fin d → ℝ) → X} (hg : ContinuousOn g (unitCubePi d))
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cover : g '' unitCubePi d ⊆ ⋃ i, U i) :
    ∃ φ : ι → ↥(unitCubePi d) → ℝ,
      (∀ i, Continuous (φ i)) ∧
      (∀ i y, 0 ≤ φ i y ∧ φ i y ≤ 1) ∧
      (∀ i y, g y.1 ∉ U i → φ i y = 0) ∧
      (∀ y, ∃ i₀, φ i₀ y = 1) := by
  classical
  let _ := Fintype.ofFinite ι
  let V : ι → Set ↥(unitCubePi d) := fun i ↦ {y : ↥(unitCubePi d) | g y.1 ∈ U i}
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ (hU_open i).preimage hg.domRestrict
  have hV_cover : ∀ y : ↥(unitCubePi d), ∃ i, y ∈ V i := fun y ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU_cover ⟨y.1, y.2, rfl⟩)
    exact ⟨i, hi⟩
  let ψ : ι → ↥(unitCubePi d) → ℝ := fun i y ↦
    if V i = Set.univ then 1 else Metric.infDist y (V i)ᶜ
  have hψ_cont : ∀ i, Continuous (ψ i) := by
    intro i
    by_cases hVi : V i = Set.univ
    · simpa only [ψ, hVi, ↓reduceIte] using continuous_const
    · simpa only [ψ, hVi, ↓reduceIte] using Metric.continuous_infDist_pt (V i)ᶜ
  have hψ_nonneg : ∀ i y, 0 ≤ ψ i y := by
    intro i y
    by_cases hVi : V i = Set.univ
    · simp only [ψ, hVi, ↓reduceIte, zero_le_one]
    · simp only [ψ, hVi, ↓reduceIte, Metric.infDist_nonneg]
  have hψ_zero : ∀ i y, y ∉ V i → ψ i y = 0 := by
    intro i y hy
    by_cases hVi : V i = Set.univ
    · exact False.elim (hy (hVi.symm ▸ Set.mem_univ y))
    · simp only [ψ, hVi, ↓reduceIte]
      exact Metric.infDist_zero_of_mem hy
  have hψ_pos : ∀ i y, y ∈ V i → 0 < ψ i y := by
    intro i y hy
    by_cases hVi : V i = Set.univ
    · simp only [ψ, hVi, ↓reduceIte, zero_lt_one]
    · simp only [ψ, hVi, ↓reduceIte]
      have hcompl_ne : (V i)ᶜ.Nonempty := Set.nonempty_compl.mpr hVi
      exact ((hV_open i).isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hy)
  let S : ↥(unitCubePi d) → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ψ j y)
  have hS_cont : Continuous S :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ hψ_cont j
  have hS_pos : ∀ y, 0 < S y := by
    intro y
    obtain ⟨i, hi⟩ := hV_cover y
    exact lt_of_lt_of_le (hψ_pos i y hi) (Finset.le_sup' (f := fun j ↦ ψ j y) (Finset.mem_univ i))
  refine ⟨fun i y ↦ ψ i y / S y, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ (hψ_cont i).div hS_cont fun y ↦ (hS_pos y).ne'
  · intro i y
    refine ⟨div_nonneg (hψ_nonneg i y) (hS_pos y).le, (div_le_one (hS_pos y)).mpr ?_⟩
    exact Finset.le_sup' (f := fun j ↦ ψ j y) (Finset.mem_univ i)
  · intro i y hy
    dsimp only
    rw [hψ_zero i y hy, zero_div]
  · intro y
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ψ j y)
    refine ⟨i₀, ?_⟩
    dsimp only
    rw [← hi₀, div_self (hS_pos y).ne']

/-- Core Poincaré–Miranda covering lemma: under positive finite combinatorial distances `D k`, the
open box `∏ k, (0, (D k).toReal)` is covered by the closed boxes `∏ k, [a k i, b k i]`. -/
private lemma openBox_subset_iUnion_closedBox {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    [Finite ι] [Nonempty ι] {g : (Fin d → ℝ) → X} (hg : ContinuousOn g (unitCubePi d))
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cover : g '' unitCubePi d ⊆ ⋃ i, U i)
    (w : Fin d → ι → ℝ≥0)
    (hD_ne_top : ∀ k : Fin d,
      combDist U (fun i ↦ (w k i : ℝ≥0∞)) (g '' cubeFaceZero d k) (g '' cubeFaceOne d k) ≠ ⊤)
    (hD_ne_zero : ∀ k : Fin d,
      combDist U (fun i ↦ (w k i : ℝ≥0∞)) (g '' cubeFaceZero d k) (g '' cubeFaceOne d k) ≠ 0) :
    let D : Fin d → ℝ≥0∞ := fun k ↦
      combDist U (fun i ↦ (w k i : ℝ≥0∞)) (g '' cubeFaceZero d k) (g '' cubeFaceOne d k)
    let a : Fin d → ι → ℝ := fun k i ↦
      (min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i)).toReal
    let b : Fin d → ι → ℝ := fun k i ↦ a k i + (w k i : ℝ)
    Set.univ.pi (fun k : Fin d ↦ Set.Ioo (0 : ℝ) (D k).toReal) ⊆
      ⋃ i : ι, Set.univ.pi (fun k : Fin d ↦ Set.Icc (a k i) (b k i)) := by
  let _ := Fintype.ofFinite ι
  intro D a b
  let dk : Fin d → ℝ := fun k ↦ (D k).toReal
  have hdk_pos : ∀ k, 0 < dk k := fun k ↦ ENNReal.toReal_pos (hD_ne_zero k) (hD_ne_top k)
  have hmin_ne_top : ∀ k i, min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i) ≠ ⊤ :=
    fun k i ↦ ne_top_of_le_ne_top (hD_ne_top k) (min_le_left _ _)
  have ha_nonneg : ∀ k i, 0 ≤ a k i := fun _ _ ↦ ENNReal.toReal_nonneg
  have ha_le_dk : ∀ k i, a k i ≤ dk k :=
    fun k i ↦ ENNReal.toReal_mono (hD_ne_top k) (min_le_left _ _)
  have ha_zero : ∀ k i, (g '' cubeFaceZero d k ∩ U i).Nonempty → a k i = 0 := by
    intro k i hi
    dsimp only [a]
    rw [rawPrefixDist_eq_zero_of_inter hi]
    simp
  have hdk_le_b : ∀ k i, (g '' cubeFaceOne d k ∩ U i).Nonempty → dk k ≤ b k i := by
    intro k i hi
    have hle :
        D k ≤ min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i) + (w k i : ℝ≥0∞) := by
      rcases le_total (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i) with h | h
      · rw [min_eq_left h]
        exact le_self_add
      · rw [min_eq_right h]
        exact combDist_le_rawPrefixDist_add hi
    have hne : min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i) + (w k i : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hmin_ne_top k i, ENNReal.coe_ne_top⟩
    have htr := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_add (hmin_ne_top k i) ENNReal.coe_ne_top, ENNReal.coe_toReal] at htr
    exact htr
  have ha_le_b_inter : ∀ k i j, (U i ∩ U j).Nonempty → a k i ≤ b k j := by
    intro k i j hij
    have hle : min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i) ≤
        min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) j) + (w k j : ℝ≥0∞) := by
      rcases le_total (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) j) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans le_self_add
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (rawPrefixDist_le_add_of_inter hij)
    have hne : min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) j) + (w k j : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hmin_ne_top k j, ENNReal.coe_ne_top⟩
    have htr := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_add (hmin_ne_top k j) ENNReal.coe_ne_top, ENNReal.coe_toReal] at htr
    exact htr
  obtain ⟨φ, hφ_cont, hφ_bounds, hφ_zero, hφ_one⟩ :=
    exists_continuous_bump_cover hg hU_open hU_cover
  let M : ℝ := (∑ i : ι, ∑ k : Fin d, (w k i : ℝ)) + (∑ k : Fin d, dk k) + 1
  have hM_nonneg : 0 ≤ M := by
    have h1 : 0 ≤ ∑ i : ι, ∑ k : Fin d, (w k i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ NNReal.coe_nonneg _
    have h2 : 0 ≤ ∑ k : Fin d, dk k := Finset.sum_nonneg fun k _ ↦ (hdk_pos k).le
    linarith
  have ha_le_M : ∀ k i, a k i ≤ M := by
    intro k i
    have h1 : 0 ≤ ∑ i' : ι, ∑ k' : Fin d, (w k' i' : ℝ) :=
      Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ NNReal.coe_nonneg _
    have h2 : dk k ≤ ∑ k' : Fin d, dk k' :=
      Finset.single_le_sum (fun k' _ ↦ (hdk_pos k').le) (Finset.mem_univ k)
    linarith [ha_le_dk k i]
  let h : Fin d → ↥(unitCubePi d) → ℝ := fun k y ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ b k j + M * (1 - φ j y))
  have hh_cont : ∀ k, Continuous (h k) := fun k ↦
    Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
      continuous_const.add (continuous_const.mul (continuous_const.sub (hφ_cont j)))
  have hh_sand : ∀ y i₀, φ i₀ y = 1 → ∀ k, a k i₀ ≤ h k y ∧ h k y ≤ b k i₀ := by
    intro y i₀ hi₀ k
    have hy_in : g y.1 ∈ U i₀ := by
      by_contra hnot
      have h0 := hφ_zero i₀ y hnot
      linarith
    refine ⟨Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_, ?_⟩
    · by_cases hyj : g y.1 ∈ U j
      · have hle := ha_le_b_inter k i₀ j ⟨g y.1, hy_in, hyj⟩
        have hmul : 0 ≤ M * (1 - φ j y) := mul_nonneg hM_nonneg (sub_nonneg.mpr (hφ_bounds j y).2)
        linarith
      · have h0 := hφ_zero j y hyj
        have hb_nonneg : 0 ≤ b k j := add_nonneg (ha_nonneg k j) (NNReal.coe_nonneg _)
        rw [h0, sub_zero, mul_one]
        linarith [ha_le_M k i₀]
    · calc
        h k y ≤ b k i₀ + M * (1 - φ i₀ y) :=
          Finset.inf'_le (fun j ↦ b k j + M * (1 - φ j y)) (Finset.mem_univ i₀)
        _ = b k i₀ := by rw [hi₀, sub_self, mul_zero, add_zero]
  let π : (Fin d → ℝ) → ↥(unitCubePi d) := fun x ↦
    ⟨fun k ↦ max 0 (min 1 (x k)), fun k _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hπ_cont : Continuous π :=
    Continuous.subtype_mk
      (continuous_pi fun k ↦ continuous_const.max (continuous_const.min (continuous_apply k))) _
  let G : (Fin d → ℝ) → (Fin d → ℝ) := fun x k ↦
    min 1 (x k + 1) * h k (π x) + max 0 (x k - 1) * max 0 (dk k - h k (π x))
  have hG_cont : Continuous G := by
    refine continuous_pi fun k ↦ Continuous.add ?_ ?_
    · exact (continuous_const.min ((continuous_apply k).add continuous_const)).mul
        ((hh_cont k).comp hπ_cont)
    · exact (continuous_const.max ((continuous_apply k).sub continuous_const)).mul
        (continuous_const.max (continuous_const.sub ((hh_cont k).comp hπ_cont)))
  let s : (Fin d → ℝ) → (Fin d → ℝ) := fun u k ↦ (3 / 2 : ℝ) * u k + 1 / 2
  have hs_cont : Continuous s :=
    continuous_pi fun k ↦ (continuous_const.mul (continuous_apply k)).add continuous_const
  intro p hp
  have hp_bounds : ∀ k, 0 < p k ∧ p k < dk k := fun k ↦ hp k trivial
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun u k ↦ G (s u) k - p k
  have hF_cont : ContinuousOn F (unitCube d) :=
    (continuous_pi fun k ↦ ((continuous_apply k).comp (hG_cont.comp hs_cont)).sub
      continuous_const).continuousOn
  have hlo : ∀ u ∈ unitCube d, ∀ k : Fin d, u k = -1 → F u k ≤ 0 := by
    intro u _ k huk
    have hsk : s u k = -1 := by simp only [s, huk]; norm_num
    have hG0 : G (s u) k = 0 := by
      simp only [G, hsk]
      norm_num
    simp only [F, hG0, zero_sub]
    linarith [(hp_bounds k).1]
  have hhi : ∀ u ∈ unitCube d, ∀ k : Fin d, u k = 1 → 0 ≤ F u k := by
    intro u _ k huk
    have hsk : s u k = 2 := by simp only [s, huk]; norm_num
    have hG2 : dk k ≤ G (s u) k := by
      simp only [G, hsk]
      have hm1 : min (1 : ℝ) (2 + 1) = 1 := by norm_num
      have hm2 : max (0 : ℝ) (2 - 1) = 1 := by norm_num
      rw [hm1, hm2, one_mul, one_mul]
      linarith [le_max_right (0 : ℝ) (dk k - h k (π (s u)))]
    simp only [F]
    linarith [(hp_bounds k).2]
  obtain ⟨uStar, _, hFuStar⟩ := exists_zero_poincare_miranda_unitCube hF_cont hlo hhi
  let xStar : Fin d → ℝ := s uStar
  let yStar : ↥(unitCubePi d) := π xStar
  obtain ⟨i₀, hi₀⟩ := hφ_one yStar
  have hyStar_in : g yStar.1 ∈ U i₀ := by
    by_contra hnot
    have h0 := hφ_zero i₀ yStar hnot
    linarith
  refine Set.mem_iUnion.mpr ⟨i₀, fun k _ ↦ ?_⟩
  have hGp : G xStar k = p k := by
    have h0 : F uStar k = 0 := congrFun hFuStar k
    simp only [F, sub_eq_zero] at h0
    exact h0
  obtain ⟨ha_le_h, hh_le_b⟩ := hh_sand yStar i₀ hi₀ k
  have hh_nonneg : 0 ≤ h k yStar := (ha_nonneg k i₀).trans ha_le_h
  by_cases hx0 : xStar k ≤ 0
  · have hy0 : yStar.1 k = 0 := by
      simp only [yStar, π]
      rw [min_eq_right (by linarith), max_eq_left hx0]
    have ha0 : a k i₀ = 0 := ha_zero k i₀ ⟨g yStar.1, ⟨yStar.1, ⟨yStar.2, hy0⟩, rfl⟩, hyStar_in⟩
    have hm1 : min 1 (xStar k + 1) = xStar k + 1 := min_eq_right (by linarith)
    have hm2 : max 0 (xStar k - 1) = 0 := max_eq_left (by linarith)
    have hp_eq : p k = (xStar k + 1) * h k yStar := by
      rw [← hGp]
      simp only [G, yStar, hm1, hm2, zero_mul, add_zero]
    have hp_le_h : p k ≤ h k yStar := by
      rw [hp_eq]
      calc
        (xStar k + 1) * h k yStar ≤ 1 * h k yStar :=
          mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
        _ = h k yStar := one_mul _
    exact ⟨by linarith [(hp_bounds k).1], hp_le_h.trans hh_le_b⟩
  · push Not at hx0
    by_cases hx1 : xStar k ≤ 1
    · have hm1 : min 1 (xStar k + 1) = 1 := min_eq_left (by linarith)
      have hm2 : max 0 (xStar k - 1) = 0 := max_eq_left (by linarith)
      have hp_eq : p k = h k yStar := by
        rw [← hGp]
        simp only [G, yStar, hm1, hm2, one_mul, zero_mul, add_zero]
      exact ⟨hp_eq.symm ▸ ha_le_h, hp_eq.symm ▸ hh_le_b⟩
    · push Not at hx1
      have hy1 : yStar.1 k = 1 := by
        simp only [yStar, π]
        rw [min_eq_left hx1.le, max_eq_right zero_le_one]
      have hdk_le : dk k ≤ b k i₀ :=
        hdk_le_b k i₀ ⟨g yStar.1, ⟨yStar.1, ⟨yStar.2, hy1⟩, rfl⟩, hyStar_in⟩
      have hm1 : min 1 (xStar k + 1) = 1 := min_eq_left (by linarith)
      have hm2 : max 0 (xStar k - 1) = xStar k - 1 := max_eq_right (by linarith)
      have hp_eq : p k = h k yStar + (xStar k - 1) * max 0 (dk k - h k yStar) := by
        rw [← hGp]
        simp only [G, yStar, hm1, hm2, one_mul]
      have hnonneg : 0 ≤ (xStar k - 1) * max 0 (dk k - h k yStar) :=
        mul_nonneg (by linarith) (le_max_left _ _)
      exact ⟨by linarith, (hp_bounds k).2.le.trans hdk_le⟩

/-- Finite-index case of Kinneberg's discrete length–volume inequality on $\mathrm{Fin}(d) \to
\mathbb{R}$. -/
private lemma kinneberg_prod_combDist_le_pi_fintype {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] {g : (Fin d → ℝ) → X} (hg : ContinuousOn g (unitCubePi d))
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cover : g '' unitCubePi d ⊆ ⋃ i, U i)
    (w : Fin d → ι → ℝ≥0) :
    ∏ k : Fin d, combDist U (fun i ↦ (w k i : ℝ≥0∞))
        (g '' cubeFaceZero d k) (g '' cubeFaceOne d k) ≤
      ∑ i : ι, ∏ k : Fin d, (w k i : ℝ≥0∞) := by
  let D : Fin d → ℝ≥0∞ := fun k ↦
    combDist U (fun i ↦ (w k i : ℝ≥0∞)) (g '' cubeFaceZero d k) (g '' cubeFaceOne d k)
  by_cases hzero : ∃ k : Fin d, D k = 0
  · obtain ⟨k, hk⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hk]
    exact bot_le
  · push Not at hzero
    have hD_ne_top : ∀ k : Fin d, D k ≠ ⊤ :=
      fun k ↦ combDist_ne_top_of_continuousOn_unitCube hg hU_open hU_cover w k
    have hι_ne : Nonempty ι := by
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hU_cover ⟨0, zero_mem_unitCubePi d, rfl⟩)
      exact ⟨i⟩
    let a : Fin d → ι → ℝ := fun k i ↦
      (min (D k) (rawPrefixDist U (w k) (g '' cubeFaceZero d k) i)).toReal
    let b : Fin d → ι → ℝ := fun k i ↦ a k i + (w k i : ℝ)
    have hsub := openBox_subset_iUnion_closedBox hg hU_open hU_cover w hD_ne_top hzero
    have hvol_le :
        volume (Set.univ.pi fun k : Fin d ↦ Set.Ioo (0 : ℝ) (D k).toReal) ≤
          volume (⋃ i : ι, Set.univ.pi fun k : Fin d ↦ Set.Icc (a k i) (b k i)) :=
      measure_mono hsub
    have hvol_lhs :
        volume (Set.univ.pi fun k : Fin d ↦ Set.Ioo (0 : ℝ) (D k).toReal) =
          ∏ k : Fin d, D k := by
      rw [volume_pi_pi]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal (hD_ne_top k)]
    have hvol_rhs :
        volume (⋃ i : ι, Set.univ.pi fun k : Fin d ↦ Set.Icc (a k i) (b k i)) ≤
          ∑ i : ι, ∏ k : Fin d, (w k i : ℝ≥0∞) := by
      refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [volume_pi_pi]
      refine le_of_eq (Finset.prod_congr rfl fun k _ ↦ ?_)
      rw [Real.volume_Icc]
      simp only [b, add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]
    exact hvol_lhs ▸ hvol_le.trans hvol_rhs

end KinnebergHelpers

section KinnebergInequality

/-- **Kinneberg's Discrete Length–Volume Inequality** on $\mathrm{Fin}(d) \to \mathbb{R}$: for any
continuous map $g : [0, 1]^d \to X$, any open cover $\{U_i\}_{i \in \iota}$ of $g([0, 1]^d)$, and
any family of nonnegative weights $w_k : \iota \to \mathbb{R}_{\ge 0}$, the product over the $d$
coordinate directions of the combinatorial distances between the images of opposite faces of
$[0, 1]^d$ is bounded above by $\sum_{i \in \iota} \prod_{k=1}^d w_k(i)$. -/
theorem kinneberg_prod_combDist_le_pi {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    {g : (Fin d → ℝ) → X}
    (hg : ContinuousOn g (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1))
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_cover : g '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ⊆ ⋃ i, U i)
    (w : Fin d → ι → ℝ≥0) :
    ∏ k : Fin d, combDist U (fun i ↦ (w k i : ℝ≥0∞))
        (g '' {x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) | x k = 0})
        (g '' {x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) | x k = 1}) ≤
      ∑' i : ι, ∏ k : Fin d, (w k i : ℝ≥0∞) := by
  rcases d with _ | d
  · simp only [Finset.univ_eq_empty, Finset.prod_empty]
    obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hU_cover ⟨0, zero_mem_unitCubePi 0, rfl⟩)
    exact le_tsum (fun _ : ι ↦ (1 : ℝ≥0∞)) i₀
  · have hQ_compact : IsCompact (unitCubePi (d + 1)) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hgQ_compact : IsCompact (g '' unitCubePi (d + 1)) := hQ_compact.image_of_continuousOn hg
    obtain ⟨J, hJ⟩ := hgQ_compact.elim_finite_subcover U hU_open hU_cover
    have hJ_cover : g '' unitCubePi (d + 1) ⊆ ⋃ j : J, U j.1 := by
      intro x hx
      obtain ⟨i, hiJ, hxi⟩ := Set.mem_iUnion₂.mp (hJ hx)
      exact Set.mem_iUnion.mpr ⟨⟨i, hiJ⟩, hxi⟩
    have hstep1 :
        ∏ k : Fin (d + 1), combDist U (fun i ↦ (w k i : ℝ≥0∞))
            (g '' cubeFaceZero (d + 1) k) (g '' cubeFaceOne (d + 1) k) ≤
          ∏ k : Fin (d + 1), combDist (fun j : J ↦ U j.1) (fun j : J ↦ (w k j.1 : ℝ≥0∞))
            (g '' cubeFaceZero (d + 1) k) (g '' cubeFaceOne (d + 1) k) := by
      gcongr with k
      exact combDist_le_combDist_subcover U _ _ _ J
    have hstep2 :
        ∏ k : Fin (d + 1), combDist (fun j : J ↦ U j.1) (fun j : J ↦ (w k j.1 : ℝ≥0∞))
            (g '' cubeFaceZero (d + 1) k) (g '' cubeFaceOne (d + 1) k) ≤
          ∑ j : J, ∏ k : Fin (d + 1), (w k j.1 : ℝ≥0∞) :=
      kinneberg_prod_combDist_le_pi_fintype (ι := J) hg (fun j ↦ hU_open j.1) hJ_cover
        (fun k j ↦ w k j.1)
    have hstep3 :
        ∑ j : J, ∏ k : Fin (d + 1), (w k j.1 : ℝ≥0∞) ≤
          ∑' i : ι, ∏ k : Fin (d + 1), (w k i : ℝ≥0∞) := by
      rw [Finset.sum_coe_sort J (fun i ↦ ∏ k : Fin (d + 1), (w k i : ℝ≥0∞))]
      exact sum_le_tsum J
    exact hstep1.trans (hstep2.trans hstep3)

/-- **Kinneberg's Discrete Length–Volume Inequality** on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$: for any continuous map $g$ on the unit
cube $\{x \in \mathbb{R}^d : \forall k,\, x_k \in [0, 1]\}$, any open cover $\{U_i\}_{i \in \iota}$
of its image, and any nonnegative weights $w_k : \iota \to \mathbb{R}_{\ge 0}$, the product of the
combinatorial distances between the images of opposite faces is bounded above by
$\sum_{i \in \iota} \prod_{k=1}^d w_k(i)$. -/
theorem kinneberg_prod_combDist_le {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    {g : EuclideanSpace ℝ (Fin d) → X}
    (hg : ContinuousOn g {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1})
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_cover :
      g '' {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1} ⊆ ⋃ i, U i)
    (w : Fin d → ι → ℝ≥0) :
    ∏ k : Fin d, combDist U (fun i ↦ (w k i : ℝ≥0∞))
        (g '' {x : EuclideanSpace ℝ (Fin d) |
          (∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1) ∧ x k = 0})
        (g '' {x : EuclideanSpace ℝ (Fin d) |
          (∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1) ∧ x k = 1}) ≤
      ∑' i : ι, ∏ k : Fin d, (w k i : ℝ≥0∞) := by
  let e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm
  have he_apply : ∀ (x : Fin d → ℝ) (k : Fin d), e x k = x k := fun _ _ ↦ rfl
  have hg_comp : ContinuousOn (g ∘ e) (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    hg.comp e.continuous.continuousOn fun x hx k ↦ hx k trivial
  have himg_cube :
      (g ∘ e) '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
        g '' {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, fun k ↦ hx k trivial, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.symm x, fun k _ ↦ hx k, ?_⟩
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  have himg_face : ∀ (k : Fin d) (t : ℝ),
      (g ∘ e) '' {x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) | x k = t} =
        g '' {x : EuclideanSpace ℝ (Fin d) |
          (∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1) ∧ x k = t} := by
    intro k t
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
      exact ⟨e x, ⟨fun j ↦ hx j trivial, by rw [he_apply]; exact hxk⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
      refine ⟨e.symm x, ⟨fun j _ ↦ hx j, hxk⟩, ?_⟩
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  have hmain := kinneberg_prod_combDist_le_pi hg_comp hU_open (himg_cube.symm ▸ hU_cover) w
  simpa only [himg_face] using hmain

/-- Concrete sharp two-dimensional witness for
`PaperLib.MeasureTheory.kinneberg_prod_combDist_le_pi`: for the identity map on $[0, 1]^2$, the
single-set open cover $\{\mathbb{R}^2\}$ indexed by `Unit`, and constant unit weights, every
combinatorial distance between opposite faces equals $1$ and the length–volume inequality holds
sharply as $1 \le 1$. -/
private theorem kinneberg_prod_combDist_le_pi_witness_two :
    (∀ k : Fin 2,
      combDist (fun _ : Unit ↦ (Set.univ : Set (Fin 2 → ℝ))) (fun _ ↦ (1 : ℝ≥0∞))
        (id '' {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x k = 0})
        (id '' {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x k = 1}) = 1) ∧
    ∏ k : Fin 2,
      combDist (fun _ : Unit ↦ (Set.univ : Set (Fin 2 → ℝ))) (fun _ ↦ (1 : ℝ≥0∞))
        (id '' {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x k = 0})
        (id '' {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x k = 1}) ≤
      ∑' _ : Unit, ∏ _ : Fin 2, ((1 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · have hc : ConnectsByChain (fun _ : Unit ↦ (Set.univ : Set (Fin 2 → ℝ)))
          (id '' {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x k = 0})
          (id '' {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) | x k = 1}) [()] := by
        rw [connectsByChain_singleton_iff]
        exact ⟨⟨0, ⟨0, ⟨zero_mem_unitCubePi 2, rfl⟩, rfl⟩, trivial⟩,
          ⟨fun _ ↦ 1, ⟨fun _ ↦ 1, ⟨one_mem_unitCubePi 2, rfl⟩, rfl⟩, trivial⟩⟩
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
        combDist_le_of_connectsByChain (w := fun _ ↦ (1 : ℝ≥0∞)) hc
    · refine le_combDist_iff.mpr fun c hc ↦ ?_
      rcases hc with ⟨hne, _, _, _⟩
      cases c with
      | nil => exact False.elim (hne rfl)
      | cons _ t =>
        simp only [List.map_cons, List.sum_cons]
        exact le_self_add
  · exact kinneberg_prod_combDist_le_pi continuousOn_id (fun _ ↦ isOpen_univ)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨(), trivial⟩) (fun _ _ ↦ (1 : ℝ≥0))

end KinnebergInequality

end PaperLib.MeasureTheory
