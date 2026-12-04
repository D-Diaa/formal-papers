module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Data.Fintype.Perm
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.OddCycleLift
import PaperLib.Combinatorics.SimpleGraph.MinDegreeThreshold.OddCycleLower

/-!
# Polynomial Removal Threshold of Odd Cycles

This module establishes unconditionally under standard Lean axioms the upper bound and full
equality of the Gishboliner–Jin–Sudakov polynomial removal threshold theorem for every odd cycle
`C_{2k + 1}` (`k ≥ 1`):
$$\delta_{\mathrm{poly\text{-}rem}}(C_{2k + 1}) = \frac{1}{2k + 1}.$$

## Proof outline

Given minimum degree `δ(G) ≥ (1 / (2k + 1) + η) n` and `m ≥ ε n^2` pairwise edge-disjoint copies
of `C_{2k + 1}`:
1. **Degree-sum pigeonhole**: each copy has `≥ (η / 2) n` external vertices with at least two
   neighbors on it, cutting off an odd arc of length `2r + 1` (`0 ≤ r < k`). Pigeonhole over `r`
   and averaging over vertices yields `≥ ε' n` vertices `x`, each with `≥ ε' n^2` edge-disjoint
   `(2r + 1)`-paths between neighbors of `x` avoiding `x`.
2. **Symmetric endpoint peeling**: peeling `r` layers from both endpoints produces nested
   high-degree sets `A_0, ..., A_r` and `B_0, ..., B_r` together with `≥ (ε' / 2) n^2` distinct
   middle edges, which extend greedily to `≥ δ_0 n^{2r + 3}` labelled copies of `C_{2r + 3}`.
3. **Bipartite `K_{t + 1, t + 1}` supersaturation lift** (`OddCycleLift`): writing
   `(2k + 1) - (2r + 3) = 2t`, `labelledCopyCount_cycleGraph_lift` lifts dense `C_{2r + 3}` copies
   to polynomially many copies of `C_{2k + 1}`.

Combining with `PaperLib.SimpleGraph.le_polyRemovalThreshold_cycleGraph` from `OddCycleLower`
yields the exact threshold.

## Main declarations

* `PaperLib.SimpleGraph.isPolyRemovalAdmissible_cycleGraph_of_gt`:
  for `k ≥ 1` and `1 / (2k + 1) < γ`, `γ` is polynomial-removal admissible for `C_{2k + 1}`.
* `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_le`:
  for `k ≥ 1`, `(cycleGraph (2 * k + 1)).polyRemovalThreshold ≤ 1 / (2k + 1)`.
* `PaperLib.SimpleGraph.polyRemovalThreshold_cycleGraph_eq`:
  for `k ≥ 1`, `(cycleGraph (2 * k + 1)).polyRemovalThreshold = 1 / (2k + 1)`.

## References

* L. Gishboliner, Z. Jin, B. Sudakov, *The minimum degree removal lemma thresholds*,
  J. Combin. Theory Ser. B **166** (2024), 203–221, Theorem 1.2.
* J. Fox, Y. Wigderson, *Minimum degree and the graph removal lemma*,
  J. Graph Theory **102** (2023), no. 4, 648–665.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section UpperBound

/-! ### 0. Labelled-to-Unlabelled Copy Bound and Cycle Adjacency Helper -/

private lemma cycleGraph_adj_iff_consec {s : ℕ} (hs : 3 ≤ s) {a b : Fin s} :
    (cycleGraph s).Adj a b ↔
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨
        (a.1 = 0 ∧ b.1 = s - 1) ∨ (b.1 = 0 ∧ a.1 = s - 1) := by
  have : NeZero s := ⟨by omega⟩
  rw [cycleGraph_adj']
  have hsub : ∀ u v : Fin s, (u - v).1 = 1 ↔ u.1 = v.1 + 1 ∨ (v.1 = s - 1 ∧ u.1 = 0) := by
    intro u v
    by_cases hle : v ≤ u
    · rw [Fin.sub_val_of_le hle]
      have hv_le : v.1 ≤ u.1 := hle
      constructor <;> intro h <;> omega
    · have hlt : u < v := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]
      have hu_lt : u.1 < v.1 := hlt
      constructor <;> intro h <;> omega
  rw [hsub a b, hsub b a]
  tauto

private lemma labelledCopyCount_le_factorial_mul_copyCount {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H ≤ (Fintype.card W).factorial * G.copyCount H := by
  classical
  let SubT := {S : G.Subgraph // Nonempty (H ≃g S.coe)}
  let proj : H.Copy G → SubT := fun φ ↦ ⟨φ.toSubgraph, ⟨φ.isoToSubgraph⟩⟩
  have hfiber : ∀ S : SubT,
      #(Finset.univ.filter fun φ : H.Copy G ↦ proj φ = S) ≤ (Fintype.card W).factorial := by
    intro S
    let fib := Finset.univ.filter fun φ : H.Copy G ↦ proj φ = S
    let toPerm : {φ // φ ∈ fib} → Equiv.Perm W := fun φ ↦
      have hS : φ.1.toSubgraph = S.1 := congrArg Subtype.val (Finset.mem_filter.mp φ.2).2
      have hcard_eq : Fintype.card W = Fintype.card S.1.verts :=
        Fintype.card_congr S.2.some.toEquiv
      have hmaps : ∀ w : W, φ.1 w ∈ S.1.verts := fun w ↦ by
        rw [← hS]; exact ⟨w, trivial, rfl⟩
      let g : W → S.1.verts := fun w ↦ ⟨φ.1 w, hmaps w⟩
      have hginj : Function.Injective g := fun w₁ w₂ heq ↦
        φ.1.injective (congrArg Subtype.val heq)
      let e : W ≃ S.1.verts :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩)
      e.trans S.2.some.toEquiv.symm
    have hinj : Function.Injective toPerm := fun φ₁ φ₂ heq ↦ by
      refine Subtype.ext (Copy.ext fun w ↦ ?_)
      have hw := congrArg (fun p : Equiv.Perm W ↦ (S.2.some.toEquiv (p w)).1) heq
      simpa only [toPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
        using hw
    calc
      #fib = Fintype.card {φ // φ ∈ fib} := (Fintype.card_coe fib).symm
      _ ≤ Fintype.card (Equiv.Perm W) := Fintype.card_le_of_injective toPerm hinj
      _ = (Fintype.card W).factorial := Fintype.card_perm
  have hsum := Finset.card_eq_sum_card_fiberwise (f := proj)
    (s := (Finset.univ : Finset (H.Copy G))) (t := (Finset.univ : Finset SubT))
    (fun _ _ ↦ Finset.mem_univ _)
  have hcard_lab : G.labelledCopyCount H = #(Finset.univ : Finset (H.Copy G)) := by
    rw [labelledCopyCount, Finset.card_univ]
  have hcard_cop : G.copyCount H = #(Finset.univ : Finset SubT) := by
    rw [copyCount, Finset.card_univ, Fintype.card_subtype]
  rw [hcard_lab, hcard_cop, hsum]
  calc
    ∑ S ∈ (Finset.univ : Finset SubT), #(Finset.univ.filter fun φ : H.Copy G ↦ proj φ = S)
      ≤ ∑ _S ∈ (Finset.univ : Finset SubT), (Fintype.card W).factorial :=
        Finset.sum_le_sum fun S _ ↦ hfiber S
    _ = (Fintype.card W).factorial * #(Finset.univ : Finset SubT) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 1. Degree-Sum Pigeonhole for Edge-Disjoint Odd-Length Paths -/

private def HasOddArcPath {n k m : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin m → (cycleGraph (2 * k + 1)).Copy G) (r : Fin k) (i : Fin m) (x : Fin n) : Prop :=
  ∃ π : Fin (2 * r.1 + 2) → Fin n,
    Function.Injective π ∧ G.Adj x (π 0) ∧ G.Adj x (π ⟨2 * r.1 + 1, by omega⟩) ∧
    (∀ j, π j ≠ x) ∧
    ∀ j : Fin (2 * r.1 + 1),
      s(π ⟨j.1, by omega⟩, π ⟨j.1 + 1, by omega⟩) ∈ copyEdgeSet (f i)

private lemma exists_good_vertices_odd_paths {n k m : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {η ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε)
    (hdeg : (1 / (2 * (k : ℝ) + 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ))
    (hm : ε * (n : ℝ) ^ 2 ≤ (m : ℝ))
    (f : Fin m → (cycleGraph (2 * k + 1)).Copy G)
    (hf : Pairwise fun i j ↦ Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j)))
    (hn : 2 * (2 * (k : ℝ) + 1) / η ≤ (n : ℝ)) :
    let ε' : ℝ := (η / (4 * (k : ℝ))) * ε
    ∃ (r : Fin k) (X : Finset (Fin n)) (I : Fin n → Finset (Fin m)),
      ε' * (n : ℝ) ≤ (#X : ℝ) ∧
      ∀ x ∈ X, ε' * (n : ℝ) ^ 2 ≤ (#(I x) : ℝ) ∧ ∀ i ∈ I x, HasOddArcPath G f r i x := by
  classical
  intro ε'
  let ℓ := 2 * k + 1
  have hℓ3 : 3 ≤ ℓ := by omega
  have : NeZero ℓ := ⟨by omega⟩
  have hℓR : (ℓ : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [ℓ]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hℓ_le_ηn : (ℓ : ℝ) ≤ (η / 2) * (n : ℝ) := by
    rw [← hℓR] at hn
    have h1 := (div_le_iff₀ hη).mp hn
    linarith
  let Vc : Fin m → Finset (Fin n) := fun i ↦ Finset.univ.image (f i)
  have hVc_card : ∀ i : Fin m, #(Vc i) = ℓ := fun i ↦ by
    dsimp [Vc]
    rw [Finset.card_image_of_injective (f := ⇑(f i)) Finset.univ (fun a b h ↦ (f i).injective h),
      Finset.card_fin]
  let T : Fin m → Finset (Fin n) := fun i ↦
    (Finset.univ.filter fun x : Fin n ↦ 2 ≤ #(G.neighborFinset x ∩ Vc i)) \ Vc i
  have hT_card : ∀ i : Fin m, (η / 2) * (n : ℝ) ≤ (#(T i) : ℝ) := by
    intro i
    let S := Finset.univ.filter fun x : Fin n ↦ 2 ≤ #(G.neighborFinset x ∩ Vc i)
    have hdbl : ∑ x : Fin n, #(G.neighborFinset x ∩ Vc i) = ∑ v ∈ Vc i, G.degree v := by
      have h1 : ∀ x : Fin n,
          #(G.neighborFinset x ∩ Vc i) = ∑ v ∈ Vc i, if G.Adj x v then 1 else 0 := fun x ↦ by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext v
        simp [mem_neighborFinset, and_comm]
      have h2 : ∀ v : Fin n, G.degree v = ∑ x : Fin n, if G.Adj x v then 1 else 0 := fun v ↦ by
        rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp [mem_neighborFinset, adj_comm]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have hsum_lb : (1 + (ℓ : ℝ) * η) * (n : ℝ) ≤
        ∑ x : Fin n, (#(G.neighborFinset x ∩ Vc i) : ℝ) := by
      have hnat : ℓ * G.minDegree ≤ ∑ v ∈ Vc i, G.degree v := by
        calc
          ℓ * G.minDegree = ∑ _v ∈ Vc i, G.minDegree := by
            rw [Finset.sum_const, hVc_card i, smul_eq_mul]
          _ ≤ ∑ v ∈ Vc i, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
      have hR : (ℓ : ℝ) * (G.minDegree : ℝ) ≤ ∑ x : Fin n, (#(G.neighborFinset x ∩ Vc i) : ℝ) := by
        rw [← Nat.cast_sum, hdbl]
        exact_mod_cast hnat
      have hmul : (1 + (ℓ : ℝ) * η) * (n : ℝ) = (ℓ : ℝ) * ((1 / (ℓ : ℝ) + η) * (n : ℝ)) := by
        field_simp [hℓ_pos.ne']
      rw [hmul, hℓR]
      exact (mul_le_mul_of_nonneg_left hdeg (by positivity)).trans (by rwa [← hℓR])
    have hsum_ub : (∑ x : Fin n, (#(G.neighborFinset x ∩ Vc i) : ℝ)) ≤
        (ℓ : ℝ) * (#S : ℝ) + (n : ℝ) := by
      have hpt : ∀ x : Fin n, (#(G.neighborFinset x ∩ Vc i) : ℝ) ≤
          (if x ∈ S then (ℓ : ℝ) else 0) + 1 := fun x ↦ by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte]
          have hle : #(G.neighborFinset x ∩ Vc i) ≤ ℓ :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq (hVc_card i)
          linarith [show (#(G.neighborFinset x ∩ Vc i) : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hle]
        · simp only [hx, ↓reduceIte, zero_add]
          have hlt : #(G.neighborFinset x ∩ Vc i) < 2 := by
            simpa [S] using hx
          have hle1 : #(G.neighborFinset x ∩ Vc i) ≤ 1 := by omega
          exact_mod_cast hle1
      calc
        ∑ x : Fin n, (#(G.neighborFinset x ∩ Vc i) : ℝ)
          ≤ ∑ x : Fin n, ((if x ∈ S then (ℓ : ℝ) else 0) + 1) :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = (∑ x : Fin n, if x ∈ S then (ℓ : ℝ) else 0) + (n : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
        _ = (ℓ : ℝ) * (#S : ℝ) + (n : ℝ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hS_lb : η * (n : ℝ) ≤ (#S : ℝ) := by
      have h1 : (ℓ : ℝ) * (η * (n : ℝ)) ≤ (ℓ : ℝ) * (#S : ℝ) := by linarith
      exact le_of_mul_le_mul_left h1 hℓ_pos
    have hsdiff : #S ≤ #(T i) + ℓ := by
      have hsub : S ⊆ T i ∪ Vc i := fun x hx ↦ by
        by_cases hv : x ∈ Vc i
        · exact Finset.mem_union_right _ hv
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hv⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq
        (by rw [hVc_card i]))
    have hsdiffR : (#S : ℝ) ≤ (#(T i) : ℝ) + (ℓ : ℝ) := by exact_mod_cast hsdiff
    linarith
  have hT_arc : ∀ (i : Fin m) (x : Fin n), x ∈ T i → ∃ r : Fin k, HasOddArcPath G f r i x := by
    intro i x hx
    obtain ⟨hxS, hxV⟩ := Finset.mem_sdiff.mp hx
    have h2 : 1 < #(G.neighborFinset x ∩ Vc i) := by
      have hge : 2 ≤ #(G.neighborFinset x ∩ Vc i) := (Finset.mem_filter.mp hxS).2
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    obtain ⟨huN, huV⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvN, hvV⟩ := Finset.mem_inter.mp hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huV
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvV
    have hab : a ≠ b := fun h ↦ huv (congrArg (f i) h)
    have hmk_path : ∀ (p q : Fin ℓ) (r : Fin k), (q - p).1 = 2 * r.1 + 1 →
        G.Adj x (f i p) → G.Adj x (f i q) → HasOddArcPath G f r i x := by
      intro p q r hdist hp hq
      let π : Fin (2 * r.1 + 2) → Fin n := fun j ↦ f i (p + ⟨j.1, by omega⟩)
      have hπ_inj : Function.Injective π := fun j₁ j₂ heq ↦ by
        have hsum := (f i).injective heq
        have hfin : (⟨j₁.1, by omega⟩ : Fin ℓ) = ⟨j₂.1, by omega⟩ := add_left_cancel hsum
        exact Fin.ext (Fin.mk.inj hfin)
      have hπ0 : π 0 = f i p := by
        dsimp [π]
        congr 1
        exact add_zero p
      have hπend : π ⟨2 * r.1 + 1, by omega⟩ = f i q := by
        dsimp [π]
        congr 1
        have hsub : (⟨2 * r.1 + 1, by omega⟩ : Fin ℓ) = q - p := Fin.ext hdist.symm
        rw [hsub]
        abel
      refine ⟨π, hπ_inj, hπ0 ▸ hp, hπend ▸ hq, fun j heq ↦ hxV (Finset.mem_image.mpr
        ⟨p + ⟨j.1, by omega⟩, Finset.mem_univ _, heq⟩), fun j ↦ ?_⟩
      refine ⟨s(p + ⟨j.1, by omega⟩, p + ⟨j.1 + 1, by omega⟩), ?_, rfl⟩
      rw [mem_edgeSet, cycleGraph_adj']
      right
      have h1 : (p + ⟨j.1 + 1, by omega⟩ : Fin ℓ) - (p + ⟨j.1, by omega⟩) =
          ⟨j.1 + 1, by omega⟩ - ⟨j.1, by omega⟩ := by abel
      rw [h1, Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (Nat.le_succ j.1))]
      dsimp
      omega
    have hba_pos : 0 < (b - a).1 := by
      by_contra h0
      have hval : (b - a).1 = 0 := by omega
      exact hab (sub_eq_zero.mp (Fin.ext hval)).symm
    have hba_lt : (b - a).1 < ℓ := (b - a).2
    have hab_lt : (a - b).1 < ℓ := (a - b).2
    have hab_sum : (b - a).1 + (a - b).1 = ℓ := by
      have hneg : a - b = -(b - a) := by abel
      rw [hneg, Fin.val_neg' (b - a), Nat.mod_eq_of_lt (by omega)]
      omega
    by_cases hodd : (b - a).1 % 2 = 1
    · refine ⟨⟨(b - a).1 / 2, by omega⟩,
        hmk_path a b ⟨(b - a).1 / 2, by omega⟩ (show (b - a).1 = 2 * ((b - a).1 / 2) + 1 by omega)
          ((G.mem_neighborFinset x _).mp huN) ((G.mem_neighborFinset x _).mp hvN)⟩
    · refine ⟨⟨(a - b).1 / 2, by omega⟩,
        hmk_path b a ⟨(a - b).1 / 2, by omega⟩ (show (a - b).1 = 2 * ((a - b).1 / 2) + 1 by omega)
          ((G.mem_neighborFinset x _).mp hvN) ((G.mem_neighborFinset x _).mp huN)⟩
  let P_all : Finset (Fin m × Fin n) := Finset.univ.filter fun p ↦ p.2 ∈ T p.1
  let P_r : Fin k → Finset (Fin m × Fin n) := fun r ↦
    Finset.univ.filter fun p ↦ HasOddArcPath G f r p.1 p.2
  have hP_sub : P_all ⊆ Finset.univ.biUnion P_r := fun p hp ↦ by
    obtain ⟨r, hr⟩ := hT_arc p.1 p.2 (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hr⟩⟩
  have hP_all_card : (η / 2) * ε * (n : ℝ) ^ 3 ≤ (#P_all : ℝ) := by
    have hcard_eq : #P_all = ∑ i : Fin m, #(T i) := by
      have h1 : P_all = Finset.univ.biUnion fun i : Fin m ↦ (T i).image fun x ↦ (i, x) := by
        ext ⟨i, x⟩
        simp [P_all]
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.card_image_of_injective (f := fun x : Fin n ↦ (i, x)) (T i)
          fun x₁ x₂ h ↦ (Prod.mk.inj h).2
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨i, x⟩ h1 h2
        obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [hcard_eq, Nat.cast_sum]
    calc
      (η / 2) * ε * (n : ℝ) ^ 3 = (ε * (n : ℝ) ^ 2) * ((η / 2) * (n : ℝ)) := by ring
      _ ≤ (m : ℝ) * ((η / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = ∑ _i : Fin m, ((η / 2) * (n : ℝ)) := by simp
      _ ≤ ∑ i : Fin m, (#(T i) : ℝ) := Finset.sum_le_sum fun i _ ↦ hT_card i
  have hex_r : ∃ r : Fin k, (η / (2 * (k : ℝ))) * ε * (n : ℝ) ^ 3 ≤ (#(P_r r) : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ r : Fin k, (#(P_r r) : ℝ) <
        ∑ _r : Fin k, ((η / (2 * (k : ℝ))) * ε * (n : ℝ) ^ 3) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r _ ↦ hall r
    have hsum_rhs : ∑ _r : Fin k, ((η / (2 * (k : ℝ))) * ε * (n : ℝ) ^ 3) =
        (η / 2) * ε * (n : ℝ) ^ 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne']
    have hcard_bi : (#P_all : ℝ) ≤ ∑ r : Fin k, (#(P_r r) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hP_sub).trans Finset.card_biUnion_le
    linarith
  obtain ⟨r, hr⟩ := hex_r
  have hm_le_n2 : m ≤ n ^ 2 := by
    have hH_edge : 1 ≤ #(cycleGraph ℓ).edgeFinset := by
      refine Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      rw [mem_edgeFinset, mem_edgeSet, cycleGraph_adj_iff_consec hℓ3]
      left; rfl
    have hpack : (cycleGraph ℓ).HasEdgeDisjointCopies G m := ⟨f, hf⟩
    have hm_le : m ≤ #G.edgeFinset :=
      (le_mul_of_one_le_right (Nat.zero_le _) hH_edge).trans hpack.mul_card_edgeFinset_le
    have hG_le : #G.edgeFinset ≤ n ^ 2 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, Nat.choose_two_right] at h1; rw [sq]
      exact h1.trans ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
    exact hm_le.trans hG_le
  let I_of : Fin n → Finset (Fin m) := fun x ↦
    Finset.univ.filter fun i : Fin m ↦ HasOddArcPath G f r i x
  let X : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ ε' * (n : ℝ) ^ 2 ≤ (#(I_of x) : ℝ)
  have hP_r_sum : #((P_r r)) = ∑ x : Fin n, #(I_of x) := by
    have h1 : P_r r = Finset.univ.biUnion fun x : Fin n ↦ (I_of x).image fun i ↦ (i, x) := by
      ext ⟨i, x⟩
      simp [P_r, I_of]
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact Finset.card_image_of_injective (f := fun i : Fin m ↦ (i, x)) (I_of x)
        fun i₁ i₂ h ↦ (Prod.mk.inj h).1
    · intro x₁ _ x₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨i, x⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
  have hsum_ub : ∑ x : Fin n, (#(I_of x) : ℝ) ≤
      (#X : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) * (ε' * (n : ℝ) ^ 2) := by
    have hpt : ∀ x : Fin n, (#(I_of x) : ℝ) ≤
        (if x ∈ X then (n : ℝ) ^ 2 else 0) + ε' * (n : ℝ) ^ 2 := fun x ↦ by
      by_cases hx : x ∈ X
      · simp only [hx, ↓reduceIte]
        have hle : #(I_of x) ≤ n ^ 2 := (Finset.card_filter_le _ _).trans
          (by simpa using hm_le_n2)
        have hleR : (#(I_of x) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
        linarith [show (0 : ℝ) ≤ ε' * (n : ℝ) ^ 2 by positivity]
      · simp only [hx, ↓reduceIte, zero_add]
        exact le_of_not_ge (by simpa [X] using hx)
    calc
      ∑ x : Fin n, (#(I_of x) : ℝ)
        ≤ ∑ x : Fin n, ((if x ∈ X then (n : ℝ) ^ 2 else 0) + ε' * (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (∑ x : Fin n, if x ∈ X then (n : ℝ) ^ 2 else 0) + (n : ℝ) * (ε' * (n : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (#X : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) * (ε' * (n : ℝ) ^ 2) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hX_lb : ε' * (n : ℝ) ≤ (#X : ℝ) := by
    have hsum_lb : 2 * ε' * (n : ℝ) ^ 3 ≤ ∑ x : Fin n, (#(I_of x) : ℝ) := by
      rw [← Nat.cast_sum, ← hP_r_sum]
      have h2 : 2 * ε' * (n : ℝ) ^ 3 = (η / (2 * (k : ℝ))) * ε * (n : ℝ) ^ 3 := by
        dsimp [ε']; ring
      linarith
    have hmul : (ε' * (n : ℝ)) * (n : ℝ) ^ 2 ≤ (#X : ℝ) * (n : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hn_pos 2)
  exact ⟨r, X, I_of, hX_lb, fun x hx ↦
    ⟨(Finset.mem_filter.mp hx).2, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩⟩

/-! ### 2. Symmetric Endpoint Peeling and Chain Extension -/

private def IsGPath {n : ℕ} (G : SimpleGraph (Fin n)) (L : List (Fin n)) : Prop :=
  ∀ j (hj : j + 1 < L.length), G.Adj L[j] L[j + 1]

private lemma isGPath_cons {n : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n} {L : List (Fin n)}
    (hL : IsGPath G L) (hne : L ≠ []) (hadj : G.Adj w (L.head hne)) :
    IsGPath G (w :: L) := by
  intro j hj
  cases j with
  | zero =>
    simpa [List.head_eq_getElem_zero] using hadj
  | succ j =>
    simpa using hL j (by simpa using hj)

private lemma isGPath_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {L : List (Fin n)}
    (hL : IsGPath G L) : IsGPath G L.reverse := by
  intro j hj
  rw [List.length_reverse] at hj
  rw [List.getElem_reverse, List.getElem_reverse]
  have hidx : L.length - 1 - j = (L.length - 1 - (j + 1)) + 1 := by omega
  have hstep := hL (L.length - 1 - (j + 1)) (by omega)
  simpa only [← hidx] using G.adj_symm hstep

private lemma peel_odd_paths {n m r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (I₀ : Finset (Fin m)) (π : Fin m → Fin (2 * r + 2) → Fin n)
    (hdisj : ∀ i₁ ∈ I₀, ∀ i₂ ∈ I₀, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin (2 * r + 1),
      s(π i₁ ⟨j₁.1, by omega⟩, π i₁ ⟨j₁.1 + 1, by omega⟩) ≠
        s(π i₂ ⟨j₂.1, by omega⟩, π i₂ ⟨j₂.1 + 1, by omega⟩))
    (hadj : ∀ i ∈ I₀, ∀ j : Fin (2 * r + 1), G.Adj (π i ⟨j.1, by omega⟩) (π i ⟨j.1 + 1, by omega⟩))
    (hend : ∀ i ∈ I₀, G.Adj x (π i 0) ∧ G.Adj x (π i ⟨2 * r + 1, by omega⟩))
    {ε' : ℝ} (hε' : 0 < ε') (hI₀ : ε' * (n : ℝ) ^ 2 ≤ (#I₀ : ℝ)) :
    let δ : ℝ := ε' / (4 * (r : ℝ) + 2)
    ∀ t : ℕ, (ht : t ≤ r) →
      ∃ (A B : Fin (t + 1) → Finset (Fin n)) (I : Finset (Fin m)),
        A 0 = G.neighborFinset x ∧ B 0 = G.neighborFinset x ∧
        (∀ j : Fin t, ∀ u ∈ A j.succ, δ * (n : ℝ) ≤ (#(G.neighborFinset u ∩ A j.castSucc) : ℝ)) ∧
        (∀ j : Fin t, ∀ u ∈ B j.succ, δ * (n : ℝ) ≤ (#(G.neighborFinset u ∩ B j.castSucc) : ℝ)) ∧
        I ⊆ I₀ ∧ (ε' - 2 * (t : ℝ) * δ) * (n : ℝ) ^ 2 ≤ (#I : ℝ) ∧
        ∀ i ∈ I, π i ⟨t, by omega⟩ ∈ A ⟨t, by omega⟩ ∧
          π i ⟨2 * r + 1 - t, by omega⟩ ∈ B ⟨t, by omega⟩ := by
  classical
  intro δ t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ ↦ G.neighborFinset x, fun _ ↦ G.neighborFinset x, I₀, rfl, rfl,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, Finset.Subset.refl _, ?_, fun i hi ↦ ?_⟩
    · simpa using hI₀
    · exact ⟨(G.mem_neighborFinset x _).mpr (hend i hi).1,
        (G.mem_neighborFinset x _).mpr (hend i hi).2⟩
  | succ t ih =>
    intro ht
    obtain ⟨A, B, I, hA0, hB0, hAdeg, hBdeg, hIsub, hIcard, hImem⟩ := ih (by omega)
    let A_next : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
      δ * (n : ℝ) ≤ (#(I.filter fun i ↦ π i ⟨t + 1, by omega⟩ = u) : ℝ)
    let I_mid : Finset (Fin m) := I.filter fun i ↦ π i ⟨t + 1, by omega⟩ ∈ A_next
    have hI_mid_card : (#I : ℝ) - δ * (n : ℝ) ^ 2 ≤ (#I_mid : ℝ) := by
      have hsdiff : #(I \ I_mid) =
          ∑ u ∈ Finset.univ \ A_next, #(I.filter fun i ↦ π i ⟨t + 1, by omega⟩ = u) := by
        have hpart : I \ I_mid = (Finset.univ \ A_next).biUnion
            fun u ↦ I.filter fun i ↦ π i ⟨t + 1, by omega⟩ = u := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
            true_and, I_mid]
          constructor
          · rintro ⟨hi, hnot⟩
            exact ⟨π i ⟨t + 1, by omega⟩, fun hm ↦ hnot ⟨hi, hm⟩, hi, rfl⟩
          · rintro ⟨u, hu, hi, rfl⟩
            exact ⟨hi, fun h ↦ hu h.2⟩
        rw [hpart, Finset.card_biUnion]
        intro u₁ _ u₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbad : (#(I \ I_mid) : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
        rw [hsdiff, Nat.cast_sum]
        calc
          ∑ u ∈ Finset.univ \ A_next, (#(I.filter fun i ↦ π i ⟨t + 1, by omega⟩ = u) : ℝ)
            ≤ ∑ _u ∈ Finset.univ \ A_next, (δ * (n : ℝ)) := by
              refine Finset.sum_le_sum fun u hu ↦ le_of_not_ge ?_
              have hnot : u ∉ A_next := (Finset.mem_sdiff.mp hu).2
              simpa [A_next] using hnot
          _ = (#(Finset.univ \ A_next) : ℝ) * (δ * (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (δ * (n : ℝ)) := by
              have hle : #(Finset.univ \ A_next) ≤ n :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
          _ = δ * (n : ℝ) ^ 2 := by ring
      have hadd : #I_mid + #(I \ I_mid) = #I := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I)]
      have haddR : (#I_mid : ℝ) + (#(I \ I_mid) : ℝ) = (#I : ℝ) := by exact_mod_cast hadd
      linarith
    let B_next : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
      δ * (n : ℝ) ≤ (#(I_mid.filter fun i ↦ π i ⟨2 * r - t, by omega⟩ = u) : ℝ)
    let I_next : Finset (Fin m) := I_mid.filter fun i ↦ π i ⟨2 * r - t, by omega⟩ ∈ B_next
    have hI_next_card : (#I_mid : ℝ) - δ * (n : ℝ) ^ 2 ≤ (#I_next : ℝ) := by
      have hsdiff : #(I_mid \ I_next) =
          ∑ u ∈ Finset.univ \ B_next, #(I_mid.filter fun i ↦ π i ⟨2 * r - t, by omega⟩ = u) := by
        have hpart : I_mid \ I_next = (Finset.univ \ B_next).biUnion
            fun u ↦ I_mid.filter fun i ↦ π i ⟨2 * r - t, by omega⟩ = u := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
            true_and, I_next]
          constructor
          · rintro ⟨hi, hnot⟩
            exact ⟨π i ⟨2 * r - t, by omega⟩, fun hm ↦ hnot ⟨hi, hm⟩, hi, rfl⟩
          · rintro ⟨u, hu, hi, rfl⟩
            exact ⟨hi, fun h ↦ hu h.2⟩
        rw [hpart, Finset.card_biUnion]
        intro u₁ _ u₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbad : (#(I_mid \ I_next) : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
        rw [hsdiff, Nat.cast_sum]
        calc
          ∑ u ∈ Finset.univ \ B_next, (#(I_mid.filter fun i ↦ π i ⟨2 * r - t, by omega⟩ = u) : ℝ)
            ≤ ∑ _u ∈ Finset.univ \ B_next, (δ * (n : ℝ)) := by
              refine Finset.sum_le_sum fun u hu ↦ le_of_not_ge ?_
              have hnot : u ∉ B_next := (Finset.mem_sdiff.mp hu).2
              simpa [B_next] using hnot
          _ = (#(Finset.univ \ B_next) : ℝ) * (δ * (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (δ * (n : ℝ)) := by
              have hle : #(Finset.univ \ B_next) ≤ n :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
          _ = δ * (n : ℝ) ^ 2 := by ring
      have hadd : #I_next + #(I_mid \ I_next) = #I_mid := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I_mid)]
      have haddR : (#I_next : ℝ) + (#(I_mid \ I_next) : ℝ) = (#I_mid : ℝ) := by exact_mod_cast hadd
      linarith
    have hA_next_deg : ∀ u ∈ A_next,
        δ * (n : ℝ) ≤ (#(G.neighborFinset u ∩ A ⟨t, by omega⟩) : ℝ) := by
      intro u hu
      let J := I.filter fun i ↦ π i ⟨t + 1, by omega⟩ = u
      have hJ_lb : δ * (n : ℝ) ≤ (#J : ℝ) := (Finset.mem_filter.mp hu).2
      have hsub : J.image (fun i ↦ π i ⟨t, by omega⟩) ⊆ G.neighborFinset u ∩ A ⟨t, by omega⟩ := by
        intro w hw
        obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hiI, hiu⟩ := Finset.mem_filter.mp hiJ
        refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr ?_, (hImem i hiI).1⟩
        rw [← hiu]
        exact G.adj_symm (hadj i (hIsub hiI) ⟨t, by omega⟩)
      have hinj : Set.InjOn (fun i ↦ π i ⟨t, by omega⟩) (J : Set (Fin m)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        obtain ⟨hi₁I, hu₁⟩ := Finset.mem_filter.mp hi₁
        obtain ⟨hi₂I, hu₂⟩ := Finset.mem_filter.mp hi₂
        by_contra hne
        have hbad := hdisj i₁ (hIsub hi₁I) i₂ (hIsub hi₂I) hne ⟨t, by omega⟩ ⟨t, by omega⟩
        apply hbad
        dsimp at heq ⊢
        rw [heq, hu₁, hu₂]
      have hle : #J ≤ #(G.neighborFinset u ∩ A ⟨t, by omega⟩) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      exact hJ_lb.trans (by exact_mod_cast hle)
    have hB_next_deg : ∀ u ∈ B_next,
        δ * (n : ℝ) ≤ (#(G.neighborFinset u ∩ B ⟨t, by omega⟩) : ℝ) := by
      intro u hu
      let J := I_mid.filter fun i ↦ π i ⟨2 * r - t, by omega⟩ = u
      have hJ_lb : δ * (n : ℝ) ≤ (#J : ℝ) := (Finset.mem_filter.mp hu).2
      have hsub : J.image (fun i ↦ π i ⟨2 * r + 1 - t, by omega⟩) ⊆
          G.neighborFinset u ∩ B ⟨t, by omega⟩ := by
        intro w hw
        obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hiM, hiu⟩ := Finset.mem_filter.mp hiJ
        have hiI : i ∈ I := (Finset.mem_filter.mp hiM).1
        refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr ?_, (hImem i hiI).2⟩
        rw [← hiu]
        have hidx : 2 * r - t + 1 = 2 * r + 1 - t := by omega
        simpa only [hidx] using hadj i (hIsub hiI) ⟨2 * r - t, by omega⟩
      have hinj : Set.InjOn (fun i ↦ π i ⟨2 * r + 1 - t, by omega⟩) (J : Set (Fin m)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        obtain ⟨hi₁M, hu₁⟩ := Finset.mem_filter.mp hi₁
        obtain ⟨hi₂M, hu₂⟩ := Finset.mem_filter.mp hi₂
        have hi₁I : i₁ ∈ I := (Finset.mem_filter.mp hi₁M).1
        have hi₂I : i₂ ∈ I := (Finset.mem_filter.mp hi₂M).1
        by_contra hne
        have hbad := hdisj i₁ (hIsub hi₁I) i₂ (hIsub hi₂I) hne
          ⟨2 * r - t, by omega⟩ ⟨2 * r - t, by omega⟩
        apply hbad
        have hidx : 2 * r - t + 1 = 2 * r + 1 - t := by omega
        have heq' : π i₁ ⟨2 * r - t + 1, by omega⟩ = π i₂ ⟨2 * r - t + 1, by omega⟩ := by
          simpa only [hidx] using heq
        dsimp at heq' ⊢
        rw [hu₁, hu₂, heq']
      have hle : #J ≤ #(G.neighborFinset u ∩ B ⟨t, by omega⟩) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      exact hJ_lb.trans (by exact_mod_cast hle)
    let A' : Fin (t + 2) → Finset (Fin n) := fun j ↦
      if h : j.1 < t + 1 then A ⟨j.1, h⟩ else A_next
    let B' : Fin (t + 2) → Finset (Fin n) := fun j ↦
      if h : j.1 < t + 1 then B ⟨j.1, h⟩ else B_next
    refine ⟨A', B', I_next, ?_, ?_, ?_, ?_,
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hIsub), ?_, ?_⟩
    · simpa [A'] using hA0
    · simpa [B'] using hB0
    · intro j u hu
      by_cases hj : j.1 < t
      · have hj1 : j.succ.1 < t + 1 := by simp; omega
        have hj0 : j.castSucc.1 < t + 1 := by simp; omega
        simp only [A', hj1, hj0, ↓reduceDIte] at hu ⊢
        exact hAdeg ⟨j.1, hj⟩ u hu
      · have hj_eq : j.1 = t := by omega
        have hj1 : ¬ j.succ.1 < t + 1 := by simp; omega
        have hj0 : j.castSucc.1 < t + 1 := by simp; omega
        simp only [A', hj1, hj0, ↓reduceDIte] at hu ⊢
        simpa only [Fin.val_castSucc, hj_eq] using hA_next_deg u hu
    · intro j u hu
      by_cases hj : j.1 < t
      · have hj1 : j.succ.1 < t + 1 := by simp; omega
        have hj0 : j.castSucc.1 < t + 1 := by simp; omega
        simp only [B', hj1, hj0, ↓reduceDIte] at hu ⊢
        exact hBdeg ⟨j.1, hj⟩ u hu
      · have hj_eq : j.1 = t := by omega
        have hj1 : ¬ j.succ.1 < t + 1 := by simp; omega
        have hj0 : j.castSucc.1 < t + 1 := by simp; omega
        simp only [B', hj1, hj0, ↓reduceDIte] at hu ⊢
        simpa only [Fin.val_castSucc, hj_eq] using hB_next_deg u hu
    · push_cast
      linarith
    · intro i hi
      obtain ⟨hiM, hBmem⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hAmem⟩ := Finset.mem_filter.mp hiM
      have hidx : 2 * r + 1 - (t + 1) = 2 * r - t := by omega
      refine ⟨?_, ?_⟩
      · simpa [A'] using hAmem
      · simpa only [B', lt_self_iff_false, ↓reduceDIte, hidx] using hBmem

private lemma extend_gpath_chain {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (T_last : Finset (Fin n)) :
    ∀ (q : ℕ) (S : Fin (q + 1) → Finset (Fin n)) (D c : ℝ) (m : ℕ),
      0 ≤ c → c + ((m + q : ℕ) : ℝ) ≤ D →
      (∀ j : Fin q, ∀ u ∈ S j.succ, D ≤ (#(G.neighborFinset u ∩ S j.castSucc) : ℝ)) →
      ∀ F : Finset (List (Fin n)),
        (∀ L ∈ F, L.length = m ∧ L.Nodup ∧ x ∉ L ∧ IsGPath G L ∧
          ∃ h : L ≠ [], L.head h ∈ S ⟨q, by omega⟩ ∧ L.getLast h ∈ T_last) →
        ∃ F' : Finset (List (Fin n)),
          (#F : ℝ) * c ^ q ≤ (#F' : ℝ) ∧
          ∀ L ∈ F', L.length = m + q ∧ L.Nodup ∧ x ∉ L ∧ IsGPath G L ∧
            ∃ h : L ≠ [], L.head h ∈ S 0 ∧ L.getLast h ∈ T_last := by
  classical
  intro q
  induction q with
  | zero =>
    intro S D c m _ _ _ F hF
    exact ⟨F, by simp, hF⟩
  | succ q ih =>
    intro S D c m hc hD hdeg F hF
    let extOf : List (Fin n) → Finset (List (Fin n)) := fun L ↦
      if h : L ≠ [] then
        ((G.neighborFinset (L.head h) ∩ S ⟨q, by omega⟩) \ insert x L.toFinset).image
          fun w ↦ w :: L
      else ∅
    let F₁ : Finset (List (Fin n)) := F.biUnion extOf
    have hF₁_card : (#F : ℝ) * c ≤ (#F₁ : ℝ) := by
      have hdisj : (F : Set (List (Fin n))).PairwiseDisjoint extOf := by
        intro L₁ _ L₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro M hM₁ hM₂
        dsimp only [extOf] at hM₁ hM₂
        by_cases h1 : L₁ ≠ [] <;> by_cases h2 : L₂ ≠ []
        · rw [dite_eq_left_of_eq_true (eq_true h1)] at hM₁
          rw [dite_eq_left_of_eq_true (eq_true h2)] at hM₂
          obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hM₁
          obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp hM₂
          exact hne (List.cons.inj heq).2.symm
        · rw [dite_eq_right_of_eq_false (eq_false h2)] at hM₂
          exact (Finset.notMem_empty M hM₂).elim
        · rw [dite_eq_right_of_eq_false (eq_false h1)] at hM₁
          exact (Finset.notMem_empty M hM₁).elim
        · rw [dite_eq_right_of_eq_false (eq_false h1)] at hM₁
          exact (Finset.notMem_empty M hM₁).elim
      rw [Finset.card_biUnion hdisj, Nat.cast_sum]
      calc
        (#F : ℝ) * c = ∑ _L ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ F, (#(extOf L) : ℝ) := by
          refine Finset.sum_le_sum fun L hL ↦ ?_
          obtain ⟨hlen, _, _, _, hne, hhead, _⟩ := hF L hL
          dsimp only [extOf]
          rw [dite_eq_left_of_eq_true (eq_true hne),
            Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1)]
          have hdeg_u : D ≤ (#(G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩) : ℝ) :=
            hdeg ⟨q, by omega⟩ (L.head hne) hhead
          have hforb : #(insert x L.toFinset) ≤ m + 1 := by
            calc
              #(insert x L.toFinset) ≤ #L.toFinset + 1 := Finset.card_insert_le _ _
              _ ≤ L.length + 1 := Nat.add_le_add_right (List.toFinset_card_le L) 1
              _ = m + 1 := by rw [hlen]
          have hsdiff : #(G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩) ≤
              #((G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩) \ insert x L.toFinset) +
                #(insert x L.toFinset) := by
            have hsub : G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩ ⊆
                ((G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩) \ insert x L.toFinset) ∪
                  insert x L.toFinset := fun w hw ↦ by
              by_cases hm : w ∈ insert x L.toFinset
              · exact Finset.mem_union_right _ hm
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hm⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hforbR : (#(insert x L.toFinset) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hforb
          have hsdiffR : (#(G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩) : ℝ) ≤
              (#((G.neighborFinset (L.head hne) ∩ S ⟨q, by omega⟩) \ insert x L.toFinset) : ℝ) +
                (#(insert x L.toFinset) : ℝ) := by exact_mod_cast hsdiff
          have hD' : c + (m : ℝ) + 1 ≤ D := by
            have hcast : ((m + (q + 1) : ℕ) : ℝ) = (m : ℝ) + (q : ℝ) + 1 := by push_cast; ring
            linarith [Nat.cast_nonneg (α := ℝ) q]
          linarith
    have hF₁_prop : ∀ M ∈ F₁, M.length = m + 1 ∧ M.Nodup ∧ x ∉ M ∧ IsGPath G M ∧
        ∃ h : M ≠ [], M.head h ∈ S ⟨q, by omega⟩ ∧ M.getLast h ∈ T_last := by
      intro M hM
      obtain ⟨L, hL, hML⟩ := Finset.mem_biUnion.mp hM
      obtain ⟨hlen, hnodup, hxL, hpath, hne, _, hlast⟩ := hF L hL
      dsimp only [extOf] at hML
      rw [dite_eq_left_of_eq_true (eq_true hne)] at hML
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hML
      obtain ⟨hwInt, hwNot⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hwInt
      have hwx : w ≠ x := fun h ↦ hwNot (Finset.mem_insert.mpr (Or.inl h))
      have hwL : w ∉ L := fun h ↦ hwNot (Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr h)))
      refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hwL, hnodup⟩,
        by simp [Ne.symm hwx, hxL],
        isGPath_cons hpath hne (G.adj_symm ((G.mem_neighborFinset _ w).mp hwN)),
        List.cons_ne_nil w L, hwS, ?_⟩
      simpa [List.getLast_cons hne] using hlast
    let S' : Fin (q + 1) → Finset (Fin n) := fun j ↦ S j.castSucc
    have hdeg' : ∀ j : Fin q, ∀ u ∈ S' j.succ, D ≤ (#(G.neighborFinset u ∩ S' j.castSucc) : ℝ) :=
      fun j u hu ↦ hdeg j.castSucc u hu
    obtain ⟨F', hF'_card, hF'_prop⟩ :=
      ih S' D c (m + 1) hc (by simpa only [show m + 1 + q = m + (q + 1) by omega] using hD)
        hdeg' F₁ hF₁_prop
    refine ⟨F', ?_, fun L hL ↦ ?_⟩
    · calc
        (#F : ℝ) * c ^ (q + 1) = ((#F : ℝ) * c) * c ^ q := by rw [pow_succ', mul_assoc]
        _ ≤ (#F₁ : ℝ) * c ^ q := mul_le_mul_of_nonneg_right hF₁_card (pow_nonneg hc q)
        _ ≤ (#F' : ℝ) := hF'_card
    · obtain ⟨hlen, hnodup, hxL, hpath, hne, hhead, hlast⟩ := hF'_prop L hL
      exact ⟨by omega, hnodup, hxL, hpath, hne, hhead, hlast⟩

private lemma labelledCopyCount_short_odd_cycle_ge {n k m : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {η ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε)
    (hdeg : (1 / (2 * (k : ℝ) + 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ))
    (hm : ε * (n : ℝ) ^ 2 ≤ (m : ℝ))
    (f : Fin m → (cycleGraph (2 * k + 1)).Copy G)
    (hf : Pairwise fun i j ↦ Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j)))
    (hn1 : 2 * (2 * (k : ℝ) + 1) / η ≤ (n : ℝ))
    (hn2 : 4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / (η * ε) ≤ (n : ℝ)) :
    let ε' : ℝ := (η / (4 * (k : ℝ))) * ε
    ∃ r : Fin k,
      (ε' ^ 2 / 2) * ((ε' / (8 * (r.1 : ℝ) + 4)) ^ (2 * r.1)) * (n : ℝ) ^ (2 * r.1 + 3) ≤
        (G.labelledCopyCount (cycleGraph (2 * r.1 + 3)) : ℝ) := by
  classical
  intro ε'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨r, X, I_of, hX_card, hX_good⟩ :=
    exists_good_vertices_odd_paths hk G hη hε0 hdeg hm f hf hn1
  let s := 2 * r.1 + 3
  have hs3 : 3 ≤ s := by omega
  let δ : ℝ := ε' / (4 * (r.1 : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have h2r3_le : ((2 * r.1 + 3 : ℕ) : ℝ) ≤ (δ / 2) * (n : ℝ) := by
    have h1 : (2 * (r.1 : ℝ) + 3) ≤ 2 * (k : ℝ) + 1 := by
      have hr : r.1 + 1 ≤ k := r.2
      have hrR : (r.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hr
      linarith
    have h2 : 4 * (r.1 : ℝ) + 2 ≤ 4 * (k : ℝ) + 2 := by
      have hr : r.1 ≤ k := le_of_lt r.2
      have hrR : (r.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr
      linarith
    have hden_pos : 0 < 2 * (4 * (r.1 : ℝ) + 2) := by positivity
    have h3 : 2 * (2 * (r.1 : ℝ) + 3) * (4 * (r.1 : ℝ) + 2) ≤
        2 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) := by nlinarith
    have h4 : (2 * (2 * (r.1 : ℝ) + 3) * (4 * (r.1 : ℝ) + 2)) / ε' ≤ (n : ℝ) := by
      have hrw : 4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / (η * ε) =
          (4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2)) / ε' := by
        dsimp [ε']; field_simp [hη.ne', hε0.ne', hk_pos.ne']
      rw [hrw] at hn2
      have hnonneg : (0 : ℝ) ≤ 2 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) := by positivity
      have h5 : (2 * (2 * (r.1 : ℝ) + 3) * (4 * (r.1 : ℝ) + 2)) / ε' ≤
          (4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2)) / ε' :=
        div_le_div_of_nonneg_right (by linarith) hε'_pos.le
      exact h5.trans hn2
    have h5 := (div_le_iff₀ hε'_pos).mp h4
    have hcast : ((2 * r.1 + 3 : ℕ) : ℝ) = 2 * (r.1 : ℝ) + 3 := by push_cast; ring
    rw [hcast]
    have hδ_eq : δ / 2 = ε' / (2 * (4 * (r.1 : ℝ) + 2)) := by
      dsimp [δ]; rw [div_div, mul_comm]
    rw [hδ_eq, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  have hfor_x : ∀ x ∈ X,
      (ε' / 2) * (n : ℝ) ^ 2 * ((δ / 2) * (n : ℝ)) ^ (2 * r.1) ≤
        (#(Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) : ℝ) := by
    intro x hx
    let I₀ := I_of x
    have hI₀_card : ε' * (n : ℝ) ^ 2 ≤ (#I₀ : ℝ) := (hX_good x hx).1
    have hpath_ex : ∀ i : Fin m, ∃ π : Fin (2 * r.1 + 2) → Fin n,
        i ∈ I₀ → Function.Injective π ∧ G.Adj x (π 0) ∧
          G.Adj x (π ⟨2 * r.1 + 1, by omega⟩) ∧ (∀ j, π j ≠ x) ∧
          ∀ j : Fin (2 * r.1 + 1),
            s(π ⟨j.1, by omega⟩, π ⟨j.1 + 1, by omega⟩) ∈ copyEdgeSet (f i) :=
      fun i ↦ by
        by_cases hi : i ∈ I₀
        · obtain ⟨π, hπ⟩ := (hX_good x hx).2 i hi
          exact ⟨π, fun _ ↦ hπ⟩
        · exact ⟨fun _ ↦ x, fun h ↦ (hi h).elim⟩
    choose π hπ using hpath_ex
    have hdisj : ∀ i₁ ∈ I₀, ∀ i₂ ∈ I₀, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin (2 * r.1 + 1),
        s(π i₁ ⟨j₁.1, by omega⟩, π i₁ ⟨j₁.1 + 1, by omega⟩) ≠
          s(π i₂ ⟨j₂.1, by omega⟩, π i₂ ⟨j₂.1 + 1, by omega⟩) := by
      intro i₁ hi₁ i₂ hi₂ hne j₁ j₂ heq
      have hm1 := (hπ i₁ hi₁).2.2.2.2 j₁
      have hm2 := (hπ i₂ hi₂).2.2.2.2 j₂
      exact Set.disjoint_left.mp (hf hne) hm1 (heq ▸ hm2)
    have hadj : ∀ i ∈ I₀, ∀ j : Fin (2 * r.1 + 1),
        G.Adj (π i ⟨j.1, by omega⟩) (π i ⟨j.1 + 1, by omega⟩) := fun i hi j ↦
      copyEdgeSet_subset_edgeSet (f i) ((hπ i hi).2.2.2.2 j)
    have hend : ∀ i ∈ I₀, G.Adj x (π i 0) ∧ G.Adj x (π i ⟨2 * r.1 + 1, by omega⟩) := fun i hi ↦
      ⟨(hπ i hi).2.1, (hπ i hi).2.2.1⟩
    obtain ⟨A, B, I_r, hA0, hB0, hAdeg, hBdeg, hIr_sub, hIr_card, hIr_mem⟩ :=
      peel_odd_paths G x I₀ π hdisj hadj hend hε'_pos hI₀_card r.1 le_rfl
    have hIr_half : (ε' / 2) * (n : ℝ) ^ 2 ≤ (#I_r : ℝ) := by
      have hcoeff : ε' / 2 ≤ ε' - 2 * (r.1 : ℝ) * δ := by
        dsimp [δ]
        have hpos : (0 : ℝ) < 4 * (r.1 : ℝ) + 2 := by positivity
        have hrew : ε' - 2 * (r.1 : ℝ) * (ε' / (4 * (r.1 : ℝ) + 2)) =
            ε' * ((2 * (r.1 : ℝ) + 2) / (4 * (r.1 : ℝ) + 2)) := by field_simp [hpos.ne']; ring
        rw [hrew]
        have hfrac : (1 / 2 : ℝ) ≤ (2 * (r.1 : ℝ) + 2) / (4 * (r.1 : ℝ) + 2) := by
          rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
        nlinarith
      exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (n : ℝ))).trans hIr_card
    let F₀ : Finset (List (Fin n)) :=
      I_r.image fun i ↦ [π i ⟨r.1, by omega⟩, π i ⟨r.1 + 1, by omega⟩]
    have hF₀_card : #F₀ = #I_r := by
      refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
      by_contra hne
      have hbad := hdisj i₁ (hIr_sub hi₁) i₂ (hIr_sub hi₂) hne ⟨r.1, by omega⟩ ⟨r.1, by omega⟩
      have h1 : π i₁ ⟨r.1, by omega⟩ = π i₂ ⟨r.1, by omega⟩ := (List.cons.inj heq).1
      have h2 : π i₁ ⟨r.1 + 1, by omega⟩ = π i₂ ⟨r.1 + 1, by omega⟩ :=
        (List.cons.inj (List.cons.inj heq).2).1
      exact hbad (by rw [h1, h2])
    have hF₀_prop : ∀ L ∈ F₀, L.length = 2 ∧ L.Nodup ∧ x ∉ L ∧ IsGPath G L ∧
        ∃ h : L ≠ [], L.head h ∈ A ⟨r.1, by omega⟩ ∧ L.getLast h ∈ B ⟨r.1, by omega⟩ := by
      intro L hL
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
      have hadj_mid : G.Adj (π i ⟨r.1, by omega⟩) (π i ⟨r.1 + 1, by omega⟩) :=
        hadj i (hIr_sub hi) ⟨r.1, by omega⟩
      have hne_uv : π i ⟨r.1, by omega⟩ ≠ π i ⟨r.1 + 1, by omega⟩ := G.ne_of_adj hadj_mid
      have hx1 : π i ⟨r.1, by omega⟩ ≠ x := (hπ i (hIr_sub hi)).2.2.2.1 ⟨r.1, by omega⟩
      have hx2 : π i ⟨r.1 + 1, by omega⟩ ≠ x := (hπ i (hIr_sub hi)).2.2.2.1 ⟨r.1 + 1, by omega⟩
      refine ⟨rfl, by simp [hne_uv], by simp [Ne.symm hx1, Ne.symm hx2], ?_,
        List.cons_ne_nil _ _, (hIr_mem i hi).1, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        exact hadj_mid
      · have hidx : 2 * r.1 + 1 - r.1 = r.1 + 1 := by omega
        simpa only [List.getLast_cons_cons, List.getLast_singleton, hidx] using (hIr_mem i hi).2
    have hc_pos : 0 ≤ (δ / 2) * (n : ℝ) := by positivity
    have hD1 : (δ / 2) * (n : ℝ) + ((2 + r.1 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
      have hle : ((2 + r.1 : ℕ) : ℝ) ≤ ((2 * r.1 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    obtain ⟨F₁, hF₁_card, hF₁_prop⟩ :=
      extend_gpath_chain G x (B ⟨r.1, by omega⟩) r.1 A (δ * (n : ℝ)) ((δ / 2) * (n : ℝ)) 2
        hc_pos hD1 hAdeg F₀ hF₀_prop
    let F₁_rev : Finset (List (Fin n)) := F₁.image List.reverse
    have hF₁_rev_card : #F₁_rev = #F₁ := Finset.card_image_of_injective _ List.reverse_injective
    have hF₁_rev_prop : ∀ L ∈ F₁_rev, L.length = 2 + r.1 ∧ L.Nodup ∧ x ∉ L ∧ IsGPath G L ∧
        ∃ h : L ≠ [], L.head h ∈ B ⟨r.1, by omega⟩ ∧ L.getLast h ∈ A 0 := by
      intro L hL
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨hlen, hnodup, hxM, hpath, hne, hhead, hlast⟩ := hF₁_prop M hM
      have hne' : M.reverse ≠ [] := by simpa using hne
      refine ⟨by simp [hlen], List.nodup_reverse.mpr hnodup, by simpa using hxM,
        isGPath_reverse hpath, hne', ?_, ?_⟩
      · simpa [List.head_reverse] using hlast
      · simpa [List.getLast_reverse] using hhead
    have hD2 : (δ / 2) * (n : ℝ) + ((2 + r.1 + r.1 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
      have hle : ((2 + r.1 + r.1 : ℕ) : ℝ) ≤ ((2 * r.1 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    obtain ⟨F₂, hF₂_card, hF₂_prop⟩ :=
      extend_gpath_chain G x (A 0) r.1 B (δ * (n : ℝ)) ((δ / 2) * (n : ℝ)) (2 + r.1)
        hc_pos hD2 hBdeg F₁_rev hF₁_rev_prop
    have hmk_copy : ∀ L (hL : L ∈ F₂), ∃ φ : (cycleGraph s).Copy G,
        φ 0 = x ∧ ∀ j : Fin (2 * r.1 + 2), φ ⟨j.1 + 1, by omega⟩ = L[j.1]'(by
          have := (hF₂_prop L hL).1; omega) := by
      intro L hL
      obtain ⟨hlen, hnodup, hxL, hpath, hne, hhead, hlast⟩ := hF₂_prop L hL
      have hlen' : L.length = 2 * r.1 + 2 := by omega
      let M := x :: L
      have hM_len : M.length = s := by simp [M, hlen', s]
      have hM_nodup : M.Nodup := List.nodup_cons.mpr ⟨hxL, hnodup⟩
      have hM_adj : ∀ j (hj : j + 1 < M.length), G.Adj M[j] M[j + 1] :=
        isGPath_cons hpath hne ((G.mem_neighborFinset x _).mp (hB0 ▸ hhead))
      have hM_close : G.Adj M[0] M[s - 1] := by
        have hlast_eq : M[s - 1]'(by omega) = L.getLast hne := by
          rw [List.getLast_eq_getElem]
          have h1 : s - 1 = (L.length - 1) + 1 := by omega
          simp only [M, h1, List.getElem_cons_succ]
        rw [hlast_eq]
        exact (G.mem_neighborFinset x _).mp (hA0 ▸ hlast)
      let φ : (cycleGraph s).Copy G :=
        { toHom :=
            { toFun := fun j ↦ M[j.1]'(by omega)
              map_rel' := fun {a b} hab ↦ by
                rw [cycleGraph_adj_iff_consec hs3] at hab
                rcases hab with h | h | ⟨ha, hb⟩ | ⟨hb, ha⟩
                · simpa only [h] using hM_adj a.1 (by omega)
                · exact G.adj_symm (by simpa only [h] using hM_adj b.1 (by omega))
                · simpa only [ha, hb] using hM_close
                · exact G.adj_symm (by simpa only [ha, hb] using hM_close) }
          injective' := fun a b heq ↦ by
            have hnod := List.nodup_iff_injective_getElem.mp hM_nodup
            exact Fin.ext (Fin.mk.inj (@hnod ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ heq)) }
      exact ⟨φ, rfl, fun j ↦ rfl⟩
    let toCopy : {L // L ∈ F₂} →
        {φ : (cycleGraph s).Copy G // φ ∈ Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦
          φ 0 = x} := fun L ↦
      ⟨(hmk_copy L.1 L.2).choose, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmk_copy L.1 L.2).choose_spec.1⟩⟩
    have htoCopy_inj : Function.Injective toCopy := fun L₁ L₂ heq ↦ by
      have hφ : (hmk_copy L₁.1 L₁.2).choose = (hmk_copy L₂.1 L₂.2).choose :=
        congrArg Subtype.val heq
      have hlen1 : L₁.1.length = 2 * r.1 + 2 := by have := (hF₂_prop L₁.1 L₁.2).1; omega
      have hlen2 : L₂.1.length = 2 * r.1 + 2 := by have := (hF₂_prop L₂.1 L₂.2).1; omega
      refine Subtype.ext (List.ext_getElem (hlen1.trans hlen2.symm) fun j hj1 hj2 ↦ ?_)
      have hv1 := (hmk_copy L₁.1 L₁.2).choose_spec.2 ⟨j, by omega⟩
      have hv2 := (hmk_copy L₂.1 L₂.2).choose_spec.2 ⟨j, by omega⟩
      rw [← hv1, ← hv2, hφ]
    have hcard_le : #F₂ ≤ #(Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) := by
      have h1 := Fintype.card_le_of_injective toCopy htoCopy_inj
      simpa only [Fintype.card_coe] using h1
    calc
      (ε' / 2) * (n : ℝ) ^ 2 * ((δ / 2) * (n : ℝ)) ^ (2 * r.1)
        = ((ε' / 2) * (n : ℝ) ^ 2) * ((δ / 2) * (n : ℝ)) ^ r.1 * ((δ / 2) * (n : ℝ)) ^ r.1 := by
          rw [two_mul, pow_add]; ring
      _ ≤ (#F₀ : ℝ) * ((δ / 2) * (n : ℝ)) ^ r.1 * ((δ / 2) * (n : ℝ)) ^ r.1 := by
          rw [hF₀_card]
          gcongr
      _ ≤ (#F₁ : ℝ) * ((δ / 2) * (n : ℝ)) ^ r.1 :=
          mul_le_mul_of_nonneg_right hF₁_card (pow_nonneg hc_pos _)
      _ = (#F₁_rev : ℝ) * ((δ / 2) * (n : ℝ)) ^ r.1 := by rw [hF₁_rev_card]
      _ ≤ (#F₂ : ℝ) := hF₂_card
      _ ≤ (#(Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) : ℝ) := by
          exact_mod_cast hcard_le
  refine ⟨r, ?_⟩
  have hpart : ∑ x ∈ X, #(Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) ≤
      G.labelledCopyCount (cycleGraph s) := by
    have hdisj : (X : Set (Fin n)).PairwiseDisjoint
        fun x ↦ Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x := by
      intro x₁ _ x₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro φ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj, labelledCopyCount]
    have hle : #(X.biUnion fun x ↦ Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) ≤
        Fintype.card ((cycleGraph s).Copy G) := Finset.card_le_univ _
    convert hle
  have hpartR : ∑ x ∈ X, (#(Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) : ℝ) ≤
      (G.labelledCopyCount (cycleGraph s) : ℝ) := by exact_mod_cast hpart
  have hδ2 : δ / 2 = ε' / (8 * (r.1 : ℝ) + 4) := by dsimp [δ]; rw [div_div]; ring
  calc
    (ε' ^ 2 / 2) * (ε' / (8 * (r.1 : ℝ) + 4)) ^ (2 * r.1) * (n : ℝ) ^ (2 * r.1 + 3)
      = (ε' * (n : ℝ)) * ((ε' / 2) * (n : ℝ) ^ 2 * ((δ / 2) * (n : ℝ)) ^ (2 * r.1)) := by
        rw [hδ2, mul_pow, pow_add]
        ring
    _ ≤ (#X : ℝ) * ((ε' / 2) * (n : ℝ) ^ 2 * ((δ / 2) * (n : ℝ)) ^ (2 * r.1)) :=
        mul_le_mul_of_nonneg_right hX_card (by positivity)
    _ = ∑ _x ∈ X, ((ε' / 2) * (n : ℝ) ^ 2 * ((δ / 2) * (n : ℝ)) ^ (2 * r.1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ X, (#(Finset.univ.filter fun φ : (cycleGraph s).Copy G ↦ φ 0 = x) : ℝ) :=
        Finset.sum_le_sum hfor_x
    _ ≤ (G.labelledCopyCount (cycleGraph s) : ℝ) := hpartR

/-! ### 3. Large-`n` Copy Count Assembly and Main Upper Bound -/

private lemma uniform_short_cycle_density {k : ℕ} (hk : 1 ≤ k) {η ε : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (r : Fin k) :
    let c_eps : ℝ := η / (4 * (k : ℝ))
    let c_base : ℝ := c_eps / (8 * (k : ℝ) + 4)
    c_base ^ (2 * k + 2) * ε ^ (2 * k + 2) ≤
      (c_eps * ε) ^ 2 / 2 * ((c_eps * ε) / (8 * (r.1 : ℝ) + 4)) ^ (2 * r.1) := by
  intro c_eps c_base
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_eps_pos : 0 < c_eps := by positivity
  have hc_eps_le1 : c_eps ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hc_base_pos : 0 < c_base := by positivity
  have hc_base_le1 : c_base ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hbase_le : c_base * ε ≤ (c_eps * ε) / (8 * (r.1 : ℝ) + 4) := by
    have hr_le : (r.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt r.2
    have hden : 8 * (r.1 : ℝ) + 4 ≤ 8 * (k : ℝ) + 4 := by linarith
    have heq : c_base * ε = (c_eps * ε) / (8 * (k : ℝ) + 4) := by dsimp [c_base]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hbase_le1 : c_base * ε ≤ 1 := by nlinarith
  have hpow1 : (c_base * ε) ^ (2 * k) ≤ ((c_eps * ε) / (8 * (r.1 : ℝ) + 4)) ^ (2 * r.1) := by
    have h1 : (c_base * ε) ^ (2 * k) ≤ (c_base * ε) ^ (2 * r.1) :=
      pow_le_pow_of_le_one (by positivity) hbase_le1 (by omega)
    have h2 : (c_base * ε) ^ (2 * r.1) ≤ ((c_eps * ε) / (8 * (r.1 : ℝ) + 4)) ^ (2 * r.1) :=
      pow_le_pow_left₀ (by positivity) hbase_le (2 * r.1)
    exact h1.trans h2
  have hpow2 : (c_base * ε) ^ 2 ≤ (c_eps * ε) ^ 2 / 2 := by
    have hsq : (2 : ℝ) ≤ (8 * (k : ℝ) + 4) ^ 2 := by nlinarith
    have hrew : (c_base * ε) ^ 2 = (c_eps * ε) ^ 2 / (8 * (k : ℝ) + 4) ^ 2 := by
      dsimp [c_base]; rw [div_mul_eq_mul_div, div_pow]
    rw [hrew]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hsq
  have hsplit : c_base ^ (2 * k + 2) * ε ^ (2 * k + 2) =
      (c_base * ε) ^ 2 * (c_base * ε) ^ (2 * k) := by
    rw [← mul_pow, ← pow_add, show 2 + 2 * k = 2 * k + 2 by omega]
  rw [hsplit]
  exact mul_le_mul hpow2 hpow1 (by positivity) (by positivity)

private lemma copyCount_cycleGraph_ge_of_large_n {n k m : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {η ε : ℝ} (hη : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdeg : (1 / (2 * (k : ℝ) + 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ))
    (hm : ε * (n : ℝ) ^ 2 ≤ (m : ℝ))
    (f : Fin m → (cycleGraph (2 * k + 1)).Copy G)
    (hf : Pairwise fun i j ↦ Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j)))
    {C₀ : ℝ}
    (hC1 : 2 * (2 * (k : ℝ) + 1) / η ≤ C₀)
    (hC2 : 4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / η ≤ C₀)
    (hC3 : 4 * (k : ℝ) * (2 ^ (k + 1) * (k.factorial : ℝ)) /
      (((η / (4 * (k : ℝ)) / (8 * (k : ℝ) + 4)) ^ (2 * k + 2)) / 2) ^ k ≤ C₀)
    (hn_big : C₀ / ε ^ ((2 * k + 2) * k) ≤ (n : ℝ)) :
    let c_d : ℝ := (η / (4 * (k : ℝ)) / (8 * (k : ℝ) + 4)) ^ (2 * k + 2)
    let C_k : ℝ := 2 ^ (k + 1) * (k.factorial : ℝ)
    let ℓ := 2 * k + 1
    (((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))) *
        ε ^ ((2 * k + 2) * (k ^ 2 + 1)) * (n : ℝ) ^ ℓ ≤
      (G.copyCount (cycleGraph ℓ) : ℝ) := by
  intro c_d C_k ℓ
  let B := (2 * k + 2) * k
  let E_fin := (2 * k + 2) * (k ^ 2 + 1)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_pos : 1 ≤ B := Nat.mul_pos (by omega) hk
  have hc_d_pos : 0 < c_d := by positivity
  have hc_d_le1 : c_d ≤ 1 := by
    have h1 : η / (4 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : η / (4 * (k : ℝ)) / (8 * (k : ℝ) + 4) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    exact pow_le_one₀ (by positivity) h2
  have hC_k_ge1 : 1 ≤ C_k := by
    have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    dsimp [C_k]; nlinarith
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) hC1
  have hεB_le1 : ε ^ B ≤ 1 := pow_le_one₀ hε0.le hε1
  have hC₀_le : C₀ ≤ C₀ / ε ^ B := le_div_self hC₀_pos.le (by positivity) hεB_le1
  have hn1 : 2 * (2 * (k : ℝ) + 1) / η ≤ (n : ℝ) := hC1.trans (hC₀_le.trans hn_big)
  have hn2 : 4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / (η * ε) ≤ (n : ℝ) := by
    have hεB_le_ε : ε ^ B ≤ ε := by
      simpa using pow_le_pow_of_le_one hε0.le hε1 hB_pos
    calc
      4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / (η * ε)
        = (4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / η) / ε := by rw [div_div]
      _ ≤ C₀ / ε := div_le_div_of_nonneg_right hC2 hε0.le
      _ ≤ C₀ / ε ^ B := div_le_div_of_nonneg_left hC₀_pos.le (by positivity) hεB_le_ε
      _ ≤ (n : ℝ) := hn_big
  obtain ⟨r, hr_cnt⟩ := labelledCopyCount_short_odd_cycle_ge hk G hη hε0 hdeg hm f hf hn1 hn2
  let δ_uni : ℝ := c_d * ε ^ (2 * k + 2)
  have hδ_uni_pos : 0 < δ_uni := by positivity
  have hδ_uni_le1 : δ_uni ≤ 1 := by
    have h1 : ε ^ (2 * k + 2) ≤ 1 := pow_le_one₀ hε0.le hε1
    nlinarith
  have hcnt_uni : δ_uni * (n : ℝ) ^ (2 * r.1 + 3) ≤
      (G.labelledCopyCount (cycleGraph (2 * r.1 + 3)) : ℝ) := by
    have hle := uniform_short_cycle_density hk hη hη1 hε0 hε1 r
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hr_cnt
  let t := k - 1 - r.1
  have hst : (2 * r.1 + 3) + 2 * t = ℓ := by dsimp [t, ℓ]; omega
  have hq_le_k : t + 1 ≤ k := by dsimp [t]; omega
  have hCq_le : 2 ^ (t + 2) * ((t + 1).factorial : ℝ) ≤ C_k := by
    have h1 : (2 : ℝ) ^ (t + 2) ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((t + 1).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hq_le_k
    dsimp [C_k]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hδ_pow_k : (δ_uni / 2) ^ k = (c_d / 2) ^ k * ε ^ B := by
    dsimp [δ_uni, B]
    rw [mul_div_right_comm, mul_pow, ← pow_mul]
  have hδ_pow_le : (δ_uni / 2) ^ k ≤ (δ_uni / 2) ^ (t + 1) :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hq_le_k
  have hn_lift2 : 4 * ((t + 1 : ℕ) : ℝ) * (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ≤
      (δ_uni / 2) ^ (t + 1) * (n : ℝ) := by
    have h1 : 4 * (k : ℝ) * C_k ≤ (δ_uni / 2) ^ k * (n : ℝ) := by
      have hdiv : 4 * (k : ℝ) * C_k / ((c_d / 2) ^ k * ε ^ B) ≤ (n : ℝ) := by
        calc
          4 * (k : ℝ) * C_k / ((c_d / 2) ^ k * ε ^ B)
            = (4 * (k : ℝ) * C_k / (c_d / 2) ^ k) / ε ^ B := by rw [div_div]
          _ ≤ C₀ / ε ^ B := div_le_div_of_nonneg_right hC3 (by positivity)
          _ ≤ (n : ℝ) := hn_big
      rw [← hδ_pow_k] at hdiv
      have hmul := (div_le_iff₀ (show (0 : ℝ) < (δ_uni / 2) ^ k by positivity)).mp hdiv
      linarith
    have h2 : 4 * ((t + 1 : ℕ) : ℝ) * (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ≤
        4 * (k : ℝ) * C_k := by
      have htR : ((t + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq_le_k
      have h4 : 4 * ((t + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by linarith
      exact mul_le_mul h4 hCq_le (by positivity) (by positivity)
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right hδ_pow_le (Nat.cast_nonneg n)))
  have hn_lift1 : 4 * ((t + 1 : ℕ) : ℝ) ≤ (δ_uni / 2) * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (t + 2) * ((t + 1).factorial : ℝ) := by
      have ha : (1 : ℝ) ≤ 2 ^ (t + 2) := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ ((t + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (t + 1)
      nlinarith
    have h2 : (δ_uni / 2) ^ (t + 1) ≤ δ_uni / 2 := by
      simpa using pow_le_pow_of_le_one (by positivity) (by linarith : δ_uni / 2 ≤ 1)
        (Nat.succ_pos t)
    calc
      4 * ((t + 1 : ℕ) : ℝ) ≤
          4 * ((t + 1 : ℕ) : ℝ) * (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) :=
        le_mul_of_one_le_right (by positivity) h1
      _ ≤ (δ_uni / 2) ^ (t + 1) * (n : ℝ) := hn_lift2
      _ ≤ (δ_uni / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
  have hlift := labelledCopyCount_cycleGraph_lift (by omega : 3 ≤ 2 * r.1 + 3) G
    hδ_uni_pos hcnt_uni hn_lift1 hn_lift2
  rw [hst] at hlift
  have hlab_cop : (G.labelledCopyCount (cycleGraph ℓ) : ℝ) ≤
      (ℓ.factorial : ℝ) * (G.copyCount (cycleGraph ℓ) : ℝ) := by
    have hnat := labelledCopyCount_le_factorial_mul_copyCount G (cycleGraph ℓ)
    rw [Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hcoeff_lb :
      (((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))) *
          ε ^ E_fin * (ℓ.factorial : ℝ) ≤
        (δ_uni / 2) ^ ((t + 1) ^ 2 + 1) / (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2) := by
    have hpow_num : (δ_uni / 2) ^ (k ^ 2 + 1) ≤ (δ_uni / 2) ^ ((t + 1) ^ 2 + 1) :=
      pow_le_pow_of_le_one (by positivity) (by linarith)
        (Nat.add_le_add_right (Nat.pow_le_pow_left hq_le_k 2) 1)
    have hpow_den : (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2) ≤ C_k ^ (k + 1) := by
      calc
        (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2) ≤ C_k ^ (t + 2) :=
          pow_le_pow_left₀ (by positivity) hCq_le (t + 2)
        _ ≤ C_k ^ (k + 1) := pow_le_pow_right₀ hC_k_ge1 (by omega)
    have hrew :
        (((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))) *
            ε ^ E_fin * (ℓ.factorial : ℝ) =
          (δ_uni / 2) ^ (k ^ 2 + 1) / C_k ^ (k + 1) := by
      have hfac_ne : (ℓ.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos ℓ).ne'
      have hnum : (δ_uni / 2) ^ (k ^ 2 + 1) = (c_d / 2) ^ (k ^ 2 + 1) * ε ^ E_fin := by
        dsimp [δ_uni, E_fin]
        rw [mul_div_right_comm, mul_pow, ← pow_mul]
      rw [hnum]
      field_simp [hfac_ne]
    rw [hrew]
    calc
      (δ_uni / 2) ^ (k ^ 2 + 1) / C_k ^ (k + 1)
        ≤ (δ_uni / 2) ^ ((t + 1) ^ 2 + 1) / C_k ^ (k + 1) :=
          div_le_div_of_nonneg_right hpow_num (by positivity)
      _ ≤ (δ_uni / 2) ^ ((t + 1) ^ 2 + 1) /
            (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_den
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hfinal :
      (ℓ.factorial : ℝ) *
          ((((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))) *
            ε ^ E_fin * (n : ℝ) ^ ℓ) ≤
        (ℓ.factorial : ℝ) * (G.copyCount (cycleGraph ℓ) : ℝ) := by
    calc
      (ℓ.factorial : ℝ) *
          ((((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))) *
            ε ^ E_fin * (n : ℝ) ^ ℓ)
        = ((((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))) *
            ε ^ E_fin * (ℓ.factorial : ℝ)) * (n : ℝ) ^ ℓ := by ring
      _ ≤ ((δ_uni / 2) ^ ((t + 1) ^ 2 + 1) /
            (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2)) * (n : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_right hcoeff_lb (by positivity)
      _ ≤ (G.labelledCopyCount (cycleGraph ℓ) : ℝ) := hlift
      _ ≤ (ℓ.factorial : ℝ) * (G.copyCount (cycleGraph ℓ) : ℝ) := hlab_cop
  exact le_of_mul_le_mul_left hfinal hfac_pos

/-- **Peeling and blow-up supersaturation upper bound for odd cycles**: for every integer `k ≥ 1`
and every real `γ > 1 / (2k + 1)`, the minimum-degree proportion `γ` is polynomial-removal
admissible for `cycleGraph (2 * k + 1)`. -/
theorem isPolyRemovalAdmissible_cycleGraph_of_gt {k : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    (hγ : 1 / (2 * (k : ℝ) + 1) < γ) :
    (cycleGraph (2 * k + 1)).IsPolyRemovalAdmissible γ := by
  classical
  have : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
  by_cases hγ1 : 1 ≤ γ
  · exact (cycleGraph (2 * k + 1)).isPolyRemovalAdmissible_one.mono hγ1
  have hγ_lt1 : γ < 1 := lt_of_not_ge hγ1
  let ℓ := 2 * k + 1
  have hℓ3 : 3 ≤ ℓ := by omega
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let η : ℝ := γ - 1 / (2 * (k : ℝ) + 1)
  have hη_pos : 0 < η := sub_pos.mpr hγ
  have hη_lt1 : η < 1 := by
    have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ) + 1) := by positivity
    linarith
  have hγ_nonneg : 0 ≤ γ := le_of_lt (lt_trans (by positivity) hγ)
  let c_d : ℝ := (η / (4 * (k : ℝ)) / (8 * (k : ℝ) + 4)) ^ (2 * k + 2)
  have hc_d_pos : 0 < c_d := by positivity
  have hc_d_le1 : c_d ≤ 1 := by
    have h1 : η / (4 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : η / (4 * (k : ℝ)) / (8 * (k : ℝ) + 4) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    exact pow_le_one₀ (by positivity) h2
  let C_k : ℝ := 2 ^ (k + 1) * (k.factorial : ℝ)
  have hC_k_ge1 : 1 ≤ C_k := by
    have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    dsimp [C_k]; nlinarith
  let E_fin : ℕ := (2 * k + 2) * (k ^ 2 + 1)
  have hE_fin_pos : 1 ≤ E_fin := Nat.mul_pos (by omega) (by positivity)
  let c_fin : ℝ := ((c_d / 2) ^ (k ^ 2 + 1)) / (C_k ^ (k + 1) * (ℓ.factorial : ℝ))
  have hc_fin_pos : 0 < c_fin := by
    have : 0 < ℓ.factorial := Nat.factorial_pos ℓ
    positivity
  have hc_fin_le1 : c_fin ≤ 1 := by
    have hnum : (c_d / 2) ^ (k ^ 2 + 1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have hden : 1 ≤ C_k ^ (k + 1) * (ℓ.factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ C_k ^ (k + 1) := one_le_pow₀ hC_k_ge1
      have h2 : (1 : ℝ) ≤ (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      nlinarith
    exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
  let B : ℕ := (2 * k + 2) * k
  let C₀ : ℝ := max (2 * (2 * (k : ℝ) + 1) / η)
    (max (4 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ)) / η)
      (4 * (k : ℝ) * C_k / (c_d / 2) ^ k))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let μ : ℝ :=
    min c_fin (min (1 / (E_fin : ℝ)) (min (1 / (C₀ ^ ℓ + 1)) (1 / ((B * ℓ : ℕ) + 1 : ℝ))))
  have hμ_pos : 0 < μ := by
    have hEpos : (0 : ℝ) < (E_fin : ℝ) := by exact_mod_cast hE_fin_pos
    have hBl : (0 : ℝ) < ((B * ℓ : ℕ) + 1 : ℝ) := by positivity
    exact lt_min hc_fin_pos (lt_min (div_pos zero_lt_one hEpos)
      (lt_min (div_pos zero_lt_one (by positivity)) (div_pos zero_lt_one hBl)))
  have hμ_le_cfin : μ ≤ c_fin := min_le_left _ _
  have hμ_le1 : μ ≤ 1 := hμ_le_cfin.trans hc_fin_le1
  have hE_le_inv : (E_fin : ℝ) ≤ 1 / μ := by
    have hEpos : (0 : ℝ) < (E_fin : ℝ) := by exact_mod_cast hE_fin_pos
    have h1 : μ ≤ 1 / (E_fin : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hμ_pos]
    have h2 := (le_div_iff₀ hEpos).mp h1
    linarith
  have hC₀_bound : μ * C₀ ^ ℓ ≤ 1 := by
    have h1 : μ ≤ 1 / (C₀ ^ ℓ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (show (0 : ℝ) < C₀ ^ ℓ + 1 by positivity)).mp h1
    linarith [show (0 : ℝ) ≤ μ by positivity]
  have hBl_le_inv : ((B * ℓ : ℕ) : ℝ) ≤ 1 / μ := by
    have h1 : μ ≤ 1 / ((B * ℓ : ℕ) + 1 : ℝ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hμ_pos]
    have h2 := (le_div_iff₀ (show (0 : ℝ) < ((B * ℓ : ℕ) + 1 : ℝ) by positivity)).mp h1
    linarith [show (0 : ℝ) ≤ μ by positivity]
  refine ⟨hγ_nonneg, μ, hμ_pos, fun ε hε0 hε1 ↦ ?_⟩
  have hεr_le1 : ε ^ (1 / μ) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by positivity)
  have hμε_le1 : μ * ε ^ (1 / μ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hμ_le1 (show (0 : ℝ) ≤ ε ^ (1 / μ) by positivity)
    linarith
  refine IsRemovalDelta.le_removalDelta ⟨by positivity, hμε_le1, fun n G _ hdeg ⟨m, hm, f, hf⟩ ↦ ?_⟩
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn_nat_pos
  · simp
  by_cases hn_big : C₀ / ε ^ B ≤ (n : ℝ)
  · have hdeg' : (1 / (2 * (k : ℝ) + 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) := by
      dsimp [η]; linarith
    have hbig := copyCount_cycleGraph_ge_of_large_n hk G hη_pos hη_lt1 hε0 hε1 hdeg' hm f hf
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hn_big
    have hμ_le_fin : μ * ε ^ (1 / μ) ≤ c_fin * ε ^ E_fin := by
      have hrpow : ε ^ (1 / μ) ≤ ε ^ E_fin := by
        rw [← Real.rpow_natCast ε E_fin]
        exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hE_le_inv
      exact mul_le_mul hμ_le_cfin hrpow (by positivity) hc_fin_pos.le
    exact (mul_le_mul_of_nonneg_right hμ_le_fin (by positivity)).trans hbig
  · have hn_lt : (n : ℝ) < C₀ / ε ^ B := lt_of_not_ge hn_big
    have hm_pos : 1 ≤ m := by
      have hpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
      exact Nat.cast_pos.mp hpos
    have hH_edge : (cycleGraph ℓ).edgeSet.Nonempty := by
      refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      rw [mem_edgeSet, cycleGraph_adj_iff_consec hℓ3]
      left; rfl
    have hcop_ge1 : (1 : ℝ) ≤ (G.copyCount (cycleGraph ℓ) : ℝ) := by
      have hpack : (cycleGraph ℓ).HasEdgeDisjointCopies G m := ⟨f, hf⟩
      exact_mod_cast hm_pos.trans (hpack.le_copyCount hH_edge)
    have hpow_le : (n : ℝ) ^ ℓ ≤ C₀ ^ ℓ / ε ^ (B * ℓ) := by
      have h1 : (n : ℝ) ^ ℓ ≤ (C₀ / ε ^ B) ^ ℓ :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt.le ℓ
      rwa [div_pow, ← pow_mul] at h1
    have hε_cancel : ε ^ (1 / μ) / ε ^ (B * ℓ) ≤ 1 := by
      rw [div_le_one (by positivity), ← Real.rpow_natCast ε (B * ℓ)]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hBl_le_inv
    calc
      μ * ε ^ (1 / μ) * (n : ℝ) ^ ℓ
        ≤ μ * ε ^ (1 / μ) * (C₀ ^ ℓ / ε ^ (B * ℓ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (μ * C₀ ^ ℓ) * (ε ^ (1 / μ) / ε ^ (B * ℓ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hC₀_bound hε_cancel (by positivity) zero_le_one
      _ = 1 := mul_one 1
      _ ≤ (G.copyCount (cycleGraph ℓ) : ℝ) := hcop_ge1

/-- **Odd-cycle polynomial removal threshold upper bound**: for every integer `k ≥ 1`,
`(cycleGraph (2 * k + 1)).polyRemovalThreshold ≤ 1 / (2k + 1)`. -/
theorem polyRemovalThreshold_cycleGraph_le {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).polyRemovalThreshold ≤ 1 / (2 * (k : ℝ) + 1) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  exact csInf_le (cycleGraph (2 * k + 1)).bddBelow_isPolyRemovalAdmissible
    (isPolyRemovalAdmissible_cycleGraph_of_gt hk (by linarith))

/-- **Gishboliner–Jin–Sudakov polynomial removal threshold of odd cycles** (proved unconditionally
under standard Lean axioms): for every integer `k ≥ 1`,
`(cycleGraph (2 * k + 1)).polyRemovalThreshold = 1 / (2k + 1)`. -/
theorem polyRemovalThreshold_cycleGraph_eq {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).polyRemovalThreshold = 1 / (2 * (k : ℝ) + 1) :=
  le_antisymm (polyRemovalThreshold_cycleGraph_le hk) (le_polyRemovalThreshold_cycleGraph hk)

end UpperBound

end SimpleGraph
end PaperLib
