module

public import PaperLib.Combinatorics.Ramsey.RandomBlowupRamsey.Basic
public import PaperLib.Combinatorics.Ramsey.RandomBlowupRamsey.NeighborhoodSplit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-!
# Random Graph Copies, Cycle–Clique Blowup Pipelines, and Geometric-Scale Interpolation

This module completes the off-diagonal cycle–clique Ramsey lower-bound pipeline by combining
uniform graph blowups (`PaperLib.SimpleGraph.uniformBlowup`) and Mubayi–Verstraëte bipartite
neighborhood-split graphs (`PaperLib.SimpleGraph.neighborhoodSplitGraph`) with Wigderson's
random-copy superposition method and geometric-scale parameter interpolation, all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Odd-cycle exclusion in uniform blowups of neighborhood splits:** when `(4 * ℓ + 2 : ℕ∞) <
   G.egirth`, every uniform blowup `uniformBlowup (neighborhoodSplitGraph G c) r` excludes
   `SimpleGraph.cycleGraph (2 * j + 1)` for all `1 ≤ j ≤ ℓ`.
2. **Wigderson's random-copy multicolor Ramsey lower bound:** if `F'` on finite `V` has at most
   `B_ind` independent `m`-sets and `(Fintype.card V).choose m * B_ind ^ k <
   (Fintype.card V).choose m ^ k` (`1 ≤ k`), superimposing `k` isomorphic copies of `F'` eliminates
   all complementary `m`-cliques, giving `Fintype.card V < multicolorGraphCliqueRamsey H k m`
   whenever `¬ (H ⊑ F')`.
3. **Combined Mubayi–Verstraëte–Wigderson cycle–clique lower bound:** exact `ℕ` and real-ratio
   lower bounds `Fintype.card B * r < R_k(C_{2ℓ + 1}; K_m)` from bipartite neighborhood splits.
4. **Geometric-scale high-girth bipartite interpolation:** given finite graphs `G_e` on `A_e ⊕ B_e`
   at scale `q_e = q₀ * B ^ e` with `(4 * ℓ + 2 : ℕ∞) < G_e.egirth`, `|A_e| ≤ C_A * q_e ^ (a + 1)`,
   `q_e ^ b ≤ |B_e| ≤ C_B * q_e ^ b` (`1 ≤ a < b`), and minimum `A_e`-degree `q_e + 1` on `B_e`,
   interpolating across `e` gives `R_k(C_{2ℓ + 1}; K_m) = Ω((m / log m) ^ (((b - a) * k) / a + 1))`.

## Main results

All main results live in `PaperLib.SimpleGraph`:

- `not_cycleGraph_isContained_uniformBlowup_neighborhoodSplitGraph_of_lt_egirth` and
  `not_cycleGraph_two_mul_add_one_isContained_uniformBlowup_neighborhoodSplitGraph`: odd-cycle
  (`SimpleGraph.cycleGraph`) exclusion in uniform blowups of `neighborhoodSplitGraph G c`.
- `PaperLib.SimpleGraph.exists_iso_copies_compl_sup_cliqueFree`,
  `PaperLib.SimpleGraph.lt_multicolorGraphCliqueRamsey_of_indepSet_bound`,
  `PaperLib.SimpleGraph.lt_multicolorGraphCliqueRamsey_of_real_indepSet_bound`: Wigderson's
  random-copy superposition lemma and multicolor graph–clique Ramsey lower bounds.
- `PaperLib.SimpleGraph.two_lt_multicolorGraphCliqueRamsey_cycleGraph_three`,
  `PaperLib.SimpleGraph.five_lt_multicolorGraphCliqueRamsey_cycleGraph_three`: concrete standard
  Lean axioms non-vacuity witnesses (`2 < R_k(C_3; K_2)` and sharp `5 < R_k(C_3; K_3)` via
  `SimpleGraph.cycleGraph 5`).
- `PaperLib.SimpleGraph.mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_split`,
  `PaperLib.SimpleGraph.mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_real_split`: combined
  Mubayi–Verstraëte–Wigderson lower bounds on `R_k(C_{2ℓ + 1}; K_m)`.
- `PaperLib.SimpleGraph.exists_div_log_rpow_le_multicolorGraphCliqueRamsey_cycleGraph`,
  `PaperLib.SimpleGraph.isBigO_div_log_rpow_multicolorGraphCliqueRamsey_cycleGraph`: asymptotic
  `Ω((m / log m) ^ (((b - a) * k) / a + 1))` lower bound from geometric-scale bipartite families.

## References

* N. Alon and V. Rödl, *Sharp Bounds For Some Multicolor Ramsey Numbers*, Combinatorica (2005),
  `doi:10.1007/s00493-005-0011-9`.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2008),
  `doi:10.1002/9780470277331`.
* S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley (2000),
  `doi:10.1002/9781118032718`.
* F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *A new series of dense graphs of high girth*,
  Bull. Amer. Math. Soc. (1995), `doi:10.1090/s0273-0979-1995-00569-0`.
* D. Mubayi and J. Verstraëte, *A note on pseudorandom Ramsey graphs*, J. Eur. Math. Soc. (2023),
  `doi:10.4171/jems/1359`.

## Tags

Ramsey number, multicolor Ramsey, random copies, uniform blowup, neighborhood split, cycle-clique
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

/-! ### 1. Odd-Cycle Exclusion in Uniform Blowups of Neighborhood Splits -/

section BlowupNeighborhoodSplit

/-- If `(4 * ℓ + 2 : ℕ∞) < G.egirth` for a simple graph `G` on `A ⊕ B`, then for every cut family
`c : A → B → Bool`, every `r : ℕ`, and every `1 ≤ j ≤ ℓ`, the uniform blowup
`uniformBlowup (neighborhoodSplitGraph G c) r` contains no copy of `cycleGraph (2 * j + 1)`. -/
theorem not_cycleGraph_isContained_uniformBlowup_neighborhoodSplitGraph_of_lt_egirth
    {A B : Type*} {G : SimpleGraph (A ⊕ B)} {j ℓ : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth) (c : A → B → Bool) (r : ℕ) :
    ¬ (cycleGraph (2 * j + 1) ⊑ uniformBlowup (neighborhoodSplitGraph G c) r) :=
  not_cycleGraph_isContained_uniformBlowup_of_eoddGirth_ge hj hjℓ
    (le_eoddGirth_neighborhoodSplitGraph_of_lt_egirth hg c) r

/-- Specialization at `j = ℓ`: if `1 ≤ ℓ` and `(4 * ℓ + 2 : ℕ∞) < G.egirth`, then for every cut
family `c : A → B → Bool` and every `r : ℕ`, `uniformBlowup (neighborhoodSplitGraph G c) r`
contains no copy of `cycleGraph (2 * ℓ + 1)`. -/
theorem not_cycleGraph_two_mul_add_one_isContained_uniformBlowup_neighborhoodSplitGraph
    {A B : Type*} {G : SimpleGraph (A ⊕ B)} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth) (c : A → B → Bool) (r : ℕ) :
    ¬ (cycleGraph (2 * ℓ + 1) ⊑ uniformBlowup (neighborhoodSplitGraph G c) r) :=
  not_cycleGraph_isContained_uniformBlowup_neighborhoodSplitGraph_of_lt_egirth hℓ le_rfl hg c r

end BlowupNeighborhoodSplit

/-! ### 2. Wigderson's Random-Copy Multicolor Ramsey Lower Bound -/

section RandomCopies

private lemma exists_perm_map_eq {V : Type*} [Finite V] {M₁ M₂ : Finset V}
    (hcard : M₁.card = M₂.card) :
    ∃ σ : Equiv.Perm V, M₁.map σ.toEmbedding = M₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e₁ : ↥M₁ ≃ ↥M₂ := Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : ↥(M₁ᶜ : Finset V) ≃ ↥(M₂ᶜ : Finset V) := Fintype.equivOfCardEq (by simp [hcard])
  let σ : Equiv.Perm V :=
    { toFun := fun x ↦ if hx : x ∈ M₁ then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦
        if hy : y ∈ M₂ then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ M₁
        · simp [hx, (e₁ ⟨x, hx⟩).2]
        · simp [hx, Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ M₂
        · simp [hy, (e₁.symm ⟨y, hy⟩).2]
        · simp [hy, Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2] }
  refine ⟨σ, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [Finset.card_map, hcard])⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change (if h : x ∈ M₁ then (e₁ ⟨x, h⟩).1 else _) ∈ M₂
  simp only [hx, ↓reduceDIte]
  exact (e₁ ⟨x, hx⟩).2

private lemma card_perm_fiber_eq {V : Type*} [Fintype V] [DecidableEq V] {M₀ M S : Finset V}
    (hM : M.card = M₀.card) (hS : S.card = M₀.card) :
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun π ↦ M.map π.toEmbedding = S)).card =
      ((Finset.univ : Finset (Equiv.Perm V)).filter (fun π ↦ M₀.map π.toEmbedding = M₀)).card := by
  obtain ⟨α, hα⟩ := exists_perm_map_eq hM
  obtain ⟨β, hβ⟩ := exists_perm_map_eq hS.symm
  let Φ : Equiv.Perm V ≃ Equiv.Perm V :=
    { toFun := fun π ↦ (α.trans π).trans β
      invFun := fun τ ↦ (α.symm.trans τ).trans β.symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp }
  have hcomp_map : ∀ π : Equiv.Perm V,
      M.map (Φ π).toEmbedding =
        ((M.map α.toEmbedding).map π.toEmbedding).map β.toEmbedding := fun _ ↦ by
    rw [Finset.map_map, Finset.map_map]
    rfl
  have hmap :
      ((Finset.univ : Finset (Equiv.Perm V)).filter (fun π ↦ M₀.map π.toEmbedding = M₀)).map
        Φ.toEmbedding =
        (Finset.univ : Finset (Equiv.Perm V)).filter (fun τ ↦ M.map τ.toEmbedding = S) := by
    ext τ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    refine ⟨fun ⟨π, hπ, hEq⟩ ↦ hEq ▸ by rw [hcomp_map, hα, hπ, hβ], fun hτ ↦ ?_⟩
    refine ⟨Φ.symm τ, ?_, Φ.apply_symm_apply τ⟩
    have h := hcomp_map (Φ.symm τ)
    rw [Φ.apply_symm_apply, hτ, hα, ← hβ] at h
    exact Finset.map_inj.mp h.symm
  rw [← hmap, Finset.card_map]

private def comapEquivIso {U V : Type*} (F' : SimpleGraph V) (e : U ≃ V) : F'.comap e ≃g F' where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- **Wigderson's random-copy superposition lemma.** Let `F'` be a simple graph on a finite vertex
type `V`, let `1 ≤ k`, and suppose `F'` has at most `B_ind` independent sets of cardinality `m`
with `(Fintype.card V).choose m * B_ind ^ k < (Fintype.card V).choose m ^ k`. Then there exist `k`
simple graphs `F 0, …, F (k - 1)` on `V`, each graph-isomorphic to `F'`, such that the complement
`(⨆ j, F j)ᶜ` is `m`-clique-free. -/
theorem exists_iso_copies_compl_sup_cliqueFree {V : Type*} [Fintype V] (F' : SimpleGraph V)
    {k m B_ind : ℕ} (hk : 1 ≤ k)
    (hind : {M : Finset V | M.card = m ∧ F'.IsIndepSet (M : Set V)}.ncard ≤ B_ind)
    (hprob : (Fintype.card V).choose m * B_ind ^ k < (Fintype.card V).choose m ^ k) :
    ∃ F : Fin k → SimpleGraph V,
      (∀ j : Fin k, Nonempty (F j ≃g F')) ∧ (⨆ j : Fin k, F j)ᶜ.CliqueFree m := by
  classical
  have hchoose_pos : 0 < (Fintype.card V).choose m := by
    by_contra hle
    rw [Nat.le_zero.mp (not_lt.mp hle), zero_mul, zero_pow (by omega)] at hprob
    exact lt_irrefl 0 hprob
  let P_m : Finset (Finset V) := Finset.powersetCard m Finset.univ
  have hPm_card : P_m.card = (Fintype.card V).choose m := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  obtain ⟨M₀, hM₀⟩ := Finset.card_pos.mp (hPm_card ▸ hchoose_pos)
  have hM₀_card : M₀.card = m := (Finset.mem_powersetCard.mp hM₀).2
  let fiber (M S : Finset V) : Finset (Equiv.Perm V) :=
    Finset.univ.filter fun π ↦ M.map π.toEmbedding = S
  let c_fib : ℕ := (fiber M₀ M₀).card
  have hfib_eq : ∀ {M S : Finset V}, M ∈ P_m → S ∈ P_m → (fiber M S).card = c_fib :=
    fun hM hS ↦ card_perm_fiber_eq
      ((Finset.mem_powersetCard.mp hM).2.trans hM₀_card.symm)
      ((Finset.mem_powersetCard.mp hS).2.trans hM₀_card.symm)
  have hperm_card : (Fintype.card V).choose m * c_fib = Fintype.card (Equiv.Perm V) := by
    have hpart : (Finset.univ : Finset (Equiv.Perm V)).card = ∑ S ∈ P_m, (fiber M₀ S).card := by
      refine Finset.card_eq_sum_card_fiberwise fun π _ ↦ ?_
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hM₀_card]⟩
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl (fun _ hS ↦ hfib_eq hM₀ hS), Finset.sum_const, hPm_card,
      smul_eq_mul]
  have hcfib_pos : 0 < c_fib := by
    by_contra hle
    rw [Nat.le_zero.mp (not_lt.mp hle), mul_zero] at hperm_card
    exact (ne_of_gt (Fintype.card_pos (α := Equiv.Perm V))) hperm_card.symm
  let I_m : Finset (Finset V) := P_m.filter fun S ↦ F'.IsIndepSet (S : Set V)
  have hIm_le : I_m.card ≤ B_ind := by
    have hcoe : (I_m : Set (Finset V)) =
        {M : Finset V | M.card = m ∧ F'.IsIndepSet (M : Set V)} := by
      ext M
      simp [I_m, P_m, Finset.mem_powersetCard]
    rw [← Set.ncard_coe_finset, hcoe]
    exact hind
  let bad₁ (M : Finset V) : Finset (Equiv.Perm V) :=
    Finset.univ.filter fun π ↦ (F'.comap π).IsIndepSet (M : Set V)
  have hbad₁_le : ∀ M ∈ P_m, (bad₁ M).card ≤ B_ind * c_fib := by
    intro M hM
    have hM_card : M.card = m := (Finset.mem_powersetCard.mp hM).2
    have hsub : bad₁ M ⊆ I_m.biUnion (fiber M) := fun π hπ ↦ by
      have hπ_ind : (F'.comap π).IsIndepSet (M : Set V) := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_biUnion.mpr ⟨M.map π.toEmbedding, ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, hM_card]⟩, fun u hu v hv huv hadj ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hπ_ind hx hy (fun hxy ↦ huv (congrArg π hxy)) hadj
    calc (bad₁ M).card
        ≤ ∑ S ∈ I_m, (fiber M S).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _S ∈ I_m, c_fib :=
          Finset.sum_congr rfl fun _ hS ↦ hfib_eq hM (Finset.mem_filter.mp hS).1
      _ ≤ B_ind * c_fib := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right c_fib hIm_le
  let Ω := Fin k → Equiv.Perm V
  let badTuple (M : Finset V) : Finset Ω := Fintype.piFinset fun _ : Fin k ↦ bad₁ M
  have hall_lt : (P_m.biUnion badTuple).card < (Finset.univ : Finset Ω).card := by
    calc (P_m.biUnion badTuple).card
        ≤ ∑ M ∈ P_m, (badTuple M).card := Finset.card_biUnion_le
      _ ≤ ∑ _M ∈ P_m, (B_ind * c_fib) ^ k := Finset.sum_le_sum fun M hM ↦ by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.pow_le_pow_left (hbad₁_le M hM) k
      _ = ((Fintype.card V).choose m * B_ind ^ k) * c_fib ^ k := by
          rw [Finset.sum_const, hPm_card, smul_eq_mul, mul_pow, Nat.mul_assoc]
      _ < (Fintype.card V).choose m ^ k * c_fib ^ k :=
          Nat.mul_lt_mul_of_pos_right hprob (pow_pos hcfib_pos k)
      _ = (Finset.univ : Finset Ω).card := by
          rw [← mul_pow, hperm_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨σ, -, hσ_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_lt
  refine ⟨fun j ↦ F'.comap (σ j), fun j ↦ ⟨comapEquivIso F' (σ j)⟩, fun M hM ↦ hσ_notMem ?_⟩
  refine Finset.mem_biUnion.mpr
    ⟨M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, hM.card_eq⟩,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x hx y hy hxy hadj ↦ ?_⟩⟩
  have hclq : ((⨆ i : Fin k, F'.comap (σ i))ᶜ).Adj x y := hM.isClique hx hy hxy
  rw [compl_adj] at hclq
  exact hclq.2 (iSup_adj.mpr ⟨j, hadj⟩)

/-- **Wigderson's multicolor Ramsey lower bound.** Let `H` be a simple graph on a finite type `W`,
let `F'` be a simple graph on a finite type `V` with `¬ (H ⊑ F')`, let `1 ≤ k`, and suppose `F'`
has at most `B_ind` independent sets of cardinality `m` with
`(Fintype.card V).choose m * B_ind ^ k < (Fintype.card V).choose m ^ k`. Then
`Fintype.card V < multicolorGraphCliqueRamsey H k m`. -/
theorem lt_multicolorGraphCliqueRamsey_of_indepSet_bound {W V : Type*} [Finite W] [Fintype V]
    {H : SimpleGraph W} {F' : SimpleGraph V} {k m B_ind : ℕ} (hk : 1 ≤ k) (hH : ¬ (H ⊑ F'))
    (hind : {M : Finset V | M.card = m ∧ F'.IsIndepSet (M : Set V)}.ncard ≤ B_ind)
    (hprob : (Fintype.card V).choose m * B_ind ^ k < (Fintype.card V).choose m ^ k) :
    Fintype.card V < multicolorGraphCliqueRamsey H k m := by
  classical
  obtain ⟨F, hF_iso, hF_cf⟩ := exists_iso_copies_compl_sup_cliqueFree F' hk hind hprob
  set N := Fintype.card V
  let eV : V ≃ Fin N := Fintype.equivFin V
  let G : Fin k → SimpleGraph (Fin N) := fun j ↦ (F j).comap eV.symm
  let C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)) := fun e ↦
    if h : ∃ j : Fin k, e.1 ∈ (G j).edgeSet then
      (Fin.find (fun j ↦ e.1 ∈ (G j).edgeSet) h).castSucc
    else Fin.last k
  rw [lt_multicolorGraphCliqueRamsey_iff]
  refine ⟨C, fun i hi ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · have hle : C.labelGraph i.castSucc ≤ G i := fun x y hxy ↦ by
      obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj x y).mp hxy
      change (if h : ∃ j : Fin k, s(x, y) ∈ (G j).edgeSet then
        (Fin.find (fun j ↦ s(x, y) ∈ (G j).edgeSet) h).castSucc else Fin.last k) =
        i.castSucc at hcol
      split_ifs at hcol with hex
      · have hfind : Fin.find (fun j ↦ s(x, y) ∈ (G j).edgeSet) hex = i :=
          Fin.castSucc_inj.mp hcol
        have hmem : s(x, y) ∈ (G i).edgeSet := hfind ▸ Fin.find_spec hex
        simpa using hmem
      · exact False.elim (Fin.castSucc_ne_last i hcol.symm)
    obtain ⟨e_iso⟩ := hF_iso i
    have hGi_iso : G i ≃g F' := (comapEquivIso (F i) eV.symm).trans e_iso
    exact hH ((hi.mono_right hle).trans hGi_iso.isContained)
  · let emb : Fin m ↪ V := ⟨fun a ↦ eV.symm (f a), eV.symm.injective.comp f.injective⟩
    refine hF_cf (Finset.univ.map emb)
      ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
    have hab : a ≠ b := fun hEq ↦ huv (congrArg emb hEq)
    obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj (f a) (f b)).mp (f.toHom.map_adj hab)
    change (if h : ∃ j : Fin k, s(f a, f b) ∈ (G j).edgeSet then
      (Fin.find (fun j ↦ s(f a, f b) ∈ (G j).edgeSet) h).castSucc else Fin.last k) =
      Fin.last k at hcol
    have hnot_ex : ¬ ∃ j : Fin k, s(f a, f b) ∈ (G j).edgeSet := fun hex ↦ by
      simp only [hex, ↓reduceDIte] at hcol
      exact Fin.castSucc_ne_last _ hcol
    rw [compl_adj]
    refine ⟨huv, ?_⟩
    rw [iSup_adj]
    rintro ⟨j, hj⟩
    have hjG : (G j).Adj (f a) (f b) := hj
    exact hnot_ex ⟨j, by simpa using hjG⟩

/-- Real-ratio formulation of `lt_multicolorGraphCliqueRamsey_of_indepSet_bound`: assuming
`m ≤ Fintype.card V` (so `0 < (Fintype.card V).choose m`) and
`((Fintype.card V).choose m : ℝ) * ((B_ind : ℝ) / ((Fintype.card V).choose m : ℝ)) ^ k < 1`, one
has `Fintype.card V < multicolorGraphCliqueRamsey H k m`. -/
theorem lt_multicolorGraphCliqueRamsey_of_real_indepSet_bound {W V : Type*} [Finite W] [Fintype V]
    {H : SimpleGraph W} {F' : SimpleGraph V} {k m B_ind : ℕ} (hk : 1 ≤ k)
    (hm : m ≤ Fintype.card V) (hH : ¬ (H ⊑ F'))
    (hind : {M : Finset V | M.card = m ∧ F'.IsIndepSet (M : Set V)}.ncard ≤ B_ind)
    (hprob : ((Fintype.card V).choose m : ℝ) *
      ((B_ind : ℝ) / ((Fintype.card V).choose m : ℝ)) ^ k < 1) :
    Fintype.card V < multicolorGraphCliqueRamsey H k m := by
  have hpos : 0 < (Fintype.card V).choose m := Nat.choose_pos hm
  have hpow_pos : (0 : ℝ) < ((Fintype.card V).choose m : ℝ) ^ k := by positivity
  rw [div_pow, mul_div_assoc', div_lt_one hpow_pos] at hprob
  exact lt_multicolorGraphCliqueRamsey_of_indepSet_bound hk hH hind (by exact_mod_cast hprob)

/-- Concrete witness (under standard Lean axioms) for Wigderson's bound on
`F' = (⊤ : SimpleGraph (Fin 2))` with `B_ind = 0`: for every `1 ≤ k`,
`2 < multicolorGraphCliqueRamsey (cycleGraph 3) k 2`. -/
theorem two_lt_multicolorGraphCliqueRamsey_cycleGraph_three {k : ℕ} (hk : 1 ≤ k) :
    2 < multicolorGraphCliqueRamsey (cycleGraph 3) k 2 := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [← hcard]
  refine lt_multicolorGraphCliqueRamsey_of_indepSet_bound (F' := (⊤ : SimpleGraph (Fin 2)))
    (B_ind := 0) hk ?_ ?_ ?_
  · rintro ⟨f⟩
    have hle : 3 ≤ 2 := by simpa using Fintype.card_le_of_injective f f.injective
    omega
  · have hemp : {M : Finset (Fin 2) |
        M.card = 2 ∧ (⊤ : SimpleGraph (Fin 2)).IsIndepSet (M : Set (Fin 2))} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hM hInd
      have hEq : M = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ M) (by simp [hM])
      subst hEq
      exact hInd (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide) (by decide)
    simp [hemp]
  · rw [hcard, Nat.choose_self, one_pow, zero_pow (by omega), mul_zero]
    exact Nat.zero_lt_one

/-- Sharp non-complete witness (under standard Lean axioms) on `F' = cycleGraph 5` with
`B_ind = 0`: for every `1 ≤ k`, `5 < multicolorGraphCliqueRamsey (cycleGraph 3) k 3` (tight at
`k = 1`, where `R(C_3, K_3) = 6`). -/
theorem five_lt_multicolorGraphCliqueRamsey_cycleGraph_three {k : ℕ} (hk : 1 ≤ k) :
    5 < multicolorGraphCliqueRamsey (cycleGraph 3) k 3 := by
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  rw [← hcard]
  refine lt_multicolorGraphCliqueRamsey_of_indepSet_bound (F' := cycleGraph 5) (B_ind := 0) hk
    ?_ ?_ ?_
  · intro hc
    have heg := hc.egirth_le
    rw [egirth_cycleGraph_of_three_le (by decide),
      egirth_cycleGraph_of_three_le (by decide)] at heg
    norm_cast at heg
  · have hno3 : ∀ M ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)),
        ¬ (cycleGraph 5).IsNIndepSet 3 M := by decide
    have hemp : {M : Finset (Fin 5) |
        M.card = 3 ∧ (cycleGraph 5).IsIndepSet (M : Set (Fin 5))} = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hM hInd ↦
        hno3 M (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, hM⟩) ⟨hInd, hM⟩
    simp [hemp]
  · rw [zero_pow (by omega), mul_zero]
    exact pow_pos (Nat.choose_pos (by simp)) k

end RandomCopies

/-! ### 3. Combined Mubayi–Verstraëte–Wigderson Cycle–Clique Lower Bound -/

section CombinedPipeline

/-- **Combined Mubayi–Verstraëte–Wigderson cycle–clique Ramsey lower bound (exact `ℕ` form).**
Let `G` be a simple graph on `A ⊕ B` with `A` and `B` finite, `1 ≤ ℓ`, `1 ≤ k`,
`(4 * ℓ + 2 : ℕ∞) < G.egirth`, minimum `A`-degree `d_B` on `B`, `t ≤ Fintype.card B`, and
`(Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)`. If
`(Fintype.card B * r).choose m * ((Fintype.card B).choose t * (t * r).choose m) ^ k <
(Fintype.card B * r).choose m ^ k`, then
`Fintype.card B * r < multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m`. -/
theorem mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_split {A B : Type*}
    [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} {ℓ d_B t k r m : ℕ}
    (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth)
    (hdeg : ∀ b : B, d_B ≤ {a : A | G.Adj (Sum.inl a) (Sum.inr b)}.ncard)
    (ht : t ≤ Fintype.card B)
    (hsplit : (Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B))
    (hprob : (Fintype.card B * r).choose m *
      ((Fintype.card B).choose t * (t * r).choose m) ^ k <
        (Fintype.card B * r).choose m ^ k) :
    Fintype.card B * r < multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m := by
  obtain ⟨c, hc_ind⟩ := exists_neighborhoodSplitGraph_indepSetFree hdeg hsplit
  have hcard : Fintype.card (B × Fin r) = Fintype.card B * r := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hH := not_cycleGraph_two_mul_add_one_isContained_uniformBlowup_neighborhoodSplitGraph
    hℓ hg c r
  have hind := ncard_isIndepSet_uniformBlowup_le (neighborhoodSplitGraph G c) ht hc_ind r m
  rw [← hcard] at hprob ⊢
  exact lt_multicolorGraphCliqueRamsey_of_indepSet_bound hk hH hind hprob

/-- **Combined Mubayi–Verstraëte–Wigderson cycle–clique Ramsey lower bound (real ratio form).**
Under the hypotheses of `mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_split` together with
`1 ≤ Fintype.card B`, `m ≤ Fintype.card B * r`, and the real inequality
`((Fintype.card B * r).choose m : ℝ) * ((Fintype.card B).choose t : ℝ) ^ k *
((t : ℝ) / (Fintype.card B : ℝ)) ^ (k * m) < 1`, one has
`Fintype.card B * r < multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m`. -/
theorem mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_real_split {A B : Type*}
    [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} {ℓ d_B t k r m : ℕ}
    (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) (hB : 1 ≤ Fintype.card B) (hm : m ≤ Fintype.card B * r)
    (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth)
    (hdeg : ∀ b : B, d_B ≤ {a : A | G.Adj (Sum.inl a) (Sum.inr b)}.ncard)
    (ht : t ≤ Fintype.card B)
    (hsplit : (Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B))
    (hprob : ((Fintype.card B * r).choose m : ℝ) * ((Fintype.card B).choose t : ℝ) ^ k *
      ((t : ℝ) / (Fintype.card B : ℝ)) ^ (k * m) < 1) :
    Fintype.card B * r < multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m := by
  set n := Fintype.card B
  have hcm_pos : (0 : ℝ) < ((n * r).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hratio := cast_choose_mul_le_div_pow_mul_choose ht hB r m
  have hprod_le :
      ((n.choose t : ℝ) * ((t * r).choose m : ℝ)) ^ k ≤
        (n.choose t : ℝ) ^ k * ((t : ℝ) / (n : ℝ)) ^ (k * m) * ((n * r).choose m : ℝ) ^ k := by
    calc ((n.choose t : ℝ) * ((t * r).choose m : ℝ)) ^ k
        ≤ ((n.choose t : ℝ) * (((t : ℝ) / (n : ℝ)) ^ m * ((n * r).choose m : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hratio (by positivity)) k
      _ = (n.choose t : ℝ) ^ k * ((t : ℝ) / (n : ℝ)) ^ (k * m) * ((n * r).choose m : ℝ) ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm m k, mul_assoc]
  have hreal_lt :
      ((n * r).choose m : ℝ) * ((n.choose t : ℝ) * ((t * r).choose m : ℝ)) ^ k <
        ((n * r).choose m : ℝ) ^ k := by
    calc ((n * r).choose m : ℝ) * ((n.choose t : ℝ) * ((t * r).choose m : ℝ)) ^ k
        ≤ ((n * r).choose m : ℝ) *
            ((n.choose t : ℝ) ^ k * ((t : ℝ) / (n : ℝ)) ^ (k * m) *
              ((n * r).choose m : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hprod_le hcm_pos.le
      _ = (((n * r).choose m : ℝ) * (n.choose t : ℝ) ^ k * ((t : ℝ) / (n : ℝ)) ^ (k * m)) *
            ((n * r).choose m : ℝ) ^ k := by ring
      _ < 1 * ((n * r).choose m : ℝ) ^ k :=
          mul_lt_mul_of_pos_right hprob (pow_pos hcm_pos k)
      _ = ((n * r).choose m : ℝ) ^ k := one_mul _
  exact mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_split hℓ hk hg hdeg ht hsplit
    (by exact_mod_cast hreal_lt)

end CombinedPipeline

/-! ### 4. Geometric-Scale High-Girth Bipartite Interpolation -/

section GeometricInterpolation

private lemma add_two_le_mul_pow {q₀ B : ℕ} (hq₀ : 2 ≤ q₀) (hB : 2 ≤ B) :
    ∀ e : ℕ, e + 2 ≤ q₀ * B ^ e
  | 0 => by rw [pow_zero, mul_one]; omega
  | e + 1 => by
    calc e + 1 + 2 ≤ (e + 2) * 2 := by omega
      _ ≤ (q₀ * B ^ e) * B := Nat.mul_le_mul (add_two_le_mul_pow hq₀ hB e) hB
      _ = q₀ * B ^ (e + 1) := by rw [pow_succ, Nat.mul_assoc]

private lemma mul_log_lt_self_of_four_mul_sq_le {K x : ℝ} (hK : 0 < K) (hx1 : 1 ≤ x)
    (hxK : 4 * K ^ 2 ≤ x) :
    K * Real.log x < x := by
  have hx_pos : 0 < x := by positivity
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.mul_self_sqrt hx_pos.le]
    rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']
    ring
  have hlog_lt : Real.log (Real.sqrt x) < Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have h2K_le : 2 * K ≤ Real.sqrt x :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2 * K)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  calc K * Real.log x = (2 * K) * Real.log (Real.sqrt x) := by rw [hlog_eq]; ring
    _ < (2 * K) * Real.sqrt x := mul_lt_mul_of_pos_left hlog_lt (by positivity)
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right h2K_le hsqrt_pos.le
    _ = x := Real.mul_self_sqrt hx_pos.le

private lemma nat_pow_lt_two_pow_of_four_mul_sq_le {D q : ℕ} (hD : 1 ≤ D) (hq1 : 1 ≤ q)
    (hqK : 4 * ((D : ℝ) / Real.log 2) ^ 2 ≤ (q : ℝ)) :
    q ^ D < 2 ^ q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hmul := mul_log_lt_self_of_four_mul_sq_le (by positivity) (by exact_mod_cast hq1) hqK
  have hDlog : (D : ℝ) * Real.log (q : ℝ) < (q : ℝ) * Real.log 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog2] at hmul
    linarith
  have hexp := Real.exp_lt_exp.mpr hDlog
  rw [Real.exp_nat_mul, Real.exp_log hq_pos, Real.exp_nat_mul,
    Real.exp_log (by positivity)] at hexp
  exact_mod_cast hexp

private lemma single_scale_split_bound {nA nB a b C_A C_B q : ℕ}
    (hCA : 1 ≤ C_A) (hq1 : 1 ≤ q) (hq_CB : C_B ≤ q)
    (hA : nA ≤ C_A * q ^ (a + 1)) (hB_hi : nB ≤ C_B * q ^ b)
    (hq_split : 4 * ((((b + 1) * (2 * C_A) : ℕ) : ℝ) / Real.log 2) ^ 2 ≤ (q : ℝ)) :
    nB.choose (2 * C_A * q ^ a) ≤ (q ^ ((b + 1) * (2 * C_A))) ^ (q ^ a) ∧
      nB.choose (2 * C_A * q ^ a) * 2 ^ nA < 2 ^ ((2 * C_A * q ^ a) * (q + 1)) := by
  set D : ℕ := (b + 1) * (2 * C_A)
  set t : ℕ := 2 * C_A * q ^ a
  have hD1 : 1 ≤ D := Nat.mul_pos (Nat.succ_pos b) (by omega)
  have hqa_pos : 0 < q ^ a := pow_pos (by omega) a
  have hB_le_pow : nB ≤ q ^ (b + 1) :=
    hB_hi.trans ((Nat.mul_le_mul_right _ hq_CB).trans_eq (pow_succ' q b).symm)
  have hchoose_le : nB.choose t ≤ (q ^ D) ^ (q ^ a) := by
    calc nB.choose t ≤ nB ^ t := Nat.choose_le_pow nB t
      _ ≤ (q ^ (b + 1)) ^ (2 * C_A * q ^ a) := Nat.pow_le_pow_left hB_le_pow t
      _ = (q ^ D) ^ (q ^ a) := by rw [← pow_mul, ← pow_mul]; congr 1; dsimp only [D]; ring
  refine ⟨hchoose_le, ?_⟩
  have hqD_lt : q ^ D < 2 ^ q := nat_pow_lt_two_pow_of_four_mul_sq_le hD1 hq1 hq_split
  have hpow_lt : (q ^ D) ^ (q ^ a) < 2 ^ (q ^ (a + 1)) := by
    calc (q ^ D) ^ (q ^ a) < (2 ^ q) ^ (q ^ a) := Nat.pow_lt_pow_left hqD_lt hqa_pos.ne'
      _ = 2 ^ (q ^ (a + 1)) := by rw [← pow_mul, ← pow_succ']
  have hexp_gap : q ^ (a + 1) + nA ≤ t * (q + 1) := by
    have h1 : 1 * q ^ (a + 1) ≤ C_A * q ^ (a + 1) := Nat.mul_le_mul_right _ hCA
    have h2 : C_A * q ^ (a + 1) + C_A * q ^ (a + 1) ≤ t * (q + 1) := by
      calc C_A * q ^ (a + 1) + C_A * q ^ (a + 1)
          = 2 * C_A * q ^ a * q := by rw [pow_succ]; ring
        _ ≤ 2 * C_A * q ^ a * (q + 1) := Nat.mul_le_mul_left _ (Nat.le_succ q)
    omega
  calc nB.choose t * 2 ^ nA
      ≤ (q ^ D) ^ (q ^ a) * 2 ^ nA := Nat.mul_le_mul_right _ hchoose_le
    _ < 2 ^ (q ^ (a + 1)) * 2 ^ nA := Nat.mul_lt_mul_of_pos_right hpow_lt (by positivity)
    _ = 2 ^ (q ^ (a + 1) + nA) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (t * (q + 1)) := Nat.pow_le_pow_right (by decide) hexp_gap

private lemma single_scale_prob_bound {nB a b C_A C_B k q : ℕ}
    (hab : a < b) (hCA : 1 ≤ C_A) (hCB : 1 ≤ C_B) (hk : 1 ≤ k) (hq1 : 1 ≤ q)
    (hB_lo : q ^ b ≤ nB) (hB_hi : nB ≤ C_B * q ^ b) (ht_le_B : 2 * C_A * q ^ a ≤ nB)
    (hchoose_t_le : nB.choose (2 * C_A * q ^ a) ≤ (q ^ ((b + 1) * (2 * C_A))) ^ (q ^ a))
    (hlog1 : 1 ≤ Real.log (q : ℝ))
    (hq_base : Real.exp 3 * ((C_B : ℝ) * (2 * C_A : ℝ) ^ k) < Real.log (q : ℝ)) :
    let D := (b + 1) * (2 * C_A)
    let r := q ^ ((b - a) * (k - 1))
    let t := 2 * C_A * q ^ a
    let m_e := Nat.ceil (((((D + 1) * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ)))
    ((nB * r).choose m_e : ℝ) * (nB.choose t : ℝ) ^ k *
      ((t : ℝ) / (nB : ℝ)) ^ (k * m_e) < 1 := by
  intro D r t m_e
  set x_m : ℝ := (((D + 1) * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ)
  have hqa_pos : 0 < q ^ a := pow_pos (by omega) a
  have hexp_eq : b + (b - a) * (k - 1) = (b - a) * k + a := by
    have hsub : (b - a) * k = (b - a) * (k - 1) + (b - a) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hMk_ge1 : (1 : ℝ) ≤ (((D + 1) * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos D) hk
  have hm_ge_one : 1 ≤ m_e := by
    have hqa_r : (1 : ℝ) ≤ (q : ℝ) ^ a := by exact_mod_cast hqa_pos
    have hxm1 : (1 : ℝ) ≤ x_m := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ x_m := by dsimp only [x_m]; gcongr
    exact_mod_cast hxm1.trans (Nat.le_ceil x_m)
  set base : ℝ := Real.exp 1 * (nB * r : ℝ) / (m_e : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ k
  have hch_exp :
      ((nB * r).choose m_e : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ (k * m_e) ≤ base ^ m_e := by
    have hexp_b := cast_choose_le_exp_mul_div_pow (nB * r) hm_ge_one
    push_cast at hexp_b
    calc ((nB * r).choose m_e : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ (k * m_e)
        = ((nB * r).choose m_e : ℝ) * (((t : ℝ) / (nB : ℝ)) ^ k) ^ m_e := by
            rw [← pow_mul, Nat.mul_comm k m_e]
      _ ≤ (Real.exp 1 * ((nB : ℝ) * (r : ℝ)) / (m_e : ℝ)) ^ m_e *
            (((t : ℝ) / (nB : ℝ)) ^ k) ^ m_e :=
          mul_le_mul_of_nonneg_right hexp_b (by positivity)
      _ = base ^ m_e := by dsimp only [base]; rw [← mul_pow]
  have hprod_cancel :
      (nB : ℝ) * (r : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ k ≤
        ((C_B : ℝ) * (2 * C_A : ℝ) ^ k) * (q : ℝ) ^ a := by
    have htB_le : (t : ℝ) / (nB : ℝ) ≤ (2 * C_A : ℝ) * (q : ℝ) ^ a / (q : ℝ) ^ b := by
      have ht_eq : (t : ℝ) = (2 * C_A : ℝ) * (q : ℝ) ^ a := by dsimp only [t]; push_cast; ring
      rw [ht_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hB_lo)
    have hpow_k : ((t : ℝ) / (nB : ℝ)) ^ k ≤
        (2 * C_A : ℝ) ^ k * (q : ℝ) ^ (a * k) / (q : ℝ) ^ (b * k) :=
      (pow_le_pow_left₀ (by positivity) htB_le k).trans_eq
        (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul])
    have hbk : b * k = (b - a) * k + a * k := by rw [← Nat.add_mul, Nat.sub_add_cancel hab.le]
    have hBr_hi : nB * r ≤ C_B * q ^ ((b - a) * k + a) :=
      (Nat.mul_le_mul_right r hB_hi).trans_eq (by rw [Nat.mul_assoc, ← pow_add, hexp_eq])
    have hBr_r : (nB : ℝ) * (r : ℝ) ≤ (C_B : ℝ) * ((q : ℝ) ^ ((b - a) * k) * (q : ℝ) ^ a) := by
      have h1 : ((nB * r : ℕ) : ℝ) ≤ ((C_B * q ^ ((b - a) * k + a) : ℕ) : ℝ) := by
        exact_mod_cast hBr_hi
      simpa [pow_add] using h1
    have hden_ne : (q : ℝ) ^ (b * k) ≠ 0 := by positivity
    calc (nB : ℝ) * (r : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ k
        ≤ ((C_B : ℝ) * ((q : ℝ) ^ ((b - a) * k) * (q : ℝ) ^ a)) *
            ((2 * C_A : ℝ) ^ k * (q : ℝ) ^ (a * k) / (q : ℝ) ^ (b * k)) :=
          mul_le_mul hBr_r hpow_k (by positivity) (by positivity)
      _ = ((C_B : ℝ) * (2 * C_A : ℝ) ^ k) * (q : ℝ) ^ a *
            (((q : ℝ) ^ ((b - a) * k) * (q : ℝ) ^ (a * k)) / (q : ℝ) ^ (b * k)) := by ring
      _ = ((C_B : ℝ) * (2 * C_A : ℝ) ^ k) * (q : ℝ) ^ a := by
          rw [hbk, pow_add, div_self (by rw [← pow_add, ← hbk]; exact hden_ne), mul_one]
  have hbase_lt : base < Real.exp (-2) := by
    set C_num : ℝ := (C_B : ℝ) * (2 * C_A : ℝ) ^ k
    have hC_pos : 0 < C_num := by
      have : (0 : ℝ) < (C_B : ℝ) := by positivity
      have : (0 : ℝ) < (2 * C_A : ℝ) := by positivity
      positivity
    have hm_ge_qlog : (q : ℝ) ^ a * Real.log (q : ℝ) ≤ (m_e : ℝ) := by
      calc (q : ℝ) ^ a * Real.log (q : ℝ) = 1 * (q : ℝ) ^ a * Real.log (q : ℝ) := by ring
        _ ≤ x_m := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMk_ge1 (by positivity)) (by positivity)
        _ ≤ (m_e : ℝ) := Nat.le_ceil x_m
    calc base = Real.exp 1 * ((nB : ℝ) * (r : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ k) / (m_e : ℝ) := by
            dsimp only [base]; ring
      _ ≤ Real.exp 1 * (C_num * (q : ℝ) ^ a) / ((q : ℝ) ^ a * Real.log (q : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hprod_cancel (by positivity))
            (by positivity) hm_ge_qlog
      _ = (Real.exp 1 * C_num * (q : ℝ) ^ a) / (Real.log (q : ℝ) * (q : ℝ) ^ a) := by ring
      _ = Real.exp 1 * C_num / Real.log (q : ℝ) := mul_div_mul_right _ _ (by positivity)
      _ < Real.exp 1 * C_num / (Real.exp 3 * C_num) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hq_base
      _ = Real.exp 1 / Real.exp 3 := mul_div_mul_right _ _ hC_pos.ne'
      _ = Real.exp (-2) := by rw [← Real.exp_sub]; norm_num
  have hpow_m_lt : base ^ m_e < Real.exp (-2 * (m_e : ℝ)) :=
    (pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  have hcht_exp :
      (nB.choose t : ℝ) ^ k ≤ Real.exp (((D * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ)) := by
    have hnat_pow : (nB.choose t) ^ k ≤ q ^ (D * k * q ^ a) :=
      (Nat.pow_le_pow_left hchoose_t_le k).trans_eq (by rw [← pow_mul, ← pow_mul]; congr 1; ring)
    have hcast : (nB.choose t : ℝ) ^ k ≤ (q : ℝ) ^ (D * k * q ^ a) := by exact_mod_cast hnat_pow
    refine hcast.trans_eq ?_
    conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < (q : ℝ))]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcht_pos : (0 : ℝ) < (nB.choose t : ℝ) ^ k := by
    have := Nat.choose_pos ht_le_B
    positivity
  have hexp_neg : -2 * (m_e : ℝ) + ((D * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ) ≤ 0 := by
    have hm_ge : x_m ≤ (m_e : ℝ) := Nat.le_ceil x_m
    have hDk_le : ((D * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ) ≤ x_m := by
      dsimp only [x_m]; gcongr; exact Nat.le_succ D
    linarith
  calc ((nB * r).choose m_e : ℝ) * (nB.choose t : ℝ) ^ k * ((t : ℝ) / (nB : ℝ)) ^ (k * m_e)
      = (((nB * r).choose m_e : ℝ) * ((t : ℝ) / (nB : ℝ)) ^ (k * m_e)) *
          (nB.choose t : ℝ) ^ k := by ring
    _ ≤ base ^ m_e * (nB.choose t : ℝ) ^ k := mul_le_mul_of_nonneg_right hch_exp hcht_pos.le
    _ < Real.exp (-2 * (m_e : ℝ)) * (nB.choose t : ℝ) ^ k :=
        mul_lt_mul_of_pos_right hpow_m_lt hcht_pos
    _ ≤ Real.exp (-2 * (m_e : ℝ)) *
          Real.exp (((D * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hcht_exp (by positivity)
    _ = Real.exp (-2 * (m_e : ℝ) + ((D * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ)) :=
        (Real.exp_add _ _).symm
    _ ≤ 1 := (Real.exp_le_exp.mpr hexp_neg).trans_eq Real.exp_zero

private lemma single_scale_ramsey_lower_bound {A_e : Type u} {B_e : Type v}
    [Fintype A_e] [Fintype B_e] {G_e : SimpleGraph (A_e ⊕ B_e)}
    {ℓ a b C_A C_B k q : ℕ} (hℓ : 1 ≤ ℓ) (hab : a < b)
    (hCA : 1 ≤ C_A) (hCB : 1 ≤ C_B) (hk : 1 ≤ k)
    (hg : (4 * ℓ + 2 : ℕ∞) < G_e.egirth)
    (hA : Fintype.card A_e ≤ C_A * q ^ (a + 1))
    (hB_lo : q ^ b ≤ Fintype.card B_e) (hB_hi : Fintype.card B_e ≤ C_B * q ^ b)
    (hdeg : ∀ y : B_e, q + 1 ≤ {x : A_e | G_e.Adj (Sum.inl x) (Sum.inr y)}.ncard)
    (hq_CA : 2 * C_A ≤ q) (hq_CB : C_B ≤ q) (hlog1 : 1 ≤ Real.log (q : ℝ))
    (hq_split : 4 * ((((b + 1) * (2 * C_A) : ℕ) : ℝ) / Real.log 2) ^ 2 ≤ (q : ℝ))
    (hq_m : 4 * ((((b + 1) * (2 * C_A) + 1) * k + 1 : ℕ) : ℝ) ^ 2 ≤ (q : ℝ))
    (hq_base : Real.exp 3 * ((C_B : ℝ) * (2 * C_A : ℝ) ^ k) < Real.log (q : ℝ)) :
    q ^ ((b - a) * k + a) <
      multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k
        (Nat.ceil (((((b + 1) * (2 * C_A) + 1) * k : ℕ) : ℝ) *
          (q : ℝ) ^ a * Real.log (q : ℝ))) := by
  set D : ℕ := (b + 1) * (2 * C_A)
  set M_coeff : ℕ := D + 1
  set t : ℕ := 2 * C_A * q ^ a
  set r : ℕ := q ^ ((b - a) * (k - 1))
  set x_m : ℝ := ((M_coeff * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ)
  set m_e : ℕ := Nat.ceil x_m
  have hq1 : 1 ≤ q := by omega
  have hqa_pos : 0 < q ^ a := pow_pos (by omega) a
  have hexp_eq : b + (b - a) * (k - 1) = (b - a) * k + a := by
    have hsub : (b - a) * k = (b - a) * (k - 1) + (b - a) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have ht_le_B : t ≤ Fintype.card B_e :=
    (Nat.mul_le_mul_right _ hq_CA).trans
      ((pow_succ' q a).symm.le.trans ((Nat.pow_le_pow_right hq1 hab).trans hB_lo))
  have hB1 : 1 ≤ Fintype.card B_e := (pow_pos (by omega) b).trans_le hB_lo
  obtain ⟨hchoose_t_le, hsplit⟩ := single_scale_split_bound hCA hq1 hq_CB hA hB_hi hq_split
  have hBr_lo : q ^ ((b - a) * k + a) ≤ Fintype.card B_e * r := by
    rw [← hexp_eq, pow_add]
    exact Nat.mul_le_mul_right r hB_lo
  have hm_le_Br : m_e ≤ Fintype.card B_e * r := by
    have hlt_q : ((M_coeff * k + 1 : ℕ) : ℝ) * Real.log (q : ℝ) < (q : ℝ) :=
      mul_log_lt_self_of_four_mul_sq_le (by positivity) (by exact_mod_cast hq1) hq_m
    have hm_lt : (m_e : ℝ) < (q ^ (a + 1) : ℝ) := by
      have hceil : (m_e : ℝ) < x_m + 1 := Nat.ceil_lt_add_one (by positivity)
      have hqa_r : (1 : ℝ) ≤ (q : ℝ) ^ a := by exact_mod_cast hqa_pos
      have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ a * Real.log (q : ℝ) := by nlinarith
      calc (m_e : ℝ)
          < ((M_coeff * k : ℕ) : ℝ) * (q : ℝ) ^ a * Real.log (q : ℝ) + 1 := hceil
        _ ≤ (((M_coeff * k + 1 : ℕ) : ℝ) * Real.log (q : ℝ)) * (q : ℝ) ^ a := by
            push_cast; linarith
        _ < (q : ℝ) * (q : ℝ) ^ a := mul_lt_mul_of_pos_right hlt_q (by positivity)
        _ = (q ^ (a + 1) : ℝ) := by ring
    have ha1_le : a + 1 ≤ (b - a) * k + a := by
      have : 1 ≤ (b - a) * k := Nat.mul_pos (by omega) hk
      omega
    exact (show m_e < q ^ (a + 1) by exact_mod_cast hm_lt).le.trans
      ((Nat.pow_le_pow_right hq1 ha1_le).trans hBr_lo)
  exact hBr_lo.trans_lt (mul_lt_multicolorGraphCliqueRamsey_cycleGraph_of_real_split hℓ hk hB1
    hm_le_Br hg hdeg ht_le_B hsplit
    (single_scale_prob_bound hab hCA hCB hk hq1 hB_lo hB_hi ht_le_B hchoose_t_le hlog1 hq_base))

private lemma ceil_scale_step_div_log_le {a B K q_e m : ℕ}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hq_B : B ≤ q_e) (hq_m : q_e ≤ m)
    (hlog_qe : 1 ≤ Real.log (q_e : ℝ)) (hlog_succ : 1 ≤ Real.log ((q_e * B : ℕ) : ℝ))
    (hm_lt : m < Nat.ceil ((K : ℝ) * ((q_e * B : ℕ) : ℝ) ^ a * Real.log ((q_e * B : ℕ) : ℝ))) :
    (4 * (B : ℝ) ^ a * (K : ℝ))⁻¹ * ((m : ℝ) / Real.log (m : ℝ)) ≤ (q_e : ℝ) ^ a := by
  have hqe_pos : 0 < q_e := by omega
  have hL_pos : 0 < 4 * (B : ℝ) ^ a * (K : ℝ) := by positivity
  have hlog_m_pos : 0 < Real.log (m : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hlog_qe)
      (Real.log_le_log (by positivity) (by exact_mod_cast hq_m))
  set x_succ : ℝ := (K : ℝ) * ((q_e * B : ℕ) : ℝ) ^ a * Real.log ((q_e * B : ℕ) : ℝ)
  have hx_ge1 : 1 ≤ x_succ := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hqp : (1 : ℝ) ≤ ((q_e * B : ℕ) : ℝ) ^ a := by
      exact_mod_cast pow_pos (Nat.mul_pos hqe_pos (by omega)) a
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ x_succ := by dsimp only [x_succ]; gcongr
  have hceil_le : (Nat.ceil x_succ : ℝ) ≤ 2 * x_succ := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x_succ)]
  have hlog_succ_le : Real.log ((q_e * B : ℕ) : ℝ) ≤ 2 * Real.log (q_e : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_log (by positivity : (0 : ℝ) < B)
      (by exact_mod_cast hq_B : (B : ℝ) ≤ (q_e : ℝ))]
  have hm_le_r : (m : ℝ) ≤ (4 * (B : ℝ) ^ a * (K : ℝ)) * (q_e : ℝ) ^ a * Real.log (m : ℝ) := by
    calc (m : ℝ) ≤ (Nat.ceil x_succ : ℝ) := by exact_mod_cast hm_lt.le
      _ ≤ 2 * x_succ := hceil_le
      _ ≤ 2 * ((K : ℝ) * (((q_e : ℝ) * (B : ℝ)) ^ a) * (2 * Real.log (q_e : ℝ))) := by
          dsimp only [x_succ]
          gcongr
          exact (Nat.cast_mul q_e B).le
      _ = (4 * (B : ℝ) ^ a * (K : ℝ)) * (q_e : ℝ) ^ a * Real.log (q_e : ℝ) := by
          rw [mul_pow]; ring
      _ ≤ (4 * (B : ℝ) ^ a * (K : ℝ)) * (q_e : ℝ) ^ a * Real.log (m : ℝ) := by gcongr
  calc (4 * (B : ℝ) ^ a * (K : ℝ))⁻¹ * ((m : ℝ) / Real.log (m : ℝ))
      ≤ (4 * (B : ℝ) ^ a * (K : ℝ))⁻¹ * ((4 * (B : ℝ) ^ a * (K : ℝ)) * (q_e : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog_m_pos).mpr hm_le_r)
          (inv_nonneg.mpr hL_pos.le)
    _ = (q_e : ℝ) ^ a := inv_mul_cancel_left₀ hL_pos.ne' _

/-- **Geometric-scale high-girth bipartite interpolation for cycle–clique Ramsey numbers.**
Suppose that at geometric scales `q_e = q₀ * B ^ e` (`2 ≤ q₀`, `2 ≤ B`), there is a family of
finite simple graphs `G_e` on `A_e ⊕ B_e` with `(4 * ℓ + 2 : ℕ∞) < G_e.egirth` (`1 ≤ ℓ`),
`Fintype.card A_e ≤ C_A * q_e ^ (a + 1)` (`1 ≤ C_A`), `q_e ^ b ≤ Fintype.card B_e ≤ C_B * q_e ^ b`
(`1 ≤ a < b`, `1 ≤ C_B`), and left `A_e`-degree at least `q_e + 1` on `B_e`. Then for every
`1 ≤ k`, there exist `c > 0` and `M₀ ≥ 2` such that for all `m ≥ M₀`, `c * (m / log m) ^
(((b - a) * k) / a + 1) ≤ multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m`. -/
theorem exists_div_log_rpow_le_multicolorGraphCliqueRamsey_cycleGraph
    {ℓ a b q₀ B C_A C_B : ℕ} (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a) (hab : a < b)
    (hq₀ : 2 ≤ q₀) (hB : 2 ≤ B) (hCA : 1 ≤ C_A) (hCB : 1 ≤ C_B)
    (hfam : ∀ e : ℕ, ∃ (A_e : Type u) (B_e : Type v) (_ : Fintype A_e) (_ : Fintype B_e)
      (G_e : SimpleGraph (A_e ⊕ B_e)),
      (4 * ℓ + 2 : ℕ∞) < G_e.egirth ∧
      Fintype.card A_e ≤ C_A * (q₀ * B ^ e) ^ (a + 1) ∧
      (q₀ * B ^ e) ^ b ≤ Fintype.card B_e ∧
      Fintype.card B_e ≤ C_B * (q₀ * B ^ e) ^ b ∧
      ∀ y : B_e, q₀ * B ^ e + 1 ≤ {x : A_e | G_e.Adj (Sum.inl x) (Sum.inr y)}.ncard)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c > (0 : ℝ), ∃ M₀ ≥ (2 : ℕ), ∀ m ≥ M₀,
      c * ((m : ℝ) / Real.log (m : ℝ)) ^ (((b - a : ℕ) * k : ℝ) / (a : ℝ) + 1) ≤
        (multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m : ℝ) := by
  set D : ℕ := (b + 1) * (2 * C_A)
  set M_coeff : ℕ := D + 1
  let q : ℕ → ℕ := fun e ↦ q₀ * B ^ e
  let m_seq : ℕ → ℕ := fun e ↦
    Nat.ceil (((M_coeff * k : ℕ) : ℝ) * (q e : ℝ) ^ a * Real.log (q e : ℝ))
  let Q₁ : ℕ := Nat.ceil (Real.exp 1) + 1
  let Q₂ : ℕ := Nat.ceil (4 * ((D : ℝ) / Real.log 2) ^ 2) + 1
  let Q₃ : ℕ := Nat.ceil (4 * (((M_coeff * k + 1 : ℕ) : ℝ)) ^ 2) + 1
  let Q₄ : ℕ := Nat.ceil (Real.exp (Real.exp 3 * ((C_B : ℝ) * (2 * C_A : ℝ) ^ k))) + 1
  let e₀ : ℕ := 2 * C_A + C_B + B + Q₁ + Q₂ + Q₃ + Q₄
  have hq_ge_e0 : ∀ {e : ℕ}, e₀ ≤ e → e₀ ≤ q e := fun {e} he ↦
    he.trans ((Nat.le_add_right e 2).trans (add_two_le_mul_pow hq₀ hB e))
  have hlog1_of_ge : ∀ {e : ℕ}, e₀ ≤ e → 1 ≤ Real.log (q e : ℝ) := fun {e} he ↦ by
    have hQ1 : Q₁ ≤ q e := by have := hq_ge_e0 he; omega
    have hexp_le : Real.exp 1 ≤ (q e : ℝ) :=
      (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (Nat.le_of_succ_le hQ1))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hMk_pos : 1 ≤ M_coeff * k := Nat.mul_pos (Nat.succ_pos D) hk
  have hq_le_mseq : ∀ {e : ℕ}, e₀ ≤ e → q e ≤ m_seq e := fun {e} he ↦ by
    have hqa : q e ≤ (q e) ^ a := Nat.le_self_pow (by omega) (q e)
    have hMk : (1 : ℝ) ≤ ((M_coeff * k : ℕ) : ℝ) := by exact_mod_cast hMk_pos
    have hle_r : (q e : ℝ) ≤ ((M_coeff * k : ℕ) : ℝ) * (q e : ℝ) ^ a * Real.log (q e : ℝ) := by
      calc (q e : ℝ) = 1 * (q e : ℝ) * 1 := by ring
        _ ≤ ((M_coeff * k : ℕ) : ℝ) * (q e : ℝ) ^ a * Real.log (q e : ℝ) :=
            mul_le_mul (mul_le_mul hMk (by exact_mod_cast hqa) (by positivity) (by positivity))
              (hlog1_of_ge he) zero_le_one (by positivity)
    exact Nat.cast_le.mp (hle_r.trans (Nat.le_ceil _))
  have hscale : ∀ {e : ℕ}, e₀ ≤ e →
      (q e) ^ ((b - a) * k + a) <
        multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k (m_seq e) := fun {e} he ↦ by
    obtain ⟨A_e, B_e, instA, instB, G_e, hg, hA, hB_lo, hB_hi, hdeg⟩ := hfam e
    have hqe : e₀ ≤ q e := hq_ge_e0 he
    have hbase_q : Real.exp 3 * ((C_B : ℝ) * (2 * C_A : ℝ) ^ k) < Real.log (q e : ℝ) := by
      have hexp_lt : Real.exp (Real.exp 3 * ((C_B : ℝ) * (2 * C_A : ℝ) ^ k)) < (q e : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _)
          (by exact_mod_cast Nat.lt_of_succ_le (show Q₄ ≤ q e by omega))
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
    exact @single_scale_ramsey_lower_bound A_e B_e instA instB G_e ℓ a b C_A C_B k (q e)
      hℓ hab hCA hCB hk hg hA hB_lo hB_hi hdeg (by omega) (by omega) (hlog1_of_ge he)
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le (show Q₂ ≤ q e by omega)))
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le (show Q₃ ≤ q e by omega)))
      hbase_q
  set α : ℝ := ((b - a : ℕ) * k : ℝ) / (a : ℝ) + 1
  set L : ℝ := 4 * (B : ℝ) ^ a * ((M_coeff * k : ℕ) : ℝ)
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < (B : ℝ) := by positivity
    have : (0 : ℝ) < ((M_coeff * k : ℕ) : ℝ) := by exact_mod_cast hMk_pos
    positivity
  refine ⟨(L⁻¹) ^ α, Real.rpow_pos_of_pos (inv_pos.mpr hL_pos) α, max 2 (m_seq e₀),
    le_max_left 2 (m_seq e₀), fun m hm ↦ ?_⟩
  have hm_ge_e0 : m_seq e₀ ≤ m := (le_max_right 2 (m_seq e₀)).trans hm
  have he0_le_m : e₀ ≤ m :=
    ((Nat.le_add_right e₀ 2).trans (add_two_le_mul_pow hq₀ hB e₀)).trans
      ((hq_le_mseq le_rfl).trans hm_ge_e0)
  let S : Finset ℕ := (Finset.Icc e₀ m).filter fun e ↦ m_seq e ≤ m
  have hS_ne : S.Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, he0_le_m⟩, hm_ge_e0⟩⟩
  let e : ℕ := S.max' hS_ne
  have he_mem : e ∈ S := Finset.max'_mem S hS_ne
  have he_ge : e₀ ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he_mem).1).1
  have hme_le : m_seq e ≤ m := (Finset.mem_filter.mp he_mem).2
  have hm_lt_succ : m < m_seq (e + 1) := by
    by_contra! hge
    have he1_ge : e₀ ≤ e + 1 := he_ge.trans (Nat.le_succ e)
    have he1_le_m : e + 1 ≤ m :=
      ((Nat.le_add_right (e + 1) 2).trans (add_two_le_mul_pow hq₀ hB (e + 1))).trans
        ((hq_le_mseq he1_ge).trans hge)
    exact absurd (Finset.le_max' S (e + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1_ge, he1_le_m⟩, hge⟩)) (by omega)
  have hq_succ_eq : q (e + 1) = q e * B := by dsimp only [q]; rw [pow_succ, Nat.mul_assoc]
  have hdiv_le : L⁻¹ * ((m : ℝ) / Real.log (m : ℝ)) ≤ (q e : ℝ) ^ a :=
    ceil_scale_step_div_log_le hB hMk_pos (by have := hq_ge_e0 he_ge; omega)
      ((hq_le_mseq he_ge).trans hme_le) (hlog1_of_ge he_ge)
      (hq_succ_eq ▸ hlog1_of_ge (he_ge.trans (Nat.le_succ e)))
      (by simpa [m_seq, hq_succ_eq] using hm_lt_succ)
  have hlog_m_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast
      (lt_of_lt_of_le (by decide : 1 < 2) ((le_max_left _ _).trans hm)))
  have hrpow_eq : (((q e : ℝ) ^ a) : ℝ) ^ α = (((q e) ^ ((b - a) * k + a) : ℕ) : ℝ) := by
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast (q e : ℝ) a, ← Real.rpow_mul (by positivity)]
    have hexp_mul : (a : ℝ) * α = (((b - a) * k + a : ℕ) : ℝ) := by
      dsimp only [α]; rw [mul_add, mul_div_cancel₀ _ ha_ne, mul_one]; push_cast; ring
    rw [hexp_mul, Real.rpow_natCast]
    exact (Nat.cast_pow (q e) ((b - a) * k + a)).symm
  calc (L⁻¹) ^ α * ((m : ℝ) / Real.log (m : ℝ)) ^ α
      = (L⁻¹ * ((m : ℝ) / Real.log (m : ℝ))) ^ α :=
          (Real.mul_rpow (inv_nonneg.mpr hL_pos.le) (by positivity)).symm
    _ ≤ ((q e : ℝ) ^ a) ^ α :=
          Real.rpow_le_rpow (by positivity) hdiv_le (by dsimp only [α]; positivity)
    _ = (((q e) ^ ((b - a) * k + a) : ℕ) : ℝ) := hrpow_eq
    _ ≤ (multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k (m_seq e) : ℝ) := by
        exact_mod_cast (hscale he_ge).le
    _ ≤ (multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m : ℝ) := by
        exact_mod_cast multicolorGraphCliqueRamsey_mono_right (cycleGraph (2 * ℓ + 1)) k hme_le

/-- `Asymptotics.IsBigO` formulation of
`exists_div_log_rpow_le_multicolorGraphCliqueRamsey_cycleGraph`: under a geometric-scale family of
high-girth bipartite graphs at scale `q_e = q₀ * B ^ e`, one has
`(m / log m) ^ (((b - a) * k) / a + 1) =O[atTop] R_k(C_{2ℓ + 1}; K_m)`. -/
theorem isBigO_div_log_rpow_multicolorGraphCliqueRamsey_cycleGraph
    {ℓ a b q₀ B C_A C_B : ℕ} (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a) (hab : a < b)
    (hq₀ : 2 ≤ q₀) (hB : 2 ≤ B) (hCA : 1 ≤ C_A) (hCB : 1 ≤ C_B)
    (hfam : ∀ e : ℕ, ∃ (A_e : Type u) (B_e : Type v) (_ : Fintype A_e) (_ : Fintype B_e)
      (G_e : SimpleGraph (A_e ⊕ B_e)),
      (4 * ℓ + 2 : ℕ∞) < G_e.egirth ∧
      Fintype.card A_e ≤ C_A * (q₀ * B ^ e) ^ (a + 1) ∧
      (q₀ * B ^ e) ^ b ≤ Fintype.card B_e ∧
      Fintype.card B_e ≤ C_B * (q₀ * B ^ e) ^ b ∧
      ∀ y : B_e, q₀ * B ^ e + 1 ≤ {x : A_e | G_e.Adj (Sum.inl x) (Sum.inr y)}.ncard)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun m : ℕ ↦ ((m : ℝ) / Real.log (m : ℝ)) ^ (((b - a : ℕ) * k : ℝ) / (a : ℝ) + 1))
      =O[Filter.atTop]
      (fun m : ℕ ↦ (multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m : ℝ)) := by
  obtain ⟨c, hc_pos, M₀, hM₀, hbound⟩ :=
    exists_div_log_rpow_le_multicolorGraphCliqueRamsey_cycleGraph
      hℓ ha hab hq₀ hB hCA hCB hfam hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩⟩
  have hm2 : 2 ≤ m := hM₀.trans hm
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hf_nn : 0 ≤ ((m : ℝ) / Real.log (m : ℝ)) ^ (((b - a : ℕ) * k : ℝ) / (a : ℝ) + 1) :=
    Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg (by positivity)]
  calc ((m : ℝ) / Real.log (m : ℝ)) ^ (((b - a : ℕ) * k : ℝ) / (a : ℝ) + 1)
      = c⁻¹ * (c * ((m : ℝ) / Real.log (m : ℝ)) ^ (((b - a : ℕ) * k : ℝ) / (a : ℝ) + 1)) :=
        (inv_mul_cancel_left₀ hc_pos.ne' _).symm
    _ ≤ c⁻¹ * (multicolorGraphCliqueRamsey (cycleGraph (2 * ℓ + 1)) k m : ℝ) :=
        mul_le_mul_of_nonneg_left (hbound m hm) (inv_nonneg.mpr hc_pos.le)

end GeometricInterpolation

end PaperLib.SimpleGraph

end
