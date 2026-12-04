module

import Mathlib.Data.Finset.Max
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Defs
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekEnergy

/-!
# Multi-Scale Cell Tiling and Direct-Limit Infinite Laakso–Vicsek Graph

This module lifts the single-step Laakso–Vicsek recursion (`LaaksoVicsek.lean`,
`LaaksoVicsekEnergy.lean`) to multi-scale cell tilings of `lvGraph M op (n + k)` and constructs
the infinite direct-limit weighted graph `(InfVert M hM op, infWeight M hM op)`.

## Main definitions and results

* `CellIdx`, `embedCell`, `lvSum_add`, `lvDeg_sum_add`, `lvDirEnergy_add`: exact multi-scale
  decomposition of level-`(n + k)` cells into level-`n` subcells.
* `Block`, `leftBlock`, `rightBlock`, `card_cells_touching_block_le`: quotient-free level-`n`
  boundary blocks with uniform incidence bound `≤ 2 * M`.
* `cellBarrier` and `cellInterp`: 1-Lipschitz cell-level barrier function and piecewise harmonic
  interpolation across level-`n` cells.
* `InfVert`, `toInf`, `infWeight`, `isStandardWeightedGraph_infWeight`, `toInf_dist_eq`, and
  `exists_level_of_closedBall`: direct-limit infinite Laakso–Vicsek graph with exact isometric
  level embeddings and finite-level ball localization.

## References

* M. T. Barlow, *Which values of the volume growth and escape time exponent are possible for a
  graph?*, Rev. Mat. Iberoam. **20** (2004), no. 1, 1–31, `doi:10.4171/RMI/378`.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, `doi:10.1090/S0002-9947-03-03414-7`.
* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, LMS Lecture Note Ser. **438**,
  Cambridge Univ. Press, 2017, `doi:10.1017/9781107415690`.

## Tags

weighted graph, Laakso graph, Vicsek graph, direct limit, multi-scale tiling
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Multi-Scale Cell Tiling, Boundary Blocks, Barrier, and Interpolation -/

section MultiScaleTiling

/-- Multi-scale index of a level-`n` subcell inside a level-`(n + k)` Laakso–Vicsek cell. -/
abbrev CellIdx (M : ℕ) (op : ℕ → StepKind) (n : ℕ) : ℕ → Type
  | 0 => PUnit
  | k + 1 => CopyIdx M (op (n + k)) × CellIdx M op n k

instance instFintypeCellIdx (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    (k : ℕ) → Fintype (CellIdx M op n k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => @instFintypeProd _ _ inferInstance (instFintypeCellIdx M op n k)

instance instDecidableEqCellIdx (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    (k : ℕ) → DecidableEq (CellIdx M op n k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k + 1 => @instDecidableEqProd _ _ inferInstance (instDecidableEqCellIdx M op n k)

/-- Multi-scale embedding of a level-`n` cell into a level-`(n + k)` cell. -/
@[expose] def embedCell (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    {k : ℕ} → CellIdx M op n k → LVVert M op n → LVVert M op (n + k)
  | 0, _, u => u
  | k + 1, (i, c), u => lvEmbedCopy M op (n + k) i (embedCell M op n c u)

/-- Injectivity of `embedCell`. -/
theorem embedCell_injective (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    ∀ {k : ℕ} (c : CellIdx M op n k), Function.Injective (embedCell M op n c)
  | 0, _ => Function.injective_id
  | k + 1, (i, c) =>
      (lvEmbedCopy_injective M op (n + k) i).comp (embedCell_injective M op n c)

/-- Every multi-scale cell embedding preserves adjacency. -/
theorem embedCell_adj {M : ℕ} {op : ℕ → StepKind} {n : ℕ} :
    ∀ {k : ℕ} (c : CellIdx M op n k) {u v : LVVert M op n},
      lvAdj M op n u v → lvAdj M op (n + k) (embedCell M op n c u) (embedCell M op n c v)
  | 0, _, _, _, h => h
  | _ + 1, (i, c), _, _, h => ⟨i, _, _, embedCell_adj c h, rfl, rfl⟩

/-- Every edge of `lvGraph M op (n + k)` lies inside some level-`n` subcell. -/
theorem lvAdj_add_iff {M : ℕ} {op : ℕ → StepKind} {n : ℕ} :
    ∀ {k : ℕ} {x y : LVVert M op (n + k)},
      lvAdj M op (n + k) x y ↔
        ∃ (c : CellIdx M op n k) (u v : LVVert M op n),
          lvAdj M op n u v ∧ x = embedCell M op n c u ∧ y = embedCell M op n c v
  | 0, _, _ => ⟨fun h ↦ ⟨PUnit.unit, _, _, h, rfl, rfl⟩,
      fun ⟨_, _, _, h, hx, hy⟩ ↦ by subst hx; subst hy; exact h⟩
  | k + 1, _, _ => by
      constructor
      · rintro ⟨i, a, b, hab, rfl, rfl⟩
        obtain ⟨c, u, v, huv, rfl, rfl⟩ := (lvAdj_add_iff (k := k)).mp hab
        exact ⟨(i, c), u, v, huv, rfl, rfl⟩
      · rintro ⟨⟨i, c⟩, u, v, huv, rfl, rfl⟩
        exact embedCell_adj (k := k + 1) (i, c) huv

/-- Every vertex of level `n + k` lies in the image of some level-`n` subcell. -/
theorem embedCell_surj {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (x : LVVert M op (n + k)),
      ∃ (c : CellIdx M op n k) (u : LVVert M op n), embedCell M op n c u = x
  | 0, x => ⟨PUnit.unit, x, rfl⟩
  | k + 1, x => by
      obtain ⟨i, y, rfl⟩ := stepEmbedCopy_surj hM (op (n + k)) x
      obtain ⟨c, u, rfl⟩ := embedCell_surj hM op n k y
      exact ⟨(i, c), u, rfl⟩

/-- Multi-scale directed-edge sum decomposition across level-`n` subcells. -/
theorem lvSum_add (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (F : LVVert M op (n + k) → LVVert M op (n + k) → ℝ),
      (∑ x : LVVert M op (n + k), ∑ y : LVVert M op (n + k),
        if lvAdj M op (n + k) x y then F x y else 0) =
      ∑ c : CellIdx M op n k, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
        if lvAdj M op n u v then F (embedCell M op n c u) (embedCell M op n c v) else 0
  | 0, F => by
      change (∑ x : LVVert M op n, ∑ y : LVVert M op n,
          if lvAdj M op n x y then F x y else 0) =
        ∑ _ : PUnit, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
          if lvAdj M op n u v then F u v else 0
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  | k + 1, F => by
      have hsucc := lvSum_succ M op (n + k) F
      refine hsucc.trans ?_
      simp_rw [lvSum_add M op n k]
      change _ = ∑ p : CopyIdx M (op (n + k)) × CellIdx M op n k, _
      rw [Fintype.sum_prod_type]
      rfl

/-- Multi-scale degree-weighted vertex sum decomposition across level-`n` subcells. -/
theorem lvDeg_sum_add (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (G : LVVert M op (n + k) → ℝ),
      (∑ x : LVVert M op (n + k), G x * lvDeg M op (n + k) x) =
      ∑ c : CellIdx M op n k, ∑ u : LVVert M op n,
        G (embedCell M op n c u) * lvDeg M op n u
  | 0, G => by
      change (∑ x : LVVert M op n, G x * lvDeg M op n x) =
        ∑ _ : PUnit, ∑ u : LVVert M op n, G u * lvDeg M op n u
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  | k + 1, G => by
      have hsucc := lvDeg_sum_succ M op (n + k) G
      refine hsucc.trans ?_
      simp_rw [lvDeg_sum_add M op n k]
      change _ = ∑ p : CopyIdx M (op (n + k)) × CellIdx M op n k, _
      rw [Fintype.sum_prod_type]
      rfl

/-- Multi-scale Dirichlet energy decomposition across level-`n` subcells. -/
theorem lvDirEnergy_add (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (f : LVVert M op (n + k) → ℝ),
      lvDirEnergy M op (n + k) f =
        ∑ c : CellIdx M op n k, lvDirEnergy M op n (f ∘ embedCell M op n c)
  | 0, f => by
      change lvDirEnergy M op n f = ∑ _ : PUnit, lvDirEnergy M op n f
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  | k + 1, f => by
      have hsucc := lvDirEnergy_succ M op (n + k) f
      refine hsucc.trans ?_
      simp_rw [lvDirEnergy_add M op n k]
      change _ = ∑ p : CopyIdx M (op (n + k)) × CellIdx M op n k, _
      rw [Fintype.sum_prod_type]
      rfl

private abbrev embedCellHom (M : ℕ) (op : ℕ → StepKind) (n : ℕ) {k : ℕ}
    (c : CellIdx M op n k) : lvGraph M op n →g lvGraph M op (n + k) where
  toFun := embedCell M op n c
  map_rel' hadj := embedCell_adj c hadj

/-- Every pair of vertices in the same level-`n` subcell lies at graph distance at most
`2 ^ (n + 1) - 1` inside `lvGraph M op (n + k)`. -/
theorem embedCell_dist_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) {k : ℕ}
    (c : CellIdx M op n k) (u v : LVVert M op n) :
    (lvGraph M op (n + k)).dist (embedCell M op n c u) (embedCell M op n c v) ≤
      2 ^ (n + 1) - 1 := by
  obtain ⟨p, hp⟩ := (lvGraph_bdy_and_diam hM op n).2.2 u v
  exact (SimpleGraph.dist_le (p.map (embedCellHom M op n c))).trans
    (by rw [SimpleGraph.Walk.length_map]; exact hp)

/-- The left (`s = false`) or right (`s = true`) boundary face of subcell `c` in level `n + k`. -/
@[expose] def sideMap (M : ℕ) (op : ℕ → StepKind) (n : ℕ) {k : ℕ} (c : CellIdx M op n k)
    (s : Bool) : Fin (lvBdySize M op n) → LVVert M op (n + k) :=
  fun w ↦ embedCell M op n c (sideVert s w)

private def bdyRatio (M : ℕ) (op : ℕ → StepKind) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => stepNextBdy M (bdyRatio M op n k) (op (n + k))

private def bdySplitStep (M b₀ r b : ℕ) (e : Fin r × Fin b₀ ≃ Fin b) :
    (hk : StepKind) → Fin (stepNextBdy M r hk) × Fin b₀ ≃ Fin (stepNextBdy M b hk)
  | .series => e
  | .parallel =>
      ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
        (((Equiv.refl _).prodCongr e).trans finProdFinEquiv)
  | .branch => e

private def bdySplit (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    (k : ℕ) → Fin (bdyRatio M op n k) × Fin (lvBdySize M op n) ≃ Fin (lvBdySize M op (n + k))
  | 0 =>
      { toFun := fun p ↦ p.2
        invFun := fun w ↦ (⟨0, zero_lt_one⟩, w)
        left_inv := fun ⟨q, _⟩ ↦ by fin_cases q; rfl
        right_inv := fun _ ↦ rfl }
  | k + 1 => bdySplitStep M (lvBdySize M op n) (bdyRatio M op n k) (lvBdySize M op (n + k))
      (bdySplit M op n k) (op (n + k))

private lemma embedCell_outer_bdy {M : ℕ} {op : ℕ → StepKind} {n : ℕ} :
    ∀ {k : ℕ} {c : CellIdx M op n k} {u : LVVert M op n} {t : Bool}
      {W : Fin (lvBdySize M op (n + k))},
      embedCell M op n c u = sideVert t W →
      ∃ s : Bool, u = sideVert s ((bdySplit M op n k).symm W).2 ∧
        ∀ w' : Fin (lvBdySize M op n),
          embedCell M op n c (sideVert s w') =
            sideVert t (bdySplit M op n k (((bdySplit M op n k).symm W).1, w'))
  | 0, _, _, t, _, h => ⟨t, h, fun _ ↦ rfl⟩
  | k + 1, (i, c), u, t, W, h => by
      dsimp only [embedCell] at h
      rw [lvEmbedCopy_def] at h
      have hinner : ∀ {t₀ : Bool} {W₀ : Fin (lvBdySize M op (n + k))},
          embedCell M op n c u = sideVert t₀ W₀ →
          ∃ s₀ : Bool, u = sideVert s₀ ((bdySplit M op n k).symm W₀).2 ∧
            ∀ w' : Fin (lvBdySize M op n),
              embedCell M op n c (sideVert s₀ w') =
                sideVert t₀ (bdySplit M op n k (((bdySplit M op n k).symm W₀).1, w')) :=
        fun hv ↦ embedCell_outer_bdy (k := k) hv
      have hfin : ∀ (hk : StepKind) (i' : CopyIdx M hk)
          (W' : Fin (stepNextBdy M (lvBdySize M op (n + k)) hk)),
          stepEmbedCopy M (lvBdySize M op (n + k)) (LVIntV M op (n + k)) hk i'
            (embedCell M op n c u) = sideVert t W' →
          ∃ s₀ : Bool, u = sideVert s₀ ((bdySplitStep M (lvBdySize M op n) (bdyRatio M op n k)
              (lvBdySize M op (n + k)) (bdySplit M op n k) hk).symm W').2 ∧
            ∀ w' : Fin (lvBdySize M op n),
              stepEmbedCopy M (lvBdySize M op (n + k)) (LVIntV M op (n + k)) hk i'
                (embedCell M op n c (sideVert s₀ w')) =
                sideVert t (bdySplitStep M (lvBdySize M op n) (bdyRatio M op n k)
                  (lvBdySize M op (n + k)) (bdySplit M op n k) hk
                  (((bdySplitStep M (lvBdySize M op n) (bdyRatio M op n k)
                    (lvBdySize M op (n + k)) (bdySplit M op n k) hk).symm W').1, w')) := by
        intro hk i' W' h'
        cases hk with
        | series =>
          obtain ⟨hcu, hstep⟩ := stepEmbedCopy_series_eq_sideVert h'
          obtain ⟨s₀, hu, hface⟩ := hinner hcu
          exact ⟨s₀, hu, fun w' ↦ by rw [hface w']; exact hstep _⟩
        | branch =>
          obtain ⟨hcu, hstep⟩ := stepEmbedCopy_branch_eq_sideVert h'
          obtain ⟨s₀, hu, hface⟩ := hinner hcu
          exact ⟨s₀, hu, fun w' ↦ by rw [hface w']; exact hstep _⟩
        | parallel =>
          obtain ⟨j, w, hW', hcu, hstep⟩ := stepEmbedCopy_parallel_eq_sideVert h'
          obtain ⟨s₀, hu, hface⟩ := hinner hcu
          have hsymm : (bdySplitStep M (lvBdySize M op n) (bdyRatio M op n k)
              (lvBdySize M op (n + k)) (bdySplit M op n k) .parallel).symm W' =
              (finProdFinEquiv (j, ((bdySplit M op n k).symm w).1),
               ((bdySplit M op n k).symm w).2) := by
            apply (bdySplitStep M (lvBdySize M op n) (bdyRatio M op n k)
              (lvBdySize M op (n + k)) (bdySplit M op n k) .parallel).injective
            rw [Equiv.apply_symm_apply, hW']
            dsimp only [bdySplitStep]
            simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.symm_apply_apply,
              Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map_apply, Prod.mk.eta,
              Equiv.apply_symm_apply]
          refine ⟨s₀, by rw [hsymm]; exact hu, fun w' ↦ ?_⟩
          rw [hsymm, hface w', hstep]
          dsimp only [bdySplitStep]
          simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.symm_apply_apply,
            Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map_apply]
      exact hfin (op (n + k)) i W h

/-- **Multi-scale boundary-block sharing theorem**: two distinct level-`n` subcells in level
`n + k` can intersect only along a shared entire boundary face `sideMap c₁ s₁ = sideMap c₂ s₂`. -/
theorem embedCell_eq_of_ne {M : ℕ} {op : ℕ → StepKind} {n : ℕ} :
    ∀ {k : ℕ} {c₁ c₂ : CellIdx M op n k} (_hne : c₁ ≠ c₂) {u₁ u₂ : LVVert M op n},
      embedCell M op n c₁ u₁ = embedCell M op n c₂ u₂ →
      ∃ (s₁ s₂ : Bool) (w : Fin (lvBdySize M op n)),
        u₁ = sideVert s₁ w ∧ u₂ = sideVert s₂ w ∧
        sideMap M op n c₁ s₁ = sideMap M op n c₂ s₂
  | 0, PUnit.unit, PUnit.unit, hne, _, _, _ => (hne rfl).elim
  | k + 1, (i₁, c₁), (i₂, c₂), hne, u₁, u₂, heq => by
      dsimp only [embedCell] at heq
      by_cases hi : i₁ = i₂
      · subst hi
        have hc : c₁ ≠ c₂ := fun h ↦ hne (by subst h; rfl)
        have hsub := lvEmbedCopy_injective M op (n + k) i₁ heq
        obtain ⟨s₁, s₂, w, hu₁, hu₂, hface⟩ := embedCell_eq_of_ne hc hsub
        refine ⟨s₁, s₂, w, hu₁, hu₂, funext fun w' ↦ ?_⟩
        dsimp only [sideMap, embedCell]
        exact congrArg (lvEmbedCopy M op (n + k) i₁) (congrFun hface w')
      · obtain ⟨t₁, t₂, W, hv₁, hv₂, hstep⟩ := stepEmbedCopy_ne_sideVert hi heq
        obtain ⟨s₁, hu₁, hface₁⟩ := embedCell_outer_bdy hv₁
        obtain ⟨s₂, hu₂, hface₂⟩ := embedCell_outer_bdy hv₂
        refine ⟨s₁, s₂, ((bdySplit M op n k).symm W).2, hu₁, hu₂, funext fun w' ↦ ?_⟩
        dsimp only [sideMap, embedCell]
        rw [lvEmbedCopy_def, lvEmbedCopy_def, hface₁ w', hface₂ w']
        exact hstep _

/-- Quotient-free type of level-`n` boundary blocks inside `LVVert M op (n + k)`. -/
@[expose] def Block (M : ℕ) (op : ℕ → StepKind) (n k : ℕ) : Type :=
  { B : Fin (lvBdySize M op n) → LVVert M op (n + k) //
    ∃ (c : CellIdx M op n k) (s : Bool), sideMap M op n c s = B }

/-- Left boundary block of a level-`n` subcell `c`. -/
@[expose] def leftBlock (M : ℕ) (op : ℕ → StepKind) (n : ℕ) {k : ℕ} (c : CellIdx M op n k) :
    Block M op n k :=
  ⟨sideMap M op n c false, c, false, rfl⟩

/-- Right boundary block of a level-`n` subcell `c`. -/
@[expose] def rightBlock (M : ℕ) (op : ℕ → StepKind) (n : ℕ) {k : ℕ} (c : CellIdx M op n k) :
    Block M op n k :=
  ⟨sideMap M op n c true, c, true, rfl⟩

/-- Left and right boundary blocks of the same subcell are always distinct. -/
theorem leftBlock_ne_rightBlock {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) {k : ℕ}
    (c : CellIdx M op n k) : leftBlock M op n c ≠ rightBlock M op n c := by
  intro h
  have h0 : embedCell M op n c (lvLeft ⟨0, lvBdySize_pos hM op n⟩) =
      embedCell M op n c (lvRight ⟨0, lvBdySize_pos hM op n⟩) :=
    congrFun (congrArg Subtype.val h) ⟨0, lvBdySize_pos hM op n⟩
  have hinj := embedCell_injective M op n c h0
  exact lvLeft_ne_lvRight _ _ hinj

/-- **Block incidence bound**: at most `2 * M` level-`n` subcells touch any given boundary block. -/
theorem card_cells_touching_block_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (B : Block M op n k) :
    (@Finset.filter (CellIdx M op n k)
      (fun c ↦ leftBlock M op n c = B ∨ rightBlock M op n c = B)
      (Classical.decPred _) Finset.univ).card ≤ 2 * M := by
  classical
  let w₀ : Fin (lvBdySize M op n) := ⟨0, lvBdySize_pos hM op n⟩
  let v₀ : LVVert M op (n + k) := B.1 w₀
  let S : Finset (CellIdx M op n k) :=
    @Finset.filter (CellIdx M op n k)
      (fun c ↦ leftBlock M op n c = B ∨ rightBlock M op n c = B)
      (Classical.decPred _) Finset.univ
  have hreal : (S.card : ℝ) ≤ (2 * M : ℝ) := by
    have hdeg_sum := lvDeg_sum_add M op n k (fun x ↦ if x = v₀ then (1 : ℝ) else 0)
    have hlhs : (∑ x : LVVert M op (n + k),
        (if x = v₀ then (1 : ℝ) else 0) * lvDeg M op (n + k) x) = lvDeg M op (n + k) v₀ := by
      simp
    have hcell : ∀ c ∈ S, (1 : ℝ) ≤
        ∑ u : LVVert M op n, (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) *
          lvDeg M op n u := by
      intro c hc
      rcases ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ c).mp hc).2 with hL | hR
      · have hval : embedCell M op n c (lvLeft w₀) = v₀ :=
          congrFun (congrArg Subtype.val hL) w₀
        calc (1 : ℝ) = (if embedCell M op n c (lvLeft w₀) = v₀ then (1 : ℝ) else 0) *
                lvDeg M op n (lvLeft w₀) := by
              rw [ite_eq_left hval, (lvDeg_bdy_eq_one M op n).1 w₀, mul_one]
          _ ≤ ∑ u : LVVert M op n,
                (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u :=
              Finset.single_le_sum (f := fun u : LVVert M op n ↦
                (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u)
                (fun u _ ↦ mul_nonneg (by split_ifs <;> norm_num)
                  (by linarith [(lvDeg_bounds hM op n u).1])) (Finset.mem_univ (lvLeft w₀))
      · have hval : embedCell M op n c (lvRight w₀) = v₀ :=
          congrFun (congrArg Subtype.val hR) w₀
        calc (1 : ℝ) = (if embedCell M op n c (lvRight w₀) = v₀ then (1 : ℝ) else 0) *
                lvDeg M op n (lvRight w₀) := by
              rw [ite_eq_left hval, (lvDeg_bdy_eq_one M op n).2 w₀, mul_one]
          _ ≤ ∑ u : LVVert M op n,
                (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u :=
              Finset.single_le_sum (f := fun u : LVVert M op n ↦
                (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u)
                (fun u _ ↦ mul_nonneg (by split_ifs <;> norm_num)
                  (by linarith [(lvDeg_bounds hM op n u).1])) (Finset.mem_univ (lvRight w₀))
    have hle : (S.card : ℝ) ≤ ∑ c : CellIdx M op n k, ∑ u : LVVert M op n,
        (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u := by
      calc (S.card : ℝ) = ∑ _c ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ S, ∑ u : LVVert M op n,
              (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u :=
            Finset.sum_le_sum hcell
        _ ≤ ∑ c : CellIdx M op n k, ∑ u : LVVert M op n,
              (if embedCell M op n c u = v₀ then (1 : ℝ) else 0) * lvDeg M op n u :=
            Finset.sum_le_univ_sum_of_nonneg fun c ↦
              Finset.sum_nonneg fun u _ ↦ mul_nonneg (by split_ifs <;> norm_num)
                (by linarith [(lvDeg_bounds hM op n u).1])
    have hdeg_ub := (lvDeg_bounds hM op (n + k) v₀).2
    linarith
  exact_mod_cast hreal

private noncomputable def distToSide {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (s : Bool)
    (u : LVVert M op n) : ℕ :=
  (Finset.univ.image (fun w : Fin (lvBdySize M op n) ↦
    (lvGraph M op n).dist u (sideVert s w))).min'
    (Finset.image_nonempty.mpr ⟨⟨0, lvBdySize_pos hM op n⟩, Finset.mem_univ _⟩)

private lemma distToSide_self {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (s : Bool)
    (w : Fin (lvBdySize M op n)) :
    distToSide hM op n s (sideVert s w) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hmem : (0 : ℕ) ∈ Finset.univ.image (fun w' : Fin (lvBdySize M op n) ↦
      (lvGraph M op n).dist (sideVert s w) (sideVert s w')) :=
    Finset.mem_image.mpr ⟨w, Finset.mem_univ _, SimpleGraph.dist_self⟩
  exact Finset.min'_le _ _ hmem

private lemma distToSide_opp_ge {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (s : Bool)
    (w : Fin (lvBdySize M op n)) :
    2 ^ n ≤ distToSide hM op n s (sideVert (!s) w) := by
  rw [distToSide, Finset.le_min'_iff]
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨w', _, rfl⟩
  cases s
  · simpa [sideVert_true, sideVert_false, SimpleGraph.dist_comm] using
      lvGraph_dist_left_right_ge hM op n w' w
  · simpa [sideVert_true, sideVert_false] using lvGraph_dist_left_right_ge hM op n w w'

private lemma distToSide_lip {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (s : Bool)
    {u v : LVVert M op n} (hadj : lvAdj M op n u v) :
    distToSide hM op n s v ≤ distToSide hM op n s u + 1 := by
  have hmem : distToSide hM op n s u ∈ Finset.univ.image (fun w : Fin (lvBdySize M op n) ↦
      (lvGraph M op n).dist u (sideVert s w)) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
  have hle : distToSide hM op n s v ≤ (lvGraph M op n).dist v (sideVert s w) :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)
  have htri := (lvGraph_connected hM op n).dist_triangle (u := v) (v := u) (w := sideVert s w)
  have h1 : (lvGraph M op n).dist v u = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (lvAdj_symm hadj)
  omega

/-- Local cell barrier value determined by the `good` flags of the left and right boundary faces. -/
noncomputable def cellBarrierLocal {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (gL gR : Bool) (u : LVVert M op n) : ℕ :=
  match gL, gR with
  | true, true => 0
  | true, false => min (2 ^ n) (distToSide hM op n false u)
  | false, true => min (2 ^ n) (distToSide hM op n true u)
  | false, false => 2 ^ n

private lemma cellBarrierLocal_side {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (gL gR s : Bool) (w : Fin (lvBdySize M op n)) :
    cellBarrierLocal hM op n gL gR (sideVert s w) =
      if (if s then gR else gL) then 0 else 2 ^ n := by
  cases s <;> cases gL <;> cases gR <;> simp only [cellBarrierLocal, Bool.false_eq_true, ↓reduceIte]
  · exact Nat.min_eq_left (distToSide_opp_ge hM op n true w)
  · rw [distToSide_self]; exact Nat.min_eq_right (Nat.zero_le _)
  · rw [distToSide_self]; exact Nat.min_eq_right (Nat.zero_le _)
  · exact Nat.min_eq_left (distToSide_opp_ge hM op n false w)

private lemma cellBarrierLocal_lip {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (gL gR : Bool) {u v : LVVert M op n} (hadj : lvAdj M op n u v) :
    cellBarrierLocal hM op n gL gR v ≤ cellBarrierLocal hM op n gL gR u + 1 := by
  cases gL <;> cases gR <;> simp only [cellBarrierLocal]
  · omega
  · have h := distToSide_lip hM op n true hadj; omega
  · have h := distToSide_lip hM op n false hadj; omega
  · omega

/-- 1-Lipschitz cell-level barrier function on `LVVert M op (n + k)` vanishing on cells with both
boundary blocks marked `good` and equal to `2 ^ n` on cells with neither boundary block marked
`good`. -/
noncomputable def cellBarrier {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (good : Block M op n k → Bool) (x : LVVert M op (n + k)) : ℕ :=
  let h := embedCell_surj hM op n k x
  let c := Classical.choose h
  let u := Classical.choose (Classical.choose_spec h)
  cellBarrierLocal hM op n (good (leftBlock M op n c)) (good (rightBlock M op n c)) u

/-- Formula for `cellBarrier` on any embedded level-`n` subcell. -/
theorem cellBarrier_embedCell {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (good : Block M op n k → Bool) (c : CellIdx M op n k) (u : LVVert M op n) :
    cellBarrier hM op n k good (embedCell M op n c u) =
      cellBarrierLocal hM op n (good (leftBlock M op n c)) (good (rightBlock M op n c)) u := by
  have hwell : ∀ (c' : CellIdx M op n k) (u' : LVVert M op n),
      embedCell M op n c' u' = embedCell M op n c u →
      cellBarrierLocal hM op n (good (leftBlock M op n c')) (good (rightBlock M op n c')) u' =
        cellBarrierLocal hM op n (good (leftBlock M op n c)) (good (rightBlock M op n c)) u := by
    intro c' u' heq
    by_cases hcc : c' = c
    · subst hcc
      have hu : u' = u := embedCell_injective M op n c' heq
      subst hu
      rfl
    · obtain ⟨s', s, w, hu', hu, hface⟩ := embedCell_eq_of_ne hcc heq
      rw [hu', hu, cellBarrierLocal_side, cellBarrierLocal_side]
      have hblk : (if s' then rightBlock M op n c' else leftBlock M op n c') =
          (if s then rightBlock M op n c else leftBlock M op n c) := by
        apply Subtype.ext
        cases s' <;> cases s <;> exact hface
      have hval : (if s' then good (rightBlock M op n c') else good (leftBlock M op n c')) =
          (if s then good (rightBlock M op n c) else good (leftBlock M op n c)) := by
        cases s' <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hblk ⊢ <;>
          exact congrArg good hblk
      rw [hval]
  exact hwell _ _ (Classical.choose_spec (Classical.choose_spec
    (embedCell_surj hM op n k (embedCell M op n c u))))

/-- `cellBarrier` is 1-Lipschitz with respect to graph distance in `lvGraph M op (n + k)`. -/
theorem cellBarrier_le_add_dist {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (good : Block M op n k → Bool) (x y : LVVert M op (n + k)) :
    cellBarrier hM op n k good y ≤
      cellBarrier hM op n k good x + (lvGraph M op (n + k)).dist x y := by
  have hreach : (lvGraph M op (n + k)).Reachable x y :=
    (lvGraph_connected hM op (n + k)).preconnected x y
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  clear hp hreach
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    obtain ⟨c, u, v, huv, ha, hb⟩ := (lvAdj_add_iff (k := k)).mp hab
    have hstep : cellBarrier hM op n k good b ≤ cellBarrier hM op n k good a + 1 := by
      rw [ha, hb, cellBarrier_embedCell, cellBarrier_embedCell]
      exact cellBarrierLocal_lip hM op n _ _ huv
    have hlen : (SimpleGraph.Walk.cons hab q).length = q.length + 1 := rfl
    omega

/-- Any level-`n` subcell `c` containing a vertex at distance strictly less than `2 ^ n` from a
vertex of cell `c₀` must share a boundary block with `c₀`. -/
theorem touching_cell_of_dist_lt {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (c₀ c : CellIdx M op n k) (u₀ u : LVVert M op n)
    (hdist : (lvGraph M op (n + k)).dist (embedCell M op n c₀ u₀) (embedCell M op n c u) < 2 ^ n) :
    leftBlock M op n c = leftBlock M op n c₀ ∨
      leftBlock M op n c = rightBlock M op n c₀ ∨
      rightBlock M op n c = leftBlock M op n c₀ ∨
      rightBlock M op n c = rightBlock M op n c₀ := by
  let good : Block M op n k → Bool := fun B ↦
    @decide (B = leftBlock M op n c₀ ∨ B = rightBlock M op n c₀) (Classical.propDecidable _)
  have hbar_x : cellBarrier hM op n k good (embedCell M op n c₀ u₀) = 0 := by
    rw [cellBarrier_embedCell]
    have hL : good (leftBlock M op n c₀) = true := by simp [good]
    have hR : good (rightBlock M op n c₀) = true := by simp [good]
    rw [hL, hR]; rfl
  have hbar_y := cellBarrier_le_add_dist hM op n k good
    (embedCell M op n c₀ u₀) (embedCell M op n c u)
  rw [hbar_x, zero_add, cellBarrier_embedCell] at hbar_y
  by_contra hnone
  push Not at hnone
  have hL : good (leftBlock M op n c) = false := by
    simp [good, hnone.1, hnone.2.1]
  have hR : good (rightBlock M op n c) = false := by
    simp [good, hnone.2.2.1, hnone.2.2.2]
  rw [hL, hR] at hbar_y
  dsimp only [cellBarrierLocal] at hbar_y
  omega

/-- Any vertex `y` at distance strictly less than `2 ^ n` from a cell `c₀` lies in some level-`n`
subcell sharing a boundary block with `c₀`. -/
theorem exists_touching_cell_of_dist_lt {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (c₀ : CellIdx M op n k) (u₀ : LVVert M op n) (y : LVVert M op (n + k))
    (hdist : (lvGraph M op (n + k)).dist (embedCell M op n c₀ u₀) y < 2 ^ n) :
    ∃ (c : CellIdx M op n k) (u : LVVert M op n),
      embedCell M op n c u = y ∧
      (leftBlock M op n c = leftBlock M op n c₀ ∨
       leftBlock M op n c = rightBlock M op n c₀ ∨
       rightBlock M op n c = leftBlock M op n c₀ ∨
       rightBlock M op n c = rightBlock M op n c₀) := by
  obtain ⟨c, u, rfl⟩ := embedCell_surj hM op n k y
  exact ⟨c, u, rfl, touching_cell_of_dist_lt hM op n k c₀ c u₀ u hdist⟩

/-- Piecewise harmonic interpolation on `LVVert M op (n + k)` extending boundary-block values
`val : Block M op n k → ℝ` across every level-`n` subcell using `lvHarm M op n`. -/
noncomputable def cellInterp {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (val : Block M op n k → ℝ) (x : LVVert M op (n + k)) : ℝ :=
  let h := embedCell_surj hM op n k x
  let c := Classical.choose h
  let u := Classical.choose (Classical.choose_spec h)
  val (leftBlock M op n c) +
    (val (rightBlock M op n c) - val (leftBlock M op n c)) * lvHarm M op n u

/-- Exact cell-wise formula for `cellInterp`. -/
theorem cellInterp_embedCell {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (val : Block M op n k → ℝ) (c : CellIdx M op n k) (u : LVVert M op n) :
    cellInterp hM op n k val (embedCell M op n c u) =
      val (leftBlock M op n c) +
        (val (rightBlock M op n c) - val (leftBlock M op n c)) * lvHarm M op n u := by
  have hwell : ∀ (c' : CellIdx M op n k) (u' : LVVert M op n),
      embedCell M op n c' u' = embedCell M op n c u →
      val (leftBlock M op n c') +
          (val (rightBlock M op n c') - val (leftBlock M op n c')) * lvHarm M op n u' =
        val (leftBlock M op n c) +
          (val (rightBlock M op n c) - val (leftBlock M op n c)) * lvHarm M op n u := by
    intro c' u' heq
    by_cases hcc : c' = c
    · subst hcc
      have hu : u' = u := embedCell_injective M op n c' heq
      subst hu
      rfl
    · obtain ⟨s', s, w, hu', hu, hface⟩ := embedCell_eq_of_ne hcc heq
      rw [hu', hu]
      have hblk : (if s' then rightBlock M op n c' else leftBlock M op n c') =
          (if s then rightBlock M op n c else leftBlock M op n c) := by
        apply Subtype.ext
        cases s' <;> cases s <;> exact hface
      cases s' <;> cases s <;>
        simp only [sideVert_false, sideVert_true, Bool.false_eq_true, ↓reduceIte,
          lvHarm_left, lvHarm_right] at hblk ⊢ <;>
        rw [hblk] <;> ring
  exact hwell _ _ (Classical.choose_spec (Classical.choose_spec
    (embedCell_surj hM op n k (embedCell M op n c u))))

end MultiScaleTiling

/-! ### Section 2: Direct-Limit Infinite Laakso–Vicsek Graph -/

section DirectLimitGraph

/-- Stepwise embedding on the disjoint union `Σ n, LVVert M op n`. -/
def lvEmbSigma (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) :
    (Σ n : ℕ, LVVert M op n) → (Σ n : ℕ, LVVert M op n) :=
  fun ⟨n, u⟩ ↦ ⟨n + 1, lvEmb M hM op n u⟩

/-- Iterated canonical embedding `LVVert M op n → LVVert M op (n + k)`. -/
def lvEmbIter (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    (k : ℕ) → LVVert M op n → LVVert M op (n + k)
  | 0, u => u
  | k + 1, u => lvEmb M hM op (n + k) (lvEmbIter M hM op n k u)

/-- Iterated graph retraction `LVVert M op (n + k) → LVVert M op n`. -/
def lvFoldIter (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    (k : ℕ) → LVVert M op (n + k) → LVVert M op n
  | 0, u => u
  | k + 1, u => lvFoldIter M op n k (lvFold M op (n + k) u)

private def lvCast {M : ℕ} {op : ℕ → StepKind} {m n : ℕ} (h : m = n)
    (u : LVVert M op m) : LVVert M op n := h ▸ u

private lemma lvCast_adj {M : ℕ} {op : ℕ → StepKind} {m n : ℕ} (h : m = n)
    {u v : LVVert M op m} :
    lvAdj M op n (lvCast h u) (lvCast h v) ↔ lvAdj M op m u v := by
  subst h; rfl

private lemma lvCast_ne_lvRight {M : ℕ} {op : ℕ → StepKind} {m n : ℕ} (h : m = n)
    {u : LVVert M op m} (hu : ∀ W, u ≠ lvRight W) (W : Fin (lvBdySize M op n)) :
    lvCast h u ≠ lvRight W := by
  subst h; exact hu W

private lemma lvDeg_lvCast {M : ℕ} {op : ℕ → StepKind} {m n : ℕ} (h : m = n)
    (u : LVVert M op m) :
    lvDeg M op n (lvCast h u) = lvDeg M op m u := by
  subst h; rfl

private lemma lvEmb_lvCast {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {m n : ℕ} (h : m = n)
    (u : LVVert M op m) :
    lvEmb M hM op n (lvCast h u) = lvCast (congrArg (· + 1) h) (lvEmb M hM op m u) := by
  subst h; rfl

private lemma lvEmbIter_add {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {n : ℕ}
    (k₁ : ℕ) : ∀ (k₂ : ℕ) (u : LVVert M op n),
      lvEmbIter M hM op (n + k₁) k₂ (lvEmbIter M hM op n k₁ u) =
        lvCast (Nat.add_assoc n k₁ k₂).symm (lvEmbIter M hM op n (k₁ + k₂) u)
  | 0, _ => rfl
  | k₂ + 1, u => by
      dsimp only [lvEmbIter]
      rw [lvEmbIter_add k₁ k₂ u, lvEmb_lvCast]
      rfl

theorem lvEmbSigma_iterate (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (u : LVVert M op n),
      (lvEmbSigma M hM op)^[k] ⟨n, u⟩ = ⟨n + k, lvEmbIter M hM op n k u⟩
  | 0, _ => rfl
  | k + 1, u => by
      rw [Function.iterate_succ_apply', lvEmbSigma_iterate M hM op n k u]
      rfl

theorem lvEmbIter_injective (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∀ k : ℕ, Function.Injective (lvEmbIter M hM op n k)
  | 0 => Function.injective_id
  | k + 1 => (lvEmb_injective M hM op (n + k)).comp (lvEmbIter_injective M hM op n k)

theorem lvFoldIter_lvEmbIter (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (u : LVVert M op n), lvFoldIter M op n k (lvEmbIter M hM op n k u) = u
  | 0, _ => rfl
  | k + 1, u => by
      dsimp only [lvFoldIter, lvEmbIter]
      rw [lvFold_lvEmb M hM op (n + k), lvFoldIter_lvEmbIter M hM op n k u]

theorem lvFoldIter_adj {M : ℕ} {op : ℕ → StepKind} {n : ℕ} :
    ∀ {k : ℕ} {u v : LVVert M op (n + k)},
      lvAdj M op (n + k) u v → lvAdj M op n (lvFoldIter M op n k u) (lvFoldIter M op n k v)
  | 0, _, _, h => h
  | k + 1, _, _, h => lvFoldIter_adj (k := k) (lvFold_adj h)

/-- The canonical embedding `lvEmb` is an induced-subgraph embedding. -/
theorem lvEmb_adj_iff (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (u v : LVVert M op n) :
    lvAdj M op (n + 1) (lvEmb M hM op n u) (lvEmb M hM op n v) ↔ lvAdj M op n u v := by
  constructor
  · intro h
    have hfold := lvFold_adj h
    rwa [lvFold_lvEmb M hM op n u, lvFold_lvEmb M hM op n v] at hfold
  · intro h
    exact ⟨leftZeroCopy M hM (op n), u, v, h, rfl, rfl⟩

/-- Iterated canonical embedding is an induced-subgraph embedding. -/
theorem lvEmbIter_adj_iff (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (u v : LVVert M op n),
      lvAdj M op (n + k) (lvEmbIter M hM op n k u) (lvEmbIter M hM op n k v) ↔
        lvAdj M op n u v
  | 0, _, _ => Iff.rfl
  | k + 1, u, v =>
      (lvEmb_adj_iff M hM op (n + k) _ _).trans (lvEmbIter_adj_iff M hM op n k u v)

/-- For any vertex `u` not on the right boundary of level `n`, every neighbor of `lvEmb u` in
level `n + 1` is already the image of a neighbor of `u` in level `n`. -/
theorem lvAdj_lvEmb_left_iff {M : ℕ} (hM : 1 ≤ M) {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} (hu : ∀ W : Fin (lvBdySize M op n), u ≠ lvRight W)
    (v : LVVert M op (n + 1)) :
    lvAdj M op (n + 1) (lvEmb M hM op n u) v ↔
      ∃ u' : LVVert M op n, lvAdj M op n u u' ∧ v = lvEmb M hM op n u' := by
  constructor
  · rintro ⟨i, a, b, hab, ha, rfl⟩
    by_cases hi : i = leftZeroCopy M hM (op n)
    · subst hi
      have hua := lvEmb_injective M hM op n ha
      subst hua
      exact ⟨b, hab, rfl⟩
    · obtain ⟨_, _, w, hmid⟩ := lvEmbedCopy_eq_of_ne (Ne.symm hi) ha
      exact (hu w ((lvEmb_eq_lvMid_iff hM).mp hmid)).elim
  · rintro ⟨u', hab, rfl⟩
    exact (lvEmb_adj_iff M hM op n u u').mpr hab

/-- For any vertex `u` not on the right boundary of level `n`, its degree stabilizes permanently
under `lvEmb`. -/
theorem lvDeg_lvEmb_of_ne_lvRight {M : ℕ} (hM : 1 ≤ M) {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} (hu : ∀ W : Fin (lvBdySize M op n), u ≠ lvRight W) :
    lvDeg M op (n + 1) (lvEmb M hM op n u) = lvDeg M op n u := by
  rw [lvDeg_def, lvDeg_def]
  have hcard : (Finset.univ.filter fun u' : LVVert M op n ↦ lvAdj M op n u u').card =
      (Finset.univ.filter fun v : LVVert M op (n + 1) ↦
        lvAdj M op (n + 1) (lvEmb M hM op n u) v).card := by
    refine Finset.card_bij (fun u' _ ↦ lvEmb M hM op n u') ?_ ?_ ?_
    · intro u' hu'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (lvEmb_adj_iff M hM op n u u').mpr (Finset.mem_filter.mp hu').2⟩
    · intro a _ b _ hab
      exact lvEmb_injective M hM op n hab
    · intro v hv
      obtain ⟨u', hu', rfl⟩ := (lvAdj_lvEmb_left_iff hM hu v).mp (Finset.mem_filter.mp hv).2
      exact ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, rfl⟩
  have h1 : (∑ v : LVVert M op (n + 1),
      if lvAdj M op (n + 1) (lvEmb M hM op n u) v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun v : LVVert M op (n + 1) ↦
        lvAdj M op (n + 1) (lvEmb M hM op n u) v).card : ℝ) := by
    rw [Finset.sum_boole]
  have h2 : (∑ u' : LVVert M op n, if lvAdj M op n u u' then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun u' : LVVert M op n ↦ lvAdj M op n u u').card : ℝ) := by
    rw [Finset.sum_boole]
  rw [h1, h2]
  exact_mod_cast hcard.symm

/-- Direct-limit equivalence relation on `Σ n, LVVert M op n`. -/
def infRel (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind)
    (a b : Σ n : ℕ, LVVert M op n) : Prop :=
  ∃ k₁ k₂ : ℕ, (lvEmbSigma M hM op)^[k₁] a = (lvEmbSigma M hM op)^[k₂] b

/-- Setoid defining the direct-limit vertex set `InfVert M hM op`. -/
def infSetoid (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) :
    Setoid (Σ n : ℕ, LVVert M op n) where
  r := infRel M hM op
  iseqv :=
    { refl := fun _ ↦ ⟨0, 0, rfl⟩
      symm := fun ⟨k₁, k₂, h⟩ ↦ ⟨k₂, k₁, h.symm⟩
      trans := fun {a b c} ⟨k₁, k₂, h₁⟩ ⟨j₁, j₂, h₂⟩ ↦ by
        refine ⟨j₁ + k₁, k₂ + j₂, ?_⟩
        rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply, Nat.add_comm j₁ k₂,
          Function.iterate_add_apply, h₂, ← Function.iterate_add_apply] }

/-- Vertex type of the infinite direct-limit Laakso–Vicsek graph. -/
def InfVert (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) : Type :=
  Quotient (infSetoid M hM op)

/-- Canonical inclusion `LVVert M op n → InfVert M hM op`. -/
def toInf (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op n) :
    InfVert M hM op :=
  Quotient.mk (infSetoid M hM op) ⟨n, u⟩

private lemma toInf_lvCast {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {m n : ℕ}
    (h : m = n) (u : LVVert M op m) :
    toInf M hM op n (lvCast h u) = toInf M hM op m u := by
  subst h; rfl

@[simp] theorem toInf_lvEmb (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (u : LVVert M op n) :
    toInf M hM op (n + 1) (lvEmb M hM op n u) = toInf M hM op n u :=
  Quotient.sound ⟨0, 1, rfl⟩

theorem toInf_lvEmbIter (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∀ (k : ℕ) (u : LVVert M op n),
      toInf M hM op (n + k) (lvEmbIter M hM op n k u) = toInf M hM op n u
  | 0, _ => rfl
  | k + 1, u =>
      (toInf_lvEmb M hM op (n + k) _).trans (toInf_lvEmbIter M hM op n k u)

theorem toInf_injective (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    Function.Injective (toInf M hM op n) := by
  intro u v h
  obtain ⟨k₁, k₂, heq⟩ := Quotient.exact h
  rw [lvEmbSigma_iterate, lvEmbSigma_iterate] at heq
  have hk : k₁ = k₂ := Nat.add_left_cancel (congrArg Sigma.fst heq)
  subst hk
  have hu : lvEmbIter M hM op n k₁ u = lvEmbIter M hM op n k₁ v :=
    eq_of_heq (Sigma.mk.inj heq).2
  exact lvEmbIter_injective M hM op n k₁ hu

theorem exists_rep_toInf {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} (x : InfVert M hM op) :
    ∃ (n : ℕ) (u : LVVert M op n), x = toInf M hM op n u := by
  refine Quotient.inductionOn x fun ⟨n, u⟩ ↦ ⟨n, u, rfl⟩

theorem exists_common_level {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind}
    (x y : InfVert M hM op) :
    ∃ (n : ℕ) (u v : LVVert M op n),
      x = toInf M hM op n u ∧ y = toInf M hM op n v := by
  obtain ⟨n₁, u₁, rfl⟩ := exists_rep_toInf x
  obtain ⟨n₂, u₂, rfl⟩ := exists_rep_toInf y
  exact ⟨n₁ + n₂, lvEmbIter M hM op n₁ n₂ u₁,
    lvCast (Nat.add_comm n₂ n₁) (lvEmbIter M hM op n₂ n₁ u₂),
    (toInf_lvEmbIter M hM op n₁ n₂ u₁).symm,
    by rw [toInf_lvCast, toInf_lvEmbIter]⟩

/-- Direct-limit adjacency relation on `InfVert M hM op`. -/
def infAdj {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} (x y : InfVert M hM op) : Prop :=
  ∃ (n : ℕ) (u v : LVVert M op n),
    lvAdj M op n u v ∧ x = toInf M hM op n u ∧ y = toInf M hM op n v

theorem infAdj_toInf_iff (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (u v : LVVert M op n) :
    infAdj (toInf M hM op n u) (toInf M hM op n v) ↔ lvAdj M op n u v := by
  constructor
  · rintro ⟨m, a, b, hab, hx, hy⟩
    by_cases hnm : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [← toInf_lvEmbIter M hM op n k u] at hx
      rw [← toInf_lvEmbIter M hM op n k v] at hy
      have ha := toInf_injective M hM op (n + k) hx
      have hb := toInf_injective M hM op (n + k) hy
      subst ha; subst hb
      exact (lvEmbIter_adj_iff M hM op n k u v).mp hab
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hnm)
      rw [← toInf_lvEmbIter M hM op m k a] at hx
      rw [← toInf_lvEmbIter M hM op m k b] at hy
      have hu := toInf_injective M hM op (m + k) hx
      have hv := toInf_injective M hM op (m + k) hy
      subst hu; subst hv
      exact (lvEmbIter_adj_iff M hM op m k a b).mpr hab
  · intro h
    exact ⟨n, u, v, h, rfl, rfl⟩

theorem infAdj_symm {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {x y : InfVert M hM op}
    (h : infAdj x y) : infAdj y x := by
  rcases h with ⟨n, u, v, hab, rfl, rfl⟩
  exact ⟨n, v, u, lvAdj_symm hab, rfl, rfl⟩

theorem infAdj_irrefl {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} (x : InfVert M hM op) :
    ¬ infAdj x x := by
  obtain ⟨n, u, rfl⟩ := exists_rep_toInf x
  rw [infAdj_toInf_iff]
  exact lvAdj_irrefl u

private lemma lvEmbIter_ne_lvRight {M : ℕ} (hM : 1 ≤ M) {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} (hu : ∀ W, u ≠ lvRight W) :
    ∀ (k : ℕ) (W : Fin (lvBdySize M op (n + k))), lvEmbIter M hM op n k u ≠ lvRight W
  | 0, W => hu W
  | k + 1, W => lvEmb_ne_lvRight M hM op (n + k) _ W

private lemma lvAdj_lvEmbIter_left_iff {M : ℕ} (hM : 1 ≤ M) {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} (hu : ∀ W, u ≠ lvRight W) :
    ∀ (k : ℕ) (v : LVVert M op (n + k)),
      lvAdj M op (n + k) (lvEmbIter M hM op n k u) v ↔
        ∃ u' : LVVert M op n, lvAdj M op n u u' ∧ v = lvEmbIter M hM op n k u'
  | 0, _ => ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩
  | k + 1, v => by
      change lvAdj M op ((n + k) + 1) (lvEmb M hM op (n + k) (lvEmbIter M hM op n k u)) v ↔ _
      rw [lvAdj_lvEmb_left_iff hM (lvEmbIter_ne_lvRight hM hu k) v]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨u', hu', rfl⟩ := (lvAdj_lvEmbIter_left_iff hM hu k w).mp hw
        exact ⟨u', hu', rfl⟩
      · rintro ⟨u', hu', rfl⟩
        exact ⟨lvEmbIter M hM op n k u',
          (lvAdj_lvEmbIter_left_iff hM hu k _).mpr ⟨u', hu', rfl⟩, rfl⟩

/-- If `u : LVVert M op n` does not lie on the right boundary, then EVERY neighbor of `toInf n u`
in `InfVert M hM op` already lies in level `n`. -/
theorem infAdj_toInf_left_iff {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} (hu : ∀ W : Fin (lvBdySize M op n), u ≠ lvRight W)
    (y : InfVert M hM op) :
    infAdj (toInf M hM op n u) y ↔
      ∃ u' : LVVert M op n, lvAdj M op n u u' ∧ y = toInf M hM op n u' := by
  constructor
  · intro hadj
    obtain ⟨m, v, rfl⟩ := exists_rep_toInf y
    by_cases hnm : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [← toInf_lvEmbIter M hM op n k u, infAdj_toInf_iff] at hadj
      obtain ⟨u', hu', rfl⟩ := (lvAdj_lvEmbIter_left_iff hM hu k v).mp hadj
      exact ⟨u', hu', toInf_lvEmbIter M hM op n k u'⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hnm)
      rw [← toInf_lvEmbIter M hM op m k v, infAdj_toInf_iff] at hadj
      exact ⟨lvEmbIter M hM op m k v, hadj, (toInf_lvEmbIter M hM op m k v).symm⟩
  · rintro ⟨u', hu', rfl⟩
    exact (infAdj_toInf_iff M hM op n u u').mpr hu'

/-- Lazy unit edge-weight kernel on `InfVert M hM op`: `1` on self-loops and edges, `0`
otherwise. -/
noncomputable def infWeight (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind)
    (x y : InfVert M hM op) : ℝ :=
  @ite _ (x = y ∨ infAdj x y) (Classical.propDecidable _) 1 0

/-- `infWeight` equals `1` on self-loops and edges. -/
lemma infWeight_eq_one_of {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind}
    {x y : InfVert M hM op} (h : x = y ∨ infAdj x y) :
    infWeight M hM op x y = 1 := by
  dsimp only [infWeight]; exact ite_eq_left h

/-- `infWeight` equals `0` off self-loops and edges. -/
lemma infWeight_eq_zero_of {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind}
    {x y : InfVert M hM op} (h : ¬ (x = y ∨ infAdj x y)) :
    infWeight M hM op x y = 0 := by
  dsimp only [infWeight]; exact ite_eq_right h

theorem infWeight_symm (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind)
    (x y : InfVert M hM op) :
    infWeight M hM op x y = infWeight M hM op y x := by
  dsimp only [infWeight]
  have hiff : (x = y ∨ infAdj x y) ↔ (y = x ∨ infAdj y x) :=
    ⟨fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun a ↦ Or.inr (infAdj_symm a)),
     fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun a ↦ Or.inr (infAdj_symm a))⟩
  by_cases h1 : x = y ∨ infAdj x y
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hiff.mpr h2))]

theorem graphAdj_infWeight_iff (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind)
    (x y : InfVert M hM op) :
    (graphAdj (infWeight M hM op)).Adj x y ↔ infAdj x y := by
  rw [graphAdj_adj_iff_of_symm (infWeight_symm M hM op)]
  dsimp only [infWeight]
  constructor
  · rintro ⟨hne, hpos⟩
    split_ifs at hpos with h
    · exact h.resolve_left hne
    · linarith
  · intro hadj
    refine ⟨fun h ↦ infAdj_irrefl x (h ▸ hadj), ?_⟩
    rw [ite_eq_left (Or.inr hadj)]
    norm_num

/-- Exact vertex weight `1 + lvDeg n u` at every vertex `toInf n u` not on the right boundary. -/
theorem vertexWeight_infWeight_toInf {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} (hu : ∀ W : Fin (lvBdySize M op n), u ≠ lvRight W) :
    vertexWeight (infWeight M hM op) (toInf M hM op n u) = 1 + lvDeg M op n u := by
  classical
  let S : Finset (InfVert M hM op) := Finset.univ.image (toInf M hM op n)
  rw [vertexWeight_def, tsum_eq_sum (s := S)]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ toInf_injective M hM op n hab)]
    have hsplit : ∑ v : LVVert M op n, infWeight M hM op (toInf M hM op n u) (toInf M hM op n v) =
        ∑ v : LVVert M op n, ((if u = v then (1 : ℝ) else 0) +
          (if lvAdj M op n u v then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [infWeight]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right (lvAdj_irrefl u), add_zero]
      · have hne : toInf M hM op n u ≠ toInf M hM op n v :=
          fun h ↦ huv (toInf_injective M hM op n h)
        rw [ite_eq_right huv, zero_add]
        by_cases hadj : lvAdj M op n u v
        · rw [ite_eq_left (Or.inr ((infAdj_toInf_iff M hM op n u v).mpr hadj)), ite_eq_left hadj]
        · rw [ite_eq_right (fun h ↦ h.elim hne fun ha ↦
            hadj ((infAdj_toInf_iff M hM op n u v).mp ha)), ite_eq_right hadj]
    rw [hsplit, Finset.sum_add_distrib, lvDeg_def]
    simp
  · intro y hy
    dsimp only [infWeight]
    refine ite_eq_right fun h ↦ hy ?_
    rcases h with rfl | hadj
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    · obtain ⟨u', _, rfl⟩ := (infAdj_toInf_left_iff hu y).mp hadj
      exact Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩

/-- Uniform bounds `2 ≤ vertexWeight x ≤ 2 * M + 1` on `InfVert M hM op`. -/
theorem vertexWeight_infWeight_bounds {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind)
    (x : InfVert M hM op) :
    2 ≤ vertexWeight (infWeight M hM op) x ∧
      vertexWeight (infWeight M hM op) x ≤ 2 * (M : ℝ) + 1 := by
  obtain ⟨n, u, rfl⟩ := exists_rep_toInf x
  rw [← toInf_lvEmb M hM op n u,
    vertexWeight_infWeight_toInf (lvEmb_ne_lvRight M hM op n u)]
  have hb := lvDeg_bounds hM op (n + 1) (lvEmb M hM op n u)
  constructor <;> linarith

/-- The infinite Laakso–Vicsek graph `(InfVert M hM op, infWeight M hM op)` is a standard
weighted graph. -/
theorem isStandardWeightedGraph_infWeight {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) :
    IsStandardWeightedGraph (infWeight M hM op) := by
  classical
  have hsymm := infWeight_symm M hM op
  have hnonneg : ∀ x y, 0 ≤ infWeight M hM op x y := fun x y ↦ by
    dsimp only [infWeight]; split_ifs <;> norm_num
  have hsum : ∀ x, Summable (infWeight M hM op x) := fun x ↦ by
    obtain ⟨n, u, rfl⟩ := exists_rep_toInf x
    rw [← toInf_lvEmb M hM op n u]
    refine summable_of_ne_finset_zero (s := Finset.univ.image (toInf M hM op (n + 1))) ?_
    intro y hy
    dsimp only [infWeight]
    refine ite_eq_right fun h ↦ hy ?_
    rcases h with rfl | hadj
    · exact Finset.mem_image.mpr ⟨lvEmb M hM op n u, Finset.mem_univ _, rfl⟩
    · obtain ⟨u', _, rfl⟩ := (infAdj_toInf_left_iff (lvEmb_ne_lvRight M hM op n u) y).mp hadj
      exact Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩
  have hvw_pos : ∀ x, 0 < vertexWeight (infWeight M hM op) x := fun x ↦ by
    linarith [(vertexWeight_infWeight_bounds hM op x).1]
  have hwg : IsWeightedGraph (infWeight M hM op) := ⟨hnonneg, hsymm, hsum, hvw_pos⟩
  have hinf : Infinite (InfVert M hM op) := by
    let f : ℕ → InfVert M hM op :=
      fun n ↦ toInf M hM op n (lvRight ⟨0, lvBdySize_pos hM op n⟩)
    refine Infinite.of_injective f ?_
    have hlt_ne : ∀ {a b : ℕ}, a < b → f a ≠ f b := by
      intro a b hlt heq
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      have hk' : b = a + (k + 1) := by omega
      subst hk'
      dsimp only [f] at heq
      rw [← toInf_lvEmbIter M hM op a (k + 1) _] at heq
      have hinj := toInf_injective M hM op (a + (k + 1)) heq
      exact lvEmb_ne_lvRight M hM op (a + k) _ ⟨0, lvBdySize_pos hM op (a + (k + 1))⟩ hinj
    intro n₁ n₂ heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact (hlt_ne hlt heq).elim
    · rfl
    · exact (hlt_ne hgt heq.symm).elim
  have hconn : (graphAdj (infWeight M hM op)).Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨n, u, v, rfl, rfl⟩ := exists_common_level x y
        obtain ⟨p⟩ := (lvGraph_connected hM op n).preconnected u v
        let hom : lvGraph M op n →g graphAdj (infWeight M hM op) :=
          { toFun := toInf M hM op n
            map_rel' := fun hadj ↦
              (graphAdj_infWeight_iff M hM op _ _).mpr ((infAdj_toInf_iff M hM op n _ _).mpr hadj) }
        exact ⟨p.map hom⟩
      nonempty := ⟨toInf M hM op 0 (lvLeft ⟨0, zero_lt_one⟩)⟩ }
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcw : HasControlledWeights (infWeight M hM op) := by
    refine ⟨2 * (M : ℝ) + 1, by linarith, fun x y hadj ↦ ?_⟩
    rw [markovKernel_def]
    have h1 : infWeight M hM op x y = 1 := by
      dsimp only [infWeight]
      exact ite_eq_left (Or.inr ((graphAdj_infWeight_iff M hM op x y).mp hadj))
    rw [h1, one_div, one_div]
    exact inv_anti₀ (hvw_pos x) (vertexWeight_infWeight_bounds hM op x).2
  have hlazy : IsUniformlyLazy (infWeight M hM op) := by
    refine ⟨1 / (2 * (M : ℝ) + 1), by positivity, fun x ↦ ?_⟩
    rw [markovKernel_def]
    have h1 : infWeight M hM op x x = 1 := by
      dsimp only [infWeight]; exact ite_eq_left (Or.inl rfl)
    rw [h1, one_div, one_div]
    exact inv_anti₀ (hvw_pos x) (vertexWeight_infWeight_bounds hM op x).2
  exact ⟨hwg, hinf, hconn, hcw, hlazy⟩

private lemma exists_walk_in_level {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind}
    {x y : InfVert M hM op} (p : (graphAdj (infWeight M hM op)).Walk x y) :
    ∀ (n : ℕ) (u v : LVVert M op n),
      x = toInf M hM op n u → y = toInf M hM op n v →
      ∃ (k : ℕ) (q : (lvGraph M op (n + k)).Walk
        (lvEmbIter M hM op n k u) (lvEmbIter M hM op n k v)),
        q.length = p.length := by
  induction p with
  | nil =>
    intro n u v hx hy
    have huv := toInf_injective M hM op n (hx.symm.trans hy)
    subst huv
    exact ⟨0, .nil, rfl⟩
  | @cons a b c hab q ih =>
    intro n u v hx hy
    obtain ⟨m, w, hw⟩ := exists_rep_toInf b
    obtain ⟨kn, hkn⟩ := Nat.exists_eq_add_of_le (le_max_left n m)
    obtain ⟨km, hkm⟩ := Nat.exists_eq_add_of_le (le_max_right n m)
    have hmn : m + km = n + kn := by omega
    let w' : LVVert M op (n + kn) := lvCast hmn (lvEmbIter M hM op m km w)
    have hbw' : b = toInf M hM op (n + kn) w' := by
      rw [toInf_lvCast, toInf_lvEmbIter, hw]
    have hab' : lvAdj M op (n + kn) (lvEmbIter M hM op n kn u) w' := by
      rw [← infAdj_toInf_iff M hM op (n + kn), toInf_lvEmbIter, ← hx, ← hbw']
      exact (graphAdj_infWeight_iff M hM op a b).mp hab
    obtain ⟨k₂, q₂, hq₂⟩ := ih (n + kn) w' (lvEmbIter M hM op n kn v)
      hbw' (by rw [hy, toInf_lvEmbIter])
    let stepAdj : (lvGraph M op (n + kn + k₂)).Adj
        (lvEmbIter M hM op (n + kn) k₂ (lvEmbIter M hM op n kn u))
        (lvEmbIter M hM op (n + kn) k₂ w') :=
      (lvEmbIter_adj_iff M hM op (n + kn) k₂ _ _).mpr hab'
    have hcastWalk : ∀ {N₁ N₂ : ℕ} (hEq : N₁ = N₂)
        {u₁ v₁ : LVVert M op N₁} {u₂ v₂ : LVVert M op N₂}
        (hu : u₁ = lvCast hEq.symm u₂) (hv : v₁ = lvCast hEq.symm v₂)
        (r : (lvGraph M op N₁).Walk u₁ v₁),
        ∃ r' : (lvGraph M op N₂).Walk u₂ v₂, r'.length = r.length := by
      intro N₁ N₂ hEq u₁ v₁ u₂ v₂ hu hv r
      subst hEq
      exact ⟨r.copy hu hv, SimpleGraph.Walk.length_copy _ _ _⟩
    obtain ⟨r', hr'⟩ := hcastWalk (Nat.add_assoc n kn k₂)
      (lvEmbIter_add kn k₂ u) (lvEmbIter_add kn k₂ v) (.cons stepAdj q₂)
    exact ⟨kn + k₂, r', by rw [hr']; simp [hq₂]⟩

/-- **Exact isometry**: the canonical inclusion `toInf M hM op n` is an isometric embedding of
`lvGraph M op n` into `(InfVert M hM op, infWeight M hM op)`. -/
theorem toInf_dist_eq (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (u v : LVVert M op n) :
    graphDist (infWeight M hM op) (toInf M hM op n u) (toInf M hM op n v) =
      (lvGraph M op n).dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := ((lvGraph_connected hM op n).preconnected u v).exists_walk_length_eq_dist
    let hom : lvGraph M op n →g graphAdj (infWeight M hM op) :=
      { toFun := toInf M hM op n
        map_rel' := fun hadj ↦
          (graphAdj_infWeight_iff M hM op _ _).mpr ((infAdj_toInf_iff M hM op n _ _).mpr hadj) }
    rw [graphDist_def, ← hp]
    exact (SimpleGraph.dist_le (p.map hom)).trans (by rw [SimpleGraph.Walk.length_map])
  · have hconn := (isStandardWeightedGraph_infWeight hM op).connected
    obtain ⟨p, hp⟩ :=
      (hconn.preconnected (toInf M hM op n u) (toInf M hM op n v)).exists_walk_length_eq_dist
    obtain ⟨k, q, hq⟩ := exists_walk_in_level p n u v rfl rfl
    let foldHom : lvGraph M op (n + k) →g lvGraph M op n :=
      { toFun := lvFoldIter M op n k
        map_rel' := fun hadj ↦ lvFoldIter_adj (k := k) hadj }
    let q' := (q.map foldHom).copy (lvFoldIter_lvEmbIter M hM op n k u)
      (lvFoldIter_lvEmbIter M hM op n k v)
    have hle := SimpleGraph.dist_le q'
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hq, hp] at hle
    rw [graphDist_def]
    exact hle

private lemma walk_stays_in_level_aux {M : ℕ} {hM : 1 ≤ M} {op : ℕ → StepKind} {m : ℕ}
    {x y : InfVert M hM op} (p : (graphAdj (infWeight M hM op)).Walk x y) :
    ∀ (a : LVVert M op (m + 1)),
      x = toInf M hM op (m + 1) a →
      lvHarm M op (m + 1) a + (p.length : ℝ) / (2 : ℝ) ^ (m + 1) < 1 →
      ∃ b : LVVert M op (m + 1),
        y = toInf M hM op (m + 1) b ∧
        ∀ W : Fin (lvBdySize M op (m + 1)), b ≠ lvRight W := by
  induction p with
  | nil =>
    intro a hx hlt
    refine ⟨a, hx, fun W hW ↦ ?_⟩
    subst hW
    rw [(lvHarm_bdy M op (m + 1) W).2] at hlt
    simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_div, add_zero] at hlt
    linarith
  | @cons u v w huv q ih =>
    intro a hx hlt
    subst hx
    have haR : ∀ W : Fin (lvBdySize M op (m + 1)), a ≠ lvRight W := by
      intro W hW; subst hW
      rw [(lvHarm_bdy M op (m + 1) W).2] at hlt
      have hnn : (0 : ℝ) ≤ ((SimpleGraph.Walk.cons huv q).length : ℝ) / (2 : ℝ) ^ (m + 1) := by
        positivity
      linarith
    have hadj : infAdj (toInf M hM op (m + 1) a) v :=
      (graphAdj_infWeight_iff M hM op _ _).mp huv
    obtain ⟨a', haa', hv⟩ := (infAdj_toInf_left_iff haR v).mp hadj
    have hlip := lvHarm_lip haa'
    have hstep : lvHarm M op (m + 1) a' ≤ lvHarm M op (m + 1) a + 1 / (2 : ℝ) ^ (m + 1) := by
      have := (abs_le.mp hlip).1; linarith
    have hlt' : lvHarm M op (m + 1) a' + (q.length : ℝ) / (2 : ℝ) ^ (m + 1) < 1 := by
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_div] at hlt
      linarith
    exact ih a' hv hlt'

/-- **Finite-level ball localization**: for any center `x₀`, scale `n`, and radius `B`, there exists
a multi-scale level `n + k` (`k ≥ 1`) containing `x₀` and the entire closed ball
`closedBall (infWeight M hM op) x₀ B`, with every ball vertex strictly off the right boundary so
that its vertex weight equals `1 + lvDeg M op (n + k)`. -/
theorem exists_level_of_closedBall {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind)
    (x₀ : InfVert M hM op) (n : ℕ) (B : ℝ) :
    ∃ (k : ℕ) (u₀ : LVVert M op (n + k)),
      x₀ = toInf M hM op (n + k) u₀ ∧
      ∀ y ∈ closedBall (infWeight M hM op) x₀ B,
        ∃ b : LVVert M op (n + k),
          y = toInf M hM op (n + k) b ∧
          (∀ W : Fin (lvBdySize M op (n + k)), b ≠ lvRight W) ∧
          vertexWeight (infWeight M hM op) y = 1 + lvDeg M op (n + k) b := by
  obtain ⟨n₀, v₀, rfl⟩ := exists_rep_toInf x₀
  let m := max (max n₀ n) (Nat.floor (max 0 B) + 1)
  have hn₀m : n₀ ≤ m := (le_max_left n₀ n).trans (le_max_left _ _)
  have hnm : n ≤ m := (le_max_right n₀ n).trans (le_max_left _ _)
  have hBm : B < (2 : ℝ) ^ m := by
    have hm1 : Nat.floor (max 0 B) + 1 ≤ m := le_max_right _ _
    have hlt1 : max 0 B < (m : ℝ) := by
      have := Nat.lt_floor_add_one (max 0 B)
      have hmR : ((Nat.floor (max 0 B) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast at hmR; linarith
    have hlt2 : (m : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    linarith [le_max_right (0 : ℝ) B]
  obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_add_of_le hn₀m
  obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le hnm
  let u₁ : LVVert M op m := lvCast hk₀.symm (lvEmbIter M hM op n₀ k₀ v₀)
  have hx₁ : toInf M hM op n₀ v₀ = toInf M hM op m u₁ := by
    rw [toInf_lvCast, toInf_lvEmbIter]
  let k := k₁ + 1
  have hnk : m + 1 = n + k := by omega
  let u₀ : LVVert M op (n + k) := lvCast hnk (lvEmb M hM op m u₁)
  refine ⟨k, u₀, by rw [toInf_lvCast, toInf_lvEmb, hx₁], ?_⟩
  intro y hy
  rw [mem_closedBall_iff, graphDist_def, hx₁, ← toInf_lvEmb M hM op m u₁] at hy
  have hconn := (isStandardWeightedGraph_infWeight hM op).connected
  obtain ⟨p, hp⟩ :=
    (hconn.preconnected (toInf M hM op (m + 1) (lvEmb M hM op m u₁)) y).exists_walk_length_eq_dist
  have hharm : lvHarm M op (m + 1) (lvEmb M hM op m u₁) ≤ 1 / 2 := by
    have hstep : ∀ (hk : StepKind),
        stepHarm (fun x ↦ lvHarm M op m (lvInt x)) hk
          (stepEmbedCopy M (lvBdySize M op m) (LVIntV M op m) hk (leftZeroCopy M hM hk) u₁) =
        lvHarm M op m u₁ / 2 := fun hk ↦ by
      cases hk
      · exact lvHarm_stepEmbedCopy M op m .series false u₁
      · exact lvHarm_stepEmbedCopy M op m .parallel (false, ⟨0, hM⟩) u₁
      · exact lvHarm_stepEmbedCopy M op m .branch (Sum.inl false) u₁
    have heq : lvHarm M op (m + 1) (lvEmb M hM op m u₁) = lvHarm M op m u₁ / 2 := hstep (op m)
    linarith [(lvHarm_bounds M op m u₁).2]
  have hdiv : (p.length : ℝ) / (2 : ℝ) ^ (m + 1) < 1 / 2 := by
    have hpR : (p.length : ℝ) < (2 : ℝ) ^ m := by
      rw [hp]; exact lt_of_le_of_lt hy hBm
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ) < 2), pow_succ]
    linarith
  obtain ⟨b, rfl, hbR⟩ := walk_stays_in_level_aux p (lvEmb M hM op m u₁) rfl (by linarith)
  refine ⟨lvCast hnk b, (toInf_lvCast hnk b).symm, lvCast_ne_lvRight hnk hbR, ?_⟩
  rw [vertexWeight_infWeight_toInf hbR, lvDeg_lvCast]

end DirectLimitGraph

end PaperLib.ProbabilityTheory.WeightedGraphWalk
