module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TileFrame
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Forcing Arbitrary Finite Clique Minors from a Tile-Stage Builder

This module proves that if a locally finite, vertex-transitive, one-ended simple graph `G` admits
a `TileStage` builder on every cofinal `(2 * m + 1) * (2 * S + 3)`-ray comb system (for `S ≥ 1`),
then `G` contains `K_m` as a minor for every `m : ℕ`.

The argument combines:
1. `SimpleGraph.exists_hasCliqueMinor_or_cofinal_combRays` (from `HalinGridStar`),
2. Sequential construction of `(2 * m + 2) * routeBudget m` mutually separated routing-and-tile
   blocks via `exists_combLayer_chain` and the `TileStage` builder,
3. Pigeonhole over the `2 * m + 2` possible exit columns `Option (Fin (2 * m + 1))` followed by
   ray-reversal (`revRays`, `CombLayer.reverse`, `TileStage.reverseLeftJump`) for left jumps,
4. Collision-free horizontal track routing (`shiftPos`, `shiftPos_disjoint_interval`) and the
   universal pairwise-meeting move schedule (`exists_moveSchedule`) to assemble `m` pairwise
   disjoint, pairwise adjacent connected branch sets witnessing `G.HasCliqueMinor m`.

## Main declarations

* `SimpleGraph.forall_hasCliqueMinor_of_tileStage_builder`
-/

@[expose] public section

namespace SimpleGraph

universe u

section Helpers

variable {V : Type u}

/-- Every intermediate position map `shiftPos a b step` (`step ≤ 2 * m`) is strictly monotone when
`a` and `b` are strictly monotone. -/
private lemma shiftPos_strictMono {m K : ℕ} {a b : Fin m → Fin K}
    (ha : StrictMono a) (hb : StrictMono b) :
    ∀ step ≤ 2 * m, StrictMono (shiftPos a b step) := by
  intro step
  induction step with
  | zero =>
    intro _ i j hij
    simpa [shiftPos_zero] using ha hij
  | succ s ih =>
    intro hs i j hij
    have hs_lt : s < 2 * m := by omega
    have ih_mono : StrictMono (shiftPos a b s) := ih (by omega)
    let act := shiftActiveIdx s hs_lt
    by_cases hi : i = act
    · subst hi
      have hj_ne : j ≠ act := ne_of_gt hij
      rw [shiftPos_step_eq_of_ne a b hs_lt hj_ne]
      have hdisj := shiftPos_disjoint_interval ha hb hs_lt hj_ne
      dsimp only at hdisj
      have hlt_s : shiftPos a b s act < shiftPos a b s j := ih_mono hij
      rcases hdisj with hlt | hgt
      · exact absurd (lt_of_lt_of_le hlt (min_le_left _ _)) (not_lt_of_gt hlt_s)
      · exact lt_of_le_of_lt (le_max_right _ _) hgt
    · by_cases hj : j = act
      · subst hj
        rw [shiftPos_step_eq_of_ne a b hs_lt hi]
        have hdisj := shiftPos_disjoint_interval ha hb hs_lt hi
        dsimp only at hdisj
        have hlt_s : shiftPos a b s i < shiftPos a b s act := ih_mono hij
        rcases hdisj with hlt | hgt
        · exact lt_of_lt_of_le hlt (min_le_right _ _)
        · exact absurd (lt_of_le_of_lt (le_max_left _ _) hgt) (not_lt_of_gt hlt_s)
      · rw [shiftPos_step_eq_of_ne a b hs_lt hi, shiftPos_step_eq_of_ne a b hs_lt hj]
        exact ih_mono hij

private lemma raySeg_subset_horizInterval {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i j c : Fin K} (hic : i.1 ≤ c.1) (hcj : c.1 ≤ j.1) :
    raySeg (R c) L.lo L.hi ⊆ L.horizInterval i j := fun _ hv ↦ by
  rw [CombLayer.horizInterval_def]
  exact .inl (Set.mem_iUnion.mpr ⟨⟨c, hic, hcj⟩, L.raySeg_sub_node c hv⟩)

/-- A chain of `N` mutually separated `(2 * m)`-layer comb blocks followed by `TileStage`s. -/
private structure BlockChain (G : SimpleGraph V) {m W : ℕ} (hm : 2 ≤ m)
    (R : Fin ((2 * m + 1) * W) → G.Ray) (oWest oMid oEast : Fin W) (N : ℕ) where
  layers : Fin N → Fin (2 * m) → CombLayer G R
  barF : Fin N → Set V
  barF_fin : ∀ t, (barF t).Finite
  nMid : Fin N → ℕ
  nMid_eq : ∀ t, nMid t = (layers t ⟨2 * m - 1, by omega⟩).hi
  tile : ∀ t, TileStage G R oWest oMid oEast (barF t) (nMid t)
  layers_ord : ∀ t s₁ s₂, s₁ < s₂ → (layers t s₁).hi + 1 < (layers t s₂).lo
  layers_pw : ∀ t, Pairwise fun s₁ s₂ ↦ Disjoint (layers t s₁).verts (layers t s₂).verts
  layers_sub_barF : ∀ t s, (layers t s).verts ⊆ barF t
  ray_sub_barF : ∀ t i, raySeg (R i) 0 (nMid t) ⊆ barF t
  block_ord : ∀ t₁ t₂ : Fin N, t₁ < t₂ →
    (tile t₁).hi + 1 < (layers t₂ ⟨0, by omega⟩).lo
  block_disj_layers : ∀ t₁ t₂ : Fin N, t₁ < t₂ → ∀ s₂,
    Disjoint (layers t₂ s₂).verts
      ((⋃ s₁, (layers t₁ s₁).verts) ∪ (tile t₁).trackA ∪ (tile t₁).trackB)
  block_sub_barF : ∀ t₁ t₂ : Fin N, t₁ < t₂ →
    (⋃ s₁, (layers t₁ s₁).verts) ∪ (tile t₁).trackA ∪ (tile t₁).trackB ⊆ barF t₂

/-- Monotonicity of layer lower bounds within a single block. -/
private lemma BlockChain.layer_lo_mono {G : SimpleGraph V} {m W N : ℕ} {hm : 2 ≤ m}
    {R : Fin ((2 * m + 1) * W) → G.Ray} {oWest oMid oEast : Fin W}
    (BC : BlockChain G hm R oWest oMid oEast N) (t : Fin N) {s₁ s₂ : Fin (2 * m)}
    (h : s₁ ≤ s₂) : (BC.layers t s₁).lo ≤ (BC.layers t s₂).lo := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have hord := BC.layers_ord t s₁ s₂ hlt
    have hle := (BC.layers t s₁).lo_le_hi
    omega

/-- Monotonicity of layer upper bounds within a single block. -/
private lemma BlockChain.layer_hi_mono {G : SimpleGraph V} {m W N : ℕ} {hm : 2 ≤ m}
    {R : Fin ((2 * m + 1) * W) → G.Ray} {oWest oMid oEast : Fin W}
    (BC : BlockChain G hm R oWest oMid oEast N) (t : Fin N) {s₁ s₂ : Fin (2 * m)}
    (h : s₁ ≤ s₂) : (BC.layers t s₁).hi ≤ (BC.layers t s₂).hi := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have hord := BC.layers_ord t s₁ s₂ hlt
    have hle := (BC.layers t s₂).lo_le_hi
    omega

/-- Every layer upper bound in block `t` is at most `BC.nMid t`. -/
private lemma BlockChain.layer_hi_le_nMid {G : SimpleGraph V} {m W N : ℕ} {hm : 2 ≤ m}
    {R : Fin ((2 * m + 1) * W) → G.Ray} {oWest oMid oEast : Fin W}
    (BC : BlockChain G hm R oWest oMid oEast N) (t : Fin N) (s : Fin (2 * m)) :
    (BC.layers t s).hi ≤ BC.nMid t := by
  rw [BC.nMid_eq t]
  exact BC.layer_hi_mono t (show s.1 ≤ 2 * m - 1 by omega)

/-- Monotonicity of the first-layer lower bound across blocks. -/
private lemma BlockChain.first_lo_mono {G : SimpleGraph V} {m W N : ℕ} {hm : 2 ≤ m}
    {R : Fin ((2 * m + 1) * W) → G.Ray} {oWest oMid oEast : Fin W}
    (BC : BlockChain G hm R oWest oMid oEast N) {t₁ t₂ : Fin N} (h : t₁ ≤ t₂) :
    (BC.layers t₁ ⟨0, by omega⟩).lo ≤ (BC.layers t₂ ⟨0, by omega⟩).lo := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have h1 := (BC.layers t₁ ⟨0, by omega⟩).lo_le_hi
    have h2 := BC.layer_hi_le_nMid t₁ ⟨0, by omega⟩
    have h3 := (BC.tile t₁).n₀_lt_hi
    have h4 := BC.block_ord t₁ t₂ hlt
    omega

/-- Extract a strictly monotone sub-chain from a `BlockChain`. -/
private def BlockChain.subseq {G : SimpleGraph V} {m W N B : ℕ} {hm : 2 ≤ m}
    {R : Fin ((2 * m + 1) * W) → G.Ray} {oWest oMid oEast : Fin W}
    (BC : BlockChain G hm R oWest oMid oEast N) (idx : Fin B → Fin N)
    (hidx : StrictMono idx) : BlockChain G hm R oWest oMid oEast B where
  layers k := BC.layers (idx k)
  barF k := BC.barF (idx k)
  barF_fin k := BC.barF_fin (idx k)
  nMid k := BC.nMid (idx k)
  nMid_eq k := BC.nMid_eq (idx k)
  tile k := BC.tile (idx k)
  layers_ord k := BC.layers_ord (idx k)
  layers_pw k := BC.layers_pw (idx k)
  layers_sub_barF k := BC.layers_sub_barF (idx k)
  ray_sub_barF k := BC.ray_sub_barF (idx k)
  block_ord _ _ h := BC.block_ord _ _ (hidx h)
  block_disj_layers _ _ h := BC.block_disj_layers _ _ (hidx h)
  block_sub_barF _ _ h := BC.block_sub_barF _ _ (hidx h)

/-- Mirror a `BlockChain` whose tiles all jump left to column `c < m` into a `BlockChain` on
`revRays R` whose tiles all jump right to column `2 * m - c`. -/
private noncomputable def BlockChain.reverseLeftJump {G : SimpleGraph V} {m W B : ℕ}
    {hm : 2 ≤ m} {R : Fin ((2 * m + 1) * W) → G.Ray} {oWest oMid oEast : Fin W}
    (hWE : W - 1 - oWest.1 = oEast.1) (hM : W - 1 - oMid.1 = oMid.1)
    (BC : BlockChain G hm R oWest oMid oEast B)
    {c : Fin (2 * m + 1)} (hc : c.1 < m)
    (hspec : ∀ k : Fin B, ∃ o : Fin W, (BC.tile k).exitSpec = some (c, o)) :
    BlockChain G hm (revRays R) oWest oMid oEast B where
  layers k s := (BC.layers k s).reverse
  barF k := BC.barF k
  barF_fin k := BC.barF_fin k
  nMid k := BC.nMid k
  nMid_eq k := BC.nMid_eq k
  tile k := (BC.tile k).reverseLeftJump hWE hM (hspec k).choose_spec hc
  layers_ord k := BC.layers_ord k
  layers_pw k _ _ hne := by
    dsimp only
    rw [CombLayer.reverse_verts, CombLayer.reverse_verts]
    exact BC.layers_pw k hne
  layers_sub_barF k s := by
    rw [CombLayer.reverse_verts]
    exact BC.layers_sub_barF k s
  ray_sub_barF k i := by
    rw [revRays_apply]
    exact BC.ray_sub_barF k (revFin i)
  block_ord k₁ k₂ h := BC.block_ord k₁ k₂ h
  block_disj_layers k₁ k₂ h s₂ := by
    have hu : (⋃ s₁, ((BC.layers k₁ s₁).reverse).verts) =
        ⋃ s₁, (BC.layers k₁ s₁).verts := by
      ext x; simp only [Set.mem_iUnion, CombLayer.reverse_verts]
    rw [CombLayer.reverse_verts, hu]
    exact BC.block_disj_layers k₁ k₂ h s₂
  block_sub_barF k₁ k₂ h := by
    have hu : (⋃ s₁, ((BC.layers k₁ s₁).reverse).verts) =
        ⋃ s₁, (BC.layers k₁ s₁).verts := by
      ext x; simp only [Set.mem_iUnion, CombLayer.reverse_verts]
    rw [hu]
    exact BC.block_sub_barF k₁ k₂ h

/-- Inductively construct a `BlockChain` of arbitrary finite length `N`. -/
private lemma build_blockChain {G : SimpleGraph V} {m W : ℕ} (hm : 2 ≤ m)
    {R : Fin ((2 * m + 1) * W) → G.Ray}
    (hR : Pairwise fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1))
    {oWest oMid oEast : Fin W}
    (hcofinal : ∀ (F : Set V), F.Finite → ∀ n₀ : ℕ,
      ∃ L : CombLayer G R, n₀ ≤ L.lo ∧ Disjoint L.verts F)
    (htile : ∀ (F : Set V) (_hF : F.Finite) (n₀ : ℕ)
      (_hF_pref : ∀ i, raySeg (R i) 0 n₀ ⊆ F)
      (_hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F),
      Nonempty (TileStage G R oWest oMid oEast F n₀))
    (N : ℕ) :
    Nonempty (BlockChain G hm R oWest oMid oEast N) := by
  induction N with
  | zero =>
    exact ⟨{
      layers := Fin.elim0
      barF := Fin.elim0
      barF_fin := fun t ↦ t.elim0
      nMid := Fin.elim0
      nMid_eq := fun t ↦ t.elim0
      tile := fun t ↦ t.elim0
      layers_ord := fun t ↦ t.elim0
      layers_pw := fun t ↦ t.elim0
      layers_sub_barF := fun t ↦ t.elim0
      ray_sub_barF := fun t ↦ t.elim0
      block_ord := fun t ↦ t.elim0
      block_disj_layers := fun t ↦ t.elim0
      block_sub_barF := fun t ↦ t.elim0 }⟩
  | succ N ih =>
    obtain ⟨BC⟩ := ih
    let prevF : Set V :=
      ⋃ t : Fin N, ((⋃ s, (BC.layers t s).verts) ∪ (BC.tile t).trackA ∪ (BC.tile t).trackB)
    have hprevF_fin : prevF.Finite := Set.finite_iUnion fun t ↦
      ((Set.finite_iUnion fun s ↦ (BC.layers t s).verts_finite).union
        (BC.tile t).trackA_fin).union (BC.tile t).trackB_fin
    let prevHi : ℕ := ∑ t : Fin N, (BC.tile t).hi
    obtain ⟨Lnew, hLnew_lo, hLnew_disj, hLnew_ord, hLnew_pw⟩ :=
      exists_combLayer_chain hcofinal prevF hprevF_fin prevHi (2 * m)
    let nMidNew : ℕ := (Lnew ⟨2 * m - 1, by omega⟩).hi
    let barFNew : Set V :=
      prevF ∪ (⋃ s : Fin (2 * m), (Lnew s).verts) ∪
        (⋃ i : Fin ((2 * m + 1) * W), raySeg (R i) 0 nMidNew)
    have hbarFNew_fin : barFNew.Finite :=
      (hprevF_fin.union (Set.finite_iUnion fun s ↦ (Lnew s).verts_finite)).union
        (Set.finite_iUnion fun i ↦ raySeg_finite (R i) 0 nMidNew)
    have hray_sub : ∀ i, raySeg (R i) 0 nMidNew ⊆ barFNew := fun i ↦
      (Set.subset_iUnion (fun j ↦ raySeg (R j) 0 nMidNew) i).trans Set.subset_union_right
    have hLnew_hi_le : ∀ s : Fin (2 * m), (Lnew s).hi ≤ nMidNew := fun s ↦ by
      have hs_le : s ≤ ⟨2 * m - 1, by omega⟩ := by change s.1 ≤ 2 * m - 1; omega
      rcases eq_or_lt_of_le hs_le with rfl | hlt
      · exact le_rfl
      · have h1 := hLnew_ord s ⟨2 * m - 1, by omega⟩ hlt
        have h2 := (Lnew ⟨2 * m - 1, by omega⟩).lo_le_hi
        dsimp only [nMidNew]; omega
    have hprevHi_lt_nMid : prevHi < nMidNew := by
      have h1 := hLnew_lo ⟨0, by omega⟩
      have h2 := (Lnew ⟨0, by omega⟩).lo_le_hi
      have h3 := hLnew_hi_le ⟨0, by omega⟩
      omega
    have htile_hi_le : ∀ t : Fin N, (BC.tile t).hi ≤ prevHi := fun t ↦
      Finset.single_le_sum (f := fun x : Fin N ↦ (BC.tile x).hi)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
    have hray_tail : ∀ i n, nMidNew < n → (R i).1 n ∉ barFNew := by
      intro i n hn hmem
      rcases hmem with (hprev | hL) | hSeg
      · rcases Set.mem_iUnion.mp hprev with ⟨t, (hLs | hA) | hB⟩
        · rcases Set.mem_iUnion.mp hLs with ⟨s, hvs⟩
          have h1 := ((BC.layers t s).verts_inter_ray hvs).2
          have h2 := BC.layer_hi_le_nMid t s
          have h3 := (BC.tile t).n₀_lt_hi
          have h4 := htile_hi_le t
          omega
        · have h1 := (BC.tile t).ray_le_hi i n (.inl hA)
          have h2 := htile_hi_le t
          omega
        · have h1 := (BC.tile t).ray_le_hi i n (.inr hB)
          have h2 := htile_hi_le t
          omega
      · rcases Set.mem_iUnion.mp hL with ⟨s, hvs⟩
        have h1 := ((Lnew s).verts_inter_ray hvs).2
        have h2 := hLnew_hi_le s
        omega
      · rcases Set.mem_iUnion.mp hSeg with ⟨j, n', _, h2, hn'⟩
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hR hne) ⟨n, rfl⟩ ⟨n', hn'⟩
        subst hij
        have heq := (R i).injective hn'
        omega
    obtain ⟨Tnew⟩ := htile barFNew hbarFNew_fin nMidNew hray_sub hray_tail
    let idxN (t : Fin (N + 1)) : Option (Fin N) :=
      if h : t.1 < N then some ⟨t.1, h⟩ else none
    let layersOpt : Option (Fin N) → Fin (2 * m) → CombLayer G R
      | some t₀ => BC.layers t₀
      | none => Lnew
    let barFOpt : Option (Fin N) → Set V
      | some t₀ => BC.barF t₀
      | none => barFNew
    let nMidOpt : Option (Fin N) → ℕ
      | some t₀ => BC.nMid t₀
      | none => nMidNew
    let tileOpt : ∀ x : Option (Fin N),
        TileStage G R oWest oMid oEast (barFOpt x) (nMidOpt x)
      | some t₀ => BC.tile t₀
      | none => Tnew
    let layers' (t : Fin (N + 1)) := layersOpt (idxN t)
    let barF' (t : Fin (N + 1)) := barFOpt (idxN t)
    let nMid' (t : Fin (N + 1)) := nMidOpt (idxN t)
    let tile' (t : Fin (N + 1)) := tileOpt (idxN t)
    have hlt_of_idx : ∀ {t₁ t₂ : Fin (N + 1)} {a b : Fin N},
        t₁ < t₂ → idxN t₁ = some a → idxN t₂ = some b → a < b := by
      intro t₁ t₂ a b hlt h1 h2
      dsimp only [idxN] at h1 h2
      by_cases ht1 : t₁.1 < N <;> by_cases ht2 : t₂.1 < N
      · rw [dite_eq_left ht1] at h1; rw [dite_eq_left ht2] at h2
        have ha : a = ⟨t₁.1, ht1⟩ := (Option.some.inj h1).symm
        have hb : b = ⟨t₂.1, ht2⟩ := (Option.some.inj h2).symm
        subst ha; subst hb; exact hlt
      · rw [dite_eq_right ht2] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; cases h1
      · rw [dite_eq_right ht1] at h1; cases h1
    have hnot_none_lt : ∀ {t₁ t₂ : Fin (N + 1)}, t₁ < t₂ → idxN t₁ ≠ none := by
      intro t₁ t₂ hlt h1
      dsimp only [idxN] at h1
      have ht1 : t₁.1 < N := by have : t₁.1 < t₂.1 := hlt; have := t₂.2; omega
      rw [dite_eq_left ht1] at h1; cases h1
    refine ⟨{
      layers := layers'
      barF := barF'
      barF_fin := fun t ↦ by
        dsimp only [barF']
        cases idxN t with
        | some t₀ => exact BC.barF_fin t₀
        | none => exact hbarFNew_fin
      nMid := nMid'
      nMid_eq := fun t ↦ by
        dsimp only [nMid', layers']
        cases idxN t with
        | some t₀ => exact BC.nMid_eq t₀
        | none => rfl
      tile := tile'
      layers_ord := fun t ↦ by
        dsimp only [layers']
        cases idxN t with
        | some t₀ => exact BC.layers_ord t₀
        | none => exact hLnew_ord
      layers_pw := fun t ↦ by
        dsimp only [layers']
        cases idxN t with
        | some t₀ => exact BC.layers_pw t₀
        | none => exact hLnew_pw
      layers_sub_barF := fun t s ↦ by
        dsimp only [layers', barF']
        cases idxN t with
        | some t₀ => exact BC.layers_sub_barF t₀ s
        | none =>
          exact ((Set.subset_iUnion (fun s' ↦ (Lnew s').verts) s).trans
            Set.subset_union_right).trans Set.subset_union_left
      ray_sub_barF := fun t i ↦ by
        dsimp only [barF', nMid']
        cases idxN t with
        | some t₀ => exact BC.ray_sub_barF t₀ i
        | none => exact hray_sub i
      block_ord := fun t₁ t₂ hlt ↦ by
        dsimp only [tile', layers']
        suffices ∀ (x₁ x₂ : Option (Fin N)), idxN t₁ = x₁ → idxN t₂ = x₂ →
            (tileOpt x₁).hi + 1 < (layersOpt x₂ ⟨0, by omega⟩).lo from
          this (idxN t₁) (idxN t₂) rfl rfl
        rintro (_ | a) (_ | b) h1 h2
        · exact (hnot_none_lt hlt h1).elim
        · exact (hnot_none_lt hlt h1).elim
        · have hle := htile_hi_le a
          have hlo := hLnew_lo ⟨0, by omega⟩
          dsimp only [tileOpt, layersOpt]
          omega
        · exact BC.block_ord a b (hlt_of_idx hlt h1 h2)
      block_disj_layers := fun t₁ t₂ hlt s₂ ↦ by
        dsimp only [tile', layers']
        suffices ∀ (x₁ x₂ : Option (Fin N)), idxN t₁ = x₁ → idxN t₂ = x₂ →
            Disjoint (layersOpt x₂ s₂).verts
              ((⋃ s₁, (layersOpt x₁ s₁).verts) ∪ (tileOpt x₁).trackA ∪
                (tileOpt x₁).trackB) from
          this (idxN t₁) (idxN t₂) rfl rfl
        rintro (_ | a) (_ | b) h1 h2
        · exact (hnot_none_lt hlt h1).elim
        · exact (hnot_none_lt hlt h1).elim
        · exact (hLnew_disj s₂).mono_right (Set.subset_iUnion
            (fun t : Fin N ↦
              (⋃ s, (BC.layers t s).verts) ∪ (BC.tile t).trackA ∪
                (BC.tile t).trackB) a)
        · exact BC.block_disj_layers a b (hlt_of_idx hlt h1 h2) s₂
      block_sub_barF := fun t₁ t₂ hlt ↦ by
        dsimp only [tile', layers', barF']
        suffices ∀ (x₁ x₂ : Option (Fin N)), idxN t₁ = x₁ → idxN t₂ = x₂ →
            (⋃ s₁, (layersOpt x₁ s₁).verts) ∪ (tileOpt x₁).trackA ∪
              (tileOpt x₁).trackB ⊆ barFOpt x₂ from
          this (idxN t₁) (idxN t₂) rfl rfl
        rintro (_ | a) (_ | b) h1 h2
        · exact (hnot_none_lt hlt h1).elim
        · exact (hnot_none_lt hlt h1).elim
        · have hsub := Set.subset_iUnion
            (fun t : Fin N ↦
              (⋃ s, (BC.layers t s).verts) ∪ (BC.tile t).trackA ∪
                (BC.tile t).trackB) a
          exact (hsub.trans Set.subset_union_left).trans Set.subset_union_left
        · exact BC.block_sub_barF a b (hlt_of_idx hlt h1 h2) }⟩

end Helpers

section CliqueFromUniformChain

variable {V : Type u}

/-- Discrete chronological slice index for the `B`-stage routing-and-tile assembly. -/
private inductive StageSlice (B m : ℕ) where
  | routeLayer (k : Fin B) (s : Fin (2 * m))
  | routeGap (k : Fin B) (s : Fin (2 * m - 1))
  | tile (k : Fin B)
  | blockGap (k : Fin B) (hk : k.1 + 1 < B)

/-- Given a uniform `routeBudget m`-block chain where every tile either locally crosses
(`ℓ = 0, cExit = m, exitSpec = none`) or right-jumps to `cExit = m + 1 + ℓ`, construct a `K_m`
minor in `G`. -/
private lemma hasCliqueMinor_of_uniform_blockChain {G : SimpleGraph V} {m W : ℕ}
    (hm : 2 ≤ m) {R : Fin ((2 * m + 1) * W) → G.Ray}
    (hR : Pairwise fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1))
    {oWest oMid oEast : Fin W} (hWM : oWest.1 < oMid.1) (hME : oMid.1 < oEast.1)
    {ℓ cExit : ℕ} (hℓ : ℓ < m) (hcExit : cExit < 2 * m + 1)
    (BC : BlockChain G hm R oWest oMid oEast (routeBudget m))
    (oExit : Fin (routeBudget m) → Fin W)
    (hCase : (ℓ = 0 ∧ cExit = m ∧ ∀ k, (BC.tile k).exitSpec = none ∧ oExit k = oEast) ∨
      (cExit = m + 1 + ℓ ∧ ∀ k, (BC.tile k).exitSpec = some (⟨cExit, hcExit⟩, oExit k))) :
    G.HasCliqueMinor m := by
  classical
  let B : ℕ := routeBudget m
  have hB_pos : 0 < B := by
    have hm1 : 0 < m := by omega
    have h1 : 0 < 2 * m := Nat.mul_pos (by decide) hm1
    have h2 : 0 < m * m := Nat.mul_pos hm1 hm1
    exact Nat.mul_pos h1 h2
  obtain ⟨moves, hmoves⟩ := exists_moveSchedule m ℓ hm hℓ
  let σ : Fin (B + 1) → Equiv.Perm (Fin m) := moveState hℓ moves
  let jOf (k : Fin B) : ℕ := (moves k).1
  have hjOf (k : Fin B) : jOf k + 1 < m := (moves k).2
  -- Slot of label `u` immediately before stage `k`:
  let slot (k : Fin B) (u : Fin m) : Fin m := (σ k.castSucc).symm u
  have hslot_inj (k : Fin B) : Function.Injective (slot k) := (σ k.castSucc).symm.injective
  -- Entry, pre-move exit, post-move exit, and arrival ray tuples:
  let inRay (k : Fin B) : Fin m → Fin ((2 * m + 1) * W) :=
    moveInRay (W := W) ℓ (jOf k) oWest.1 oMid.1 oWest.2 oMid.2
  have hinRay_mono (k : Fin B) : StrictMono (inRay k) :=
    moveInRay_strictMono ℓ (jOf k) oWest.1 oMid.1 oWest.2 oMid.2 hWM
  let exitRayPre (k : Fin B) : Fin m → Fin ((2 * m + 1) * W) :=
    moveExitRay (W := W) ℓ (jOf k) cExit oMid.1 (oExit k).1 hcExit oMid.2 (oExit k).2
  let exitRayPost (k : Fin B) (s : Fin m) : Fin ((2 * m + 1) * W) :=
    exitRayPre k (moveSrc m ℓ (jOf k) hℓ (hjOf k) s)
  have hexitRayPost_mono (k : Fin B) : StrictMono (exitRayPost k) := by
    apply moveExitRay_comp_moveSrc_strictMono ℓ (jOf k) cExit oMid.1 (oExit k).1
      hℓ (hjOf k) hcExit oMid.2 (oExit k).2
    rcases hCase with ⟨hℓ0, hc, hall⟩ | ⟨hc, _⟩
    · left; exact ⟨hℓ0, hc, (hall k).2.symm ▸ hME⟩
    · exact .inr hc
  have hexitRayPre_inj (k : Fin B) : Function.Injective (exitRayPre k) := by
    intro r₁ r₂ heq
    let π := moveSrc m ℓ (jOf k) hℓ (hjOf k)
    have h1 : exitRayPost k (π.symm r₁) = exitRayPost k (π.symm r₂) := by
      dsimp only [exitRayPost]
      rw [π.apply_symm_apply, π.apply_symm_apply]
      exact heq
    exact π.symm.injective ((hexitRayPost_mono k).injective h1)
  let arrRay (k : Fin B) : Fin m → Fin ((2 * m + 1) * W) :=
    if h0 : k.1 = 0 then inRay k else exitRayPost ⟨k.1 - 1, by omega⟩
  have harrRay_mono (k : Fin B) : StrictMono (arrRay k) := by
    dsimp only [arrRay]
    split_ifs
    · exact hinRay_mono k
    · exact hexitRayPost_mono _
  -- Track continuity across stage boundary `k → k + 1`:
  have hslot_step : ∀ (k : Fin B) (hk : k.1 + 1 < B) (u : Fin m),
      moveSrc m ℓ (jOf k) hℓ (hjOf k) (slot ⟨k.1 + 1, hk⟩ u) = slot k u := by
    intro k hk u
    have hidx : (⟨k.1 + 1, hk⟩ : Fin B).castSucc = k.succ := Fin.ext rfl
    apply (σ k.castSucc).injective
    have h1 : σ k.castSucc (moveSrc m ℓ (jOf k) hℓ (hjOf k) (slot ⟨k.1 + 1, hk⟩ u)) =
        σ k.succ (slot ⟨k.1 + 1, hk⟩ u) := by
      rw [show σ k.succ = (moveSrc m ℓ (jOf k) hℓ (hjOf k)).trans (σ k.castSucc) from
        moveState_succ hℓ moves k]
      rfl
    rw [h1, ← hidx]
    dsimp only [slot]
    rw [(σ _).apply_symm_apply, (σ _).apply_symm_apply]
  have harr_next : ∀ (k : Fin B) (hk : k.1 + 1 < B) (u : Fin m),
      arrRay ⟨k.1 + 1, hk⟩ (slot ⟨k.1 + 1, hk⟩ u) = exitRayPre k (slot k u) := by
    intro k hk u
    dsimp only [arrRay]
    rw [dite_eq_right (show (⟨k.1 + 1, hk⟩ : Fin B).1 ≠ 0 by change k.1 + 1 ≠ 0; omega)]
    have hprev :
        (⟨(⟨k.1 + 1, hk⟩ : Fin B).1 - 1, by change k.1 + 1 - 1 < B; omega⟩ : Fin B) = k :=
      Fin.ext (by change k.1 + 1 - 1 = k.1; omega)
    rw [hprev]
    dsimp only [exitRayPost]
    rw [hslot_step k hk u]
  -- Intermediate horizontal routing positions within stage `k`:
  let pos (k : Fin B) (step : ℕ) (r : Fin m) : Fin ((2 * m + 1) * W) :=
    shiftPos (arrRay k) (inRay k) step r
  have hpos_mono (k : Fin B) (step : ℕ) (hstep : step ≤ 2 * m) : StrictMono (pos k step) :=
    shiftPos_strictMono (harrRay_mono k) (hinRay_mono k) step hstep
  -- Port matching lemmas for `inRay`, `exitRayPre`, and `TileStage`:
  have htileEntry_eq : ∀ (k : Fin B) (r : Fin m), r.1 = jOf k →
      tileEntryRay oWest oEast (BC.tile k).exitSpec = inRay k r := by
    intro k r hr
    have hin : inRay k r = colRay (m := m) m (by omega) oWest.1 oWest.2 := by
      change (if r.1 < jOf k then _ else if r.1 = jOf k then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left hr]
    rw [hin]
    rcases hCase with ⟨_, _, hall⟩ | ⟨hc, hall⟩
    · rw [(hall k).1, tileEntryRay_none]
    · rw [hall k]
      change (if (⟨cExit, hcExit⟩ : Fin (2 * m + 1)).1 < m then _ else _) = _
      rw [ite_eq_right (show ¬ (⟨cExit, hcExit⟩ : Fin (2 * m + 1)).1 < m by
        change ¬ cExit < m; omega)]
  have htileExit_eq : ∀ (k : Fin B) (r : Fin m), r.1 = jOf k →
      tileExitRay oEast (BC.tile k).exitSpec = exitRayPre k r := by
    intro k r hr
    have hex : exitRayPre k r = colRay (m := m) cExit hcExit (oExit k).1 (oExit k).2 := by
      change (if r.1 < jOf k then _ else if r.1 = jOf k then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left hr]
    rw [hex]
    rcases hCase with ⟨_, hc, hall⟩ | ⟨_, hall⟩
    · rw [(hall k).1, tileExitRay_none, (hall k).2]
      ext; change m * W + oEast.1 = cExit * W + oEast.1; rw [hc]
    · rw [hall k, tileExitRay_some]
  have hinRay_B : ∀ (k : Fin B) (r : Fin m), r.1 = jOf k + 1 →
      inRay k r = colRay (m := m) m (by omega) oMid.1 oMid.2 := by
    intro k r hr
    change (if r.1 < jOf k then _ else if r.1 = jOf k then _
      else if r.1 = jOf k + 1 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
  have hexitRay_B : ∀ (k : Fin B) (r : Fin m), r.1 = jOf k + 1 →
      exitRayPre k r = colRay (m := m) m (by omega) oMid.1 oMid.2 := by
    intro k r hr
    change (if r.1 < jOf k then _ else if r.1 = jOf k then _
      else if r.1 = jOf k + 1 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
  have hin_eq_exit_passive : ∀ (k : Fin B) (r : Fin m),
      r.1 ≠ jOf k → r.1 ≠ jOf k + 1 → exitRayPre k r = inRay k r := by
    intro k r h1 h2
    change (if r.1 < jOf k then _ else if r.1 = jOf k then _
        else if r.1 = jOf k + 1 then _ else _) =
      (if r.1 < jOf k then _ else if r.1 = jOf k then _
        else if r.1 = jOf k + 1 then _ else _)
    by_cases hlt : r.1 < jOf k
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, h1, h2, ↓reduceIte]
  -- Define the piece of each slice for each track label `u : Fin m`:
  let layerPiece (k : Fin B) (s : Fin (2 * m)) (u : Fin m) : Set V :=
    let r := slot k u
    let act := shiftActiveIdx s.1 s.2
    if r = act then
      (BC.layers k s).horizInterval (min (pos k s.1 act) (pos k (s.1 + 1) act))
        (max (pos k s.1 act) (pos k (s.1 + 1) act))
    else
      raySeg (R (pos k s.1 r)) (BC.layers k s).lo (BC.layers k s).hi
  let gapPiece (k : Fin B) (s : Fin (2 * m - 1)) (u : Fin m) : Set V :=
    raySeg (R (pos k (s.1 + 1) (slot k u)))
      ((BC.layers k ⟨s.1, by omega⟩).hi + 1) ((BC.layers k ⟨s.1 + 1, by omega⟩).lo - 1)
  let tilePiece (k : Fin B) (u : Fin m) : Set V :=
    let r := slot k u
    if r.1 = jOf k then (BC.tile k).trackA
    else if r.1 = jOf k + 1 then (BC.tile k).trackB
    else raySeg (R (inRay k r)) (BC.nMid k + 1) (BC.tile k).hi
  let blockGapPiece (k : Fin B) (hk : k.1 + 1 < B) (u : Fin m) : Set V :=
    raySeg (R (exitRayPre k (slot k u)))
      ((BC.tile k).hi + 1) ((BC.layers ⟨k.1 + 1, hk⟩ ⟨0, by omega⟩).lo - 1)
  let slicePiece : StageSlice B m → Fin m → Set V
    | .routeLayer k s, u => layerPiece k s u
    | .routeGap k s, u => gapPiece k s u
    | .tile k, u => tilePiece k u
    | .blockGap k hk, u => blockGapPiece k hk u
  -- Carrier sets and strict chronological time intervals for every `StageSlice`:
  let sliceCarrier : StageSlice B m → Set V
    | .routeLayer k s => (BC.layers k s).verts
    | .routeGap k s => ⋃ i, raySeg (R i)
        ((BC.layers k ⟨s.1, by omega⟩).hi + 1) ((BC.layers k ⟨s.1 + 1, by omega⟩).lo - 1)
    | .tile k => (BC.tile k).trackA ∪ (BC.tile k).trackB ∪
        (⋃ i, raySeg (R i) (BC.nMid k + 1) (BC.tile k).hi)
    | .blockGap k hk => ⋃ i, raySeg (R i)
        ((BC.tile k).hi + 1) ((BC.layers ⟨k.1 + 1, hk⟩ ⟨0, by omega⟩).lo - 1)
  let sliceLo : StageSlice B m → ℕ
    | .routeLayer k s => (BC.layers k s).lo
    | .routeGap k s => (BC.layers k ⟨s.1, by omega⟩).hi + 1
    | .tile k => BC.nMid k + 1
    | .blockGap k _ => (BC.tile k).hi + 1
  let sliceHi : StageSlice B m → ℕ
    | .routeLayer k s => (BC.layers k s).hi
    | .routeGap k s => (BC.layers k ⟨s.1 + 1, by omega⟩).lo - 1
    | .tile k => (BC.tile k).hi
    | .blockGap k hk => (BC.layers ⟨k.1 + 1, hk⟩ ⟨0, by omega⟩).lo - 1
  -- 1. Every `slicePiece sl u` lies inside `sliceCarrier sl`:
  have hpiece_sub : ∀ sl u, slicePiece sl u ⊆ sliceCarrier sl := by
    intro sl u
    cases sl with
    | routeLayer k s =>
      dsimp only [slicePiece, sliceCarrier, layerPiece]
      split_ifs
      · exact (BC.layers k s).horizInterval_subset_verts _ _
      · exact ((BC.layers k s).raySeg_sub_node _).trans
          (fun _ hv ↦ .inl (Set.mem_iUnion.mpr ⟨_, hv⟩))
    | routeGap k s =>
      exact Set.subset_iUnion (fun i ↦ raySeg (R i) _ _) _
    | tile k =>
      dsimp only [slicePiece, sliceCarrier, tilePiece]
      split_ifs
      · exact Set.subset_union_left.trans Set.subset_union_left
      · exact Set.subset_union_right.trans Set.subset_union_left
      · exact (Set.subset_iUnion (fun i ↦ raySeg (R i) _ _) _).trans Set.subset_union_right
    | blockGap k hk =>
      exact Set.subset_iUnion (fun i ↦ raySeg (R i) _ _) _
  -- 2. Every ray vertex in `sliceCarrier sl` has ray index in `[sliceLo sl, sliceHi sl]`:
  have hcarrier_ray : ∀ sl i n, (R i).1 n ∈ sliceCarrier sl →
      sliceLo sl ≤ n ∧ n ≤ sliceHi sl := by
    intro sl i n hmem
    cases sl with
    | routeLayer k s => exact (BC.layers k s).verts_inter_ray hmem
    | routeGap k s =>
      rcases Set.mem_iUnion.mp hmem with ⟨j, n', h1, h2, hn'⟩
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hR hne) ⟨n, rfl⟩ ⟨n', hn'⟩
      subst hij
      have heq := (R i).injective hn'
      exact ⟨heq ▸ h1, heq ▸ h2⟩
    | tile k =>
      rcases hmem with (hA | hB) | hSeg
      · refine ⟨?_, (BC.tile k).ray_le_hi i n (.inl hA)⟩
        dsimp only [sliceLo]
        by_contra hlt
        exact Set.disjoint_left.mp (BC.tile k).trackA_disj_F hA
          (BC.ray_sub_barF k i ⟨n, Nat.zero_le n, by omega, rfl⟩)
      · refine ⟨?_, (BC.tile k).ray_le_hi i n (.inr hB)⟩
        dsimp only [sliceLo]
        by_contra hlt
        exact Set.disjoint_left.mp (BC.tile k).trackB_disj_F hB
          (BC.ray_sub_barF k i ⟨n, Nat.zero_le n, by omega, rfl⟩)
      · rcases Set.mem_iUnion.mp hSeg with ⟨j, n', h1, h2, hn'⟩
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hR hne) ⟨n, rfl⟩ ⟨n', hn'⟩
        subst hij
        have heq := (R i).injective hn'
        exact ⟨heq ▸ h1, heq ▸ h2⟩
    | blockGap k hk =>
      rcases Set.mem_iUnion.mp hmem with ⟨j, n', h1, h2, hn'⟩
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hR hne) ⟨n, rfl⟩ ⟨n', hn'⟩
      subst hij
      have heq := (R i).injective hn'
      exact ⟨heq ▸ h1, heq ▸ h2⟩
  -- Any ray union on `[a, b]` avoids every `sliceCarrier sl` whose time interval misses `[a, b]`.
  have hdisj_ray_of_time : ∀ (sl : StageSlice B m) (a b : ℕ),
      (b < sliceLo sl ∨ sliceHi sl < a) →
      Disjoint (⋃ i, raySeg (R i) a b) (sliceCarrier sl) := by
    intro sl a b hsep
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rcases Set.mem_iUnion.mp hv1 with ⟨i, n, h1, h2, rfl⟩
    have h3 := hcarrier_ray sl i n hv2
    omega
  -- 3. Time separation between distinct slices:
  have hslice_time_sep : ∀ sl₁ sl₂ : StageSlice B m, sl₁ ≠ sl₂ →
      sliceHi sl₁ < sliceLo sl₂ ∨ sliceHi sl₂ < sliceLo sl₁ := by
    let blk : StageSlice B m → Fin B
      | .routeLayer k _ => k | .routeGap k _ => k | .tile k => k | .blockGap k _ => k
    have hlo_ge_first : ∀ sl : StageSlice B m,
        (BC.layers (blk sl) ⟨0, by omega⟩).lo ≤ sliceLo sl := by
      intro sl
      cases sl with
      | routeLayer k s => exact BC.layer_lo_mono k (Nat.zero_le s.1)
      | routeGap k s =>
        have h0s : (⟨0, by omega⟩ : Fin (2 * m)) ≤ ⟨s.1, by omega⟩ := Nat.zero_le s.1
        have h1 := BC.layer_lo_mono k h0s
        have h2 := (BC.layers k ⟨s.1, by omega⟩).lo_le_hi
        dsimp only [blk, sliceLo]; omega
      | tile k =>
        have h1 := (BC.layers k ⟨0, by omega⟩).lo_le_hi
        have h2 := BC.layer_hi_le_nMid k ⟨0, by omega⟩
        dsimp only [blk, sliceLo]; omega
      | blockGap k hk =>
        have h1 := (BC.layers k ⟨0, by omega⟩).lo_le_hi
        have h2 := BC.layer_hi_le_nMid k ⟨0, by omega⟩
        have h3 := (BC.tile k).n₀_lt_hi
        dsimp only [blk, sliceLo]; omega
    have hhi_lt_next : ∀ (sl : StageSlice B m) (k₂ : Fin B),
        blk sl < k₂ → sliceHi sl < (BC.layers k₂ ⟨0, by omega⟩).lo := by
      intro sl k₂ hlt
      cases sl with
      | routeLayer k s =>
        have h1 := BC.layer_hi_le_nMid k s
        have h2 := (BC.tile k).n₀_lt_hi
        have h3 := BC.block_ord k k₂ hlt
        dsimp only [sliceHi]; omega
      | routeGap k s =>
        have h1 := (BC.layers k ⟨s.1 + 1, by omega⟩).lo_le_hi
        have h2 := BC.layer_hi_le_nMid k ⟨s.1 + 1, by omega⟩
        have h3 := (BC.tile k).n₀_lt_hi
        have h4 := BC.block_ord k k₂ hlt
        dsimp only [sliceHi]; omega
      | tile k =>
        have h3 := BC.block_ord k k₂ hlt
        dsimp only [sliceHi]; omega
      | blockGap k hk =>
        have hord := BC.block_ord k ⟨k.1 + 1, hk⟩ (by change k.1 < k.1 + 1; omega)
        have hmono := BC.first_lo_mono (show (⟨k.1 + 1, hk⟩ : Fin B) ≤ k₂ by
          change k.1 + 1 ≤ k₂.1; exact hlt)
        dsimp only [sliceHi]; omega
    intro sl₁ sl₂ hne
    by_cases hblk : blk sl₁ ≠ blk sl₂
    · rcases lt_or_gt_of_ne hblk with hlt | hgt
      · exact .inl (lt_of_lt_of_le (hhi_lt_next sl₁ (blk sl₂) hlt) (hlo_ge_first sl₂))
      · exact .inr (lt_of_lt_of_le (hhi_lt_next sl₂ (blk sl₁) hgt) (hlo_ge_first sl₁))
    · push Not at hblk
      cases sl₁ with
      | routeLayer k₁ s₁ =>
        cases sl₂ with
        | routeLayer k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg _ h)
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · have := BC.layers_ord k₁ s₁ s₂ hlt; dsimp only [sliceHi, sliceLo]; omega
          · have := BC.layers_ord k₁ s₂ s₁ hgt; dsimp only [sliceHi, sliceLo]; omega
        | routeGap k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          by_cases hle : s₁.1 ≤ s₂.1
          · left
            have h1 := BC.layer_hi_mono k₁ (show s₁ ≤ ⟨s₂.1, by omega⟩ from hle)
            dsimp only [sliceHi, sliceLo]; omega
          · right
            have hle' : (⟨s₂.1 + 1, by omega⟩ : Fin (2 * m)) ≤ s₁ := by
              change s₂.1 + 1 ≤ s₁.1; omega
            have h1 := BC.layer_lo_mono k₁ hle'
            have h2 := BC.layers_ord k₁ ⟨s₂.1, by omega⟩ ⟨s₂.1 + 1, by omega⟩
              (by change s₂.1 < s₂.1 + 1; omega)
            dsimp only [sliceHi, sliceLo]; omega
        | tile k₂ =>
          dsimp only [blk] at hblk; subst hblk
          left; have := BC.layer_hi_le_nMid k₁ s₁; dsimp only [sliceHi, sliceLo]; omega
        | blockGap k₂ hk₂ =>
          dsimp only [blk] at hblk; subst hblk
          left
          have h1 := BC.layer_hi_le_nMid k₁ s₁
          have h2 := (BC.tile k₁).n₀_lt_hi
          dsimp only [sliceHi, sliceLo]; omega
      | routeGap k₁ s₁ =>
        cases sl₂ with
        | routeLayer k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          by_cases hle : s₂.1 ≤ s₁.1
          · right
            have h1 := BC.layer_hi_mono k₁ (show s₂ ≤ ⟨s₁.1, by omega⟩ from hle)
            dsimp only [sliceHi, sliceLo]; omega
          · left
            have hle' : (⟨s₁.1 + 1, by omega⟩ : Fin (2 * m)) ≤ s₂ := by
              change s₁.1 + 1 ≤ s₂.1; omega
            have h1 := BC.layer_lo_mono k₁ hle'
            have h2 := BC.layers_ord k₁ ⟨s₁.1, by omega⟩ ⟨s₁.1 + 1, by omega⟩
              (by change s₁.1 < s₁.1 + 1; omega)
            dsimp only [sliceHi, sliceLo]; omega
        | routeGap k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg _ h)
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · left
            have h1 := BC.layers_ord k₁ ⟨s₁.1, by omega⟩ ⟨s₁.1 + 1, by omega⟩
              (by change s₁.1 < s₁.1 + 1; omega)
            have h2 := (BC.layers k₁ ⟨s₁.1 + 1, by omega⟩).lo_le_hi
            have h3 := BC.layer_hi_mono k₁ (show (⟨s₁.1 + 1, by omega⟩ : Fin (2 * m)) ≤
              ⟨s₂.1, by omega⟩ by change s₁.1 + 1 ≤ s₂.1; exact hlt)
            dsimp only [sliceHi, sliceLo]; omega
          · right
            have h1 := BC.layers_ord k₁ ⟨s₂.1, by omega⟩ ⟨s₂.1 + 1, by omega⟩
              (by change s₂.1 < s₂.1 + 1; omega)
            have h2 := (BC.layers k₁ ⟨s₂.1 + 1, by omega⟩).lo_le_hi
            have h3 := BC.layer_hi_mono k₁ (show (⟨s₂.1 + 1, by omega⟩ : Fin (2 * m)) ≤
              ⟨s₁.1, by omega⟩ by change s₂.1 + 1 ≤ s₁.1; exact hgt)
            dsimp only [sliceHi, sliceLo]; omega
        | tile k₂ =>
          dsimp only [blk] at hblk; subst hblk
          left
          have h1 := (BC.layers k₁ ⟨s₁.1 + 1, by omega⟩).lo_le_hi
          have h2 := BC.layer_hi_le_nMid k₁ ⟨s₁.1 + 1, by omega⟩
          dsimp only [sliceHi, sliceLo]; omega
        | blockGap k₂ hk₂ =>
          dsimp only [blk] at hblk; subst hblk
          left
          have h1 := (BC.layers k₁ ⟨s₁.1 + 1, by omega⟩).lo_le_hi
          have h2 := BC.layer_hi_le_nMid k₁ ⟨s₁.1 + 1, by omega⟩
          have h3 := (BC.tile k₁).n₀_lt_hi
          dsimp only [sliceHi, sliceLo]; omega
      | tile k₁ =>
        cases sl₂ with
        | routeLayer k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          right; have := BC.layer_hi_le_nMid k₁ s₂; dsimp only [sliceHi, sliceLo]; omega
        | routeGap k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          right
          have h1 := (BC.layers k₁ ⟨s₂.1 + 1, by omega⟩).lo_le_hi
          have h2 := BC.layer_hi_le_nMid k₁ ⟨s₂.1 + 1, by omega⟩
          dsimp only [sliceHi, sliceLo]; omega
        | tile k₂ =>
          dsimp only [blk] at hblk; subst hblk; exact (hne rfl).elim
        | blockGap k₂ hk₂ =>
          dsimp only [blk] at hblk; subst hblk
          left; dsimp only [sliceHi, sliceLo]; omega
      | blockGap k₁ hk₁ =>
        cases sl₂ with
        | routeLayer k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          right
          have h1 := BC.layer_hi_le_nMid k₁ s₂
          have h2 := (BC.tile k₁).n₀_lt_hi
          dsimp only [sliceHi, sliceLo]; omega
        | routeGap k₂ s₂ =>
          dsimp only [blk] at hblk; subst hblk
          right
          have h1 := (BC.layers k₁ ⟨s₂.1 + 1, by omega⟩).lo_le_hi
          have h2 := BC.layer_hi_le_nMid k₁ ⟨s₂.1 + 1, by omega⟩
          have h3 := (BC.tile k₁).n₀_lt_hi
          dsimp only [sliceHi, sliceLo]; omega
        | tile k₂ =>
          dsimp only [blk] at hblk; subst hblk
          right; dsimp only [sliceHi, sliceLo]; omega
        | blockGap k₂ hk₂ =>
          dsimp only [blk] at hblk; subst hblk; exact (hne rfl).elim
  -- 4. Distinct slices have pairwise-disjoint carriers:
  have hcarrier_disj : Pairwise fun sl₁ sl₂ : StageSlice B m ↦
      Disjoint (sliceCarrier sl₁) (sliceCarrier sl₂) := by
    intro sl₁ sl₂ hne
    have hsep := hslice_time_sep sl₁ sl₂ hne
    cases sl₁ with
    | routeGap k₁ s₁ => exact hdisj_ray_of_time sl₂ _ _ hsep
    | blockGap k₁ hk₁ => exact hdisj_ray_of_time sl₂ _ _ hsep
    | routeLayer k₁ s₁ =>
      cases sl₂ with
      | routeGap k₂ s₂ => exact (hdisj_ray_of_time (.routeLayer k₁ s₁) _ _ hsep.symm).symm
      | blockGap k₂ hk₂ => exact (hdisj_ray_of_time (.routeLayer k₁ s₁) _ _ hsep.symm).symm
      | routeLayer k₂ s₂ =>
        by_cases hk : k₁ = k₂
        · subst hk
          exact BC.layers_pw k₁ (fun h ↦ hne (congrArg _ h))
        · rcases lt_or_gt_of_ne hk with hlt | hgt
          · exact ((BC.block_disj_layers k₁ k₂ hlt s₂).mono_right
              (((Set.subset_iUnion (fun s ↦ (BC.layers k₁ s).verts) s₁).trans
                Set.subset_union_left).trans Set.subset_union_left)).symm
          · exact (BC.block_disj_layers k₂ k₁ hgt s₁).mono_right
              (((Set.subset_iUnion (fun s ↦ (BC.layers k₂ s).verts) s₂).trans
                Set.subset_union_left).trans Set.subset_union_left)
      | tile k₂ =>
        dsimp only [sliceCarrier]
        rw [Set.disjoint_union_right]
        refine ⟨?_, (hdisj_ray_of_time (.routeLayer k₁ s₁) _ _ hsep.symm).symm⟩
        rw [Set.disjoint_union_right]
        by_cases hk : k₁ = k₂
        · subst hk
          exact ⟨((BC.tile k₁).trackA_disj_F.mono_right (BC.layers_sub_barF k₁ s₁)).symm,
            ((BC.tile k₁).trackB_disj_F.mono_right (BC.layers_sub_barF k₁ s₁)).symm⟩
        · rcases lt_or_gt_of_ne hk with hlt | hgt
          · have hsub : (BC.layers k₁ s₁).verts ⊆ BC.barF k₂ :=
              (((Set.subset_iUnion (fun s ↦ (BC.layers k₁ s).verts) s₁).trans
                Set.subset_union_left).trans Set.subset_union_left).trans
                (BC.block_sub_barF k₁ k₂ hlt)
            exact ⟨((BC.tile k₂).trackA_disj_F.mono_right hsub).symm,
              ((BC.tile k₂).trackB_disj_F.mono_right hsub).symm⟩
          · exact ⟨(BC.block_disj_layers k₂ k₁ hgt s₁).mono_right
              (Set.subset_union_right.trans Set.subset_union_left),
              (BC.block_disj_layers k₂ k₁ hgt s₁).mono_right Set.subset_union_right⟩
    | tile k₁ =>
      cases sl₂ with
      | routeGap k₂ s₂ => exact (hdisj_ray_of_time (.tile k₁) _ _ hsep.symm).symm
      | blockGap k₂ hk₂ => exact (hdisj_ray_of_time (.tile k₁) _ _ hsep.symm).symm
      | routeLayer k₂ s₂ =>
        dsimp only [sliceCarrier]
        rw [Set.disjoint_union_left]
        refine ⟨?_, hdisj_ray_of_time (.routeLayer k₂ s₂) _ _ hsep⟩
        rw [Set.disjoint_union_left]
        by_cases hk : k₁ = k₂
        · subst hk
          exact ⟨(BC.tile k₁).trackA_disj_F.mono_right (BC.layers_sub_barF k₁ s₂),
            (BC.tile k₁).trackB_disj_F.mono_right (BC.layers_sub_barF k₁ s₂)⟩
        · rcases lt_or_gt_of_ne hk with hlt | hgt
          · exact ⟨((BC.block_disj_layers k₁ k₂ hlt s₂).mono_right
              (Set.subset_union_right.trans Set.subset_union_left)).symm,
              ((BC.block_disj_layers k₁ k₂ hlt s₂).mono_right Set.subset_union_right).symm⟩
          · have hsub : (BC.layers k₂ s₂).verts ⊆ BC.barF k₁ :=
              (((Set.subset_iUnion (fun s ↦ (BC.layers k₂ s).verts) s₂).trans
                Set.subset_union_left).trans Set.subset_union_left).trans
                (BC.block_sub_barF k₂ k₁ hgt)
            exact ⟨(BC.tile k₁).trackA_disj_F.mono_right hsub,
              (BC.tile k₁).trackB_disj_F.mono_right hsub⟩
      | tile k₂ =>
        have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg _ h)
        dsimp only [sliceCarrier]
        rw [Set.disjoint_union_left]
        refine ⟨?_, hdisj_ray_of_time (.tile k₂) _ _ hsep⟩
        rw [Set.disjoint_union_right]
        refine ⟨?_, (hdisj_ray_of_time (.tile k₁) _ _ hsep.symm).symm.mono_left
          Set.subset_union_left⟩
        rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hAsub : (BC.tile k₁).trackA ⊆ BC.barF k₂ :=
            (Set.subset_union_right.trans Set.subset_union_left).trans
              (BC.block_sub_barF k₁ k₂ hlt)
          have hBsub : (BC.tile k₁).trackB ⊆ BC.barF k₂ :=
            Set.subset_union_right.trans (BC.block_sub_barF k₁ k₂ hlt)
          exact ⟨⟨((BC.tile k₂).trackA_disj_F.mono_right hAsub).symm,
            ((BC.tile k₂).trackB_disj_F.mono_right hAsub).symm⟩,
            ⟨((BC.tile k₂).trackA_disj_F.mono_right hBsub).symm,
            ((BC.tile k₂).trackB_disj_F.mono_right hBsub).symm⟩⟩
        · have hAsub : (BC.tile k₂).trackA ⊆ BC.barF k₁ :=
            (Set.subset_union_right.trans Set.subset_union_left).trans
              (BC.block_sub_barF k₂ k₁ hgt)
          have hBsub : (BC.tile k₂).trackB ⊆ BC.barF k₁ :=
            Set.subset_union_right.trans (BC.block_sub_barF k₂ k₁ hgt)
          exact ⟨⟨(BC.tile k₁).trackA_disj_F.mono_right hAsub,
            (BC.tile k₁).trackA_disj_F.mono_right hBsub⟩,
            ⟨(BC.tile k₁).trackB_disj_F.mono_right hAsub,
            (BC.tile k₁).trackB_disj_F.mono_right hBsub⟩⟩
  -- 5. Within any single slice `sl`, distinct labels `u ≠ v` have disjoint pieces:
  have hpiece_disj : ∀ (sl : StageSlice B m) {u v : Fin m}, u ≠ v →
      Disjoint (slicePiece sl u) (slicePiece sl v) := by
    intro sl u v huv
    cases sl with
    | routeLayer k s =>
      have hr : slot k u ≠ slot k v := (hslot_inj k).ne huv
      dsimp only [slicePiece, layerPiece]
      let act := shiftActiveIdx s.1 s.2
      by_cases hu : slot k u = act
      · have hv : slot k v ≠ act := fun h ↦ hr (hu.trans h.symm)
        rw [ite_eq_left hu, ite_eq_right hv]
        have hdisj := shiftPos_disjoint_interval (harrRay_mono k) (hinRay_mono k) s.2 hv
        exact ((BC.layers k s).horizInterval_disj_ray hdisj).mono_right
          (raySeg_subset_range _ _ _)
      · by_cases hv : slot k v = act
        · rw [ite_eq_right hu, ite_eq_left hv]
          have hdisj := shiftPos_disjoint_interval (harrRay_mono k) (hinRay_mono k) s.2 hu
          exact ((BC.layers k s).horizInterval_disj_ray hdisj).symm.mono_left
            (raySeg_subset_range _ _ _)
        · rw [ite_eq_right hu, ite_eq_right hv]
          have hne_ray : pos k s.1 (slot k u) ≠ pos k s.1 (slot k v) :=
            (hpos_mono k s.1 (by omega)).injective.ne hr
          exact (hR hne_ray).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    | routeGap k s =>
      have hr : slot k u ≠ slot k v := (hslot_inj k).ne huv
      have hne_ray : pos k (s.1 + 1) (slot k u) ≠ pos k (s.1 + 1) (slot k v) :=
        (hpos_mono k (s.1 + 1) (by omega)).injective.ne hr
      exact (hR hne_ray).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    | blockGap k hk =>
      have hr : slot k u ≠ slot k v := (hslot_inj k).ne huv
      have hne_ray : exitRayPre k (slot k u) ≠ exitRayPre k (slot k v) :=
        (hexitRayPre_inj k).ne hr
      exact (hR hne_ray).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    | tile k =>
      have hr : slot k u ≠ slot k v := (hslot_inj k).ne huv
      have hpassive_col : ∀ r : Fin m, r.1 ≠ jOf k → r.1 ≠ jOf k + 1 →
          ∃ c : Fin (2 * m + 1), c.1 ≠ m ∧
            (∀ o', (BC.tile k).exitSpec ≠ some (c, o')) ∧
            inRay k r = colRay (m := m) c.1 c.2 oMid.1 oMid.2 := by
        intro r h1 h2
        by_cases hlt : r.1 < jOf k
        · refine ⟨⟨r.1, by omega⟩, by dsimp; omega, fun o' heq ↦ ?_, ?_⟩
          · rcases hCase with ⟨_, _, hall⟩ | ⟨hc, hall⟩
            · rw [(hall k).1] at heq; cases heq
            · rw [hall k] at heq
              have := congrArg (fun p : Fin (2 * m + 1) × Fin W ↦ p.1.1) (Option.some.inj heq)
              dsimp at this; omega
          · change (if r.1 < jOf k then _ else _) = _
            rw [ite_eq_left hlt]
        · have hge2 : 2 ≤ r.1 := by omega
          let c : Fin (2 * m + 1) :=
            ⟨rightTrackCol m ℓ r.1, rightTrackCol_lt m ℓ r.1 r.2⟩
          have hc_gt : m < c.1 := rightTrackCol_gt_mid m ℓ r.1 hge2
          have hc_ne : c.1 ≠ m + 1 + ℓ := rightTrackCol_ne_target m ℓ r.1 (by omega)
          refine ⟨c, by omega, fun o' heq ↦ ?_, ?_⟩
          · rcases hCase with ⟨_, _, hall⟩ | ⟨hc, hall⟩
            · rw [(hall k).1] at heq; cases heq
            · rw [hall k] at heq
              have := congrArg (fun p : Fin (2 * m + 1) × Fin W ↦ p.1.1) (Option.some.inj heq)
              dsimp at this; omega
          · change (if r.1 < jOf k then _ else if r.1 = jOf k then _
              else if r.1 = jOf k + 1 then _ else _) = _
            rw [ite_eq_right hlt, ite_eq_right h1, ite_eq_right h2]
      dsimp only [slicePiece, tilePiece]
      by_cases hu1 : (slot k u).1 = jOf k
      · rw [ite_eq_left hu1]
        by_cases hv1 : (slot k v).1 = jOf k
        · exact (hr (Fin.ext (hu1.trans hv1.symm))).elim
        · rw [ite_eq_right hv1]
          by_cases hv2 : (slot k v).1 = jOf k + 1
          · rw [ite_eq_left hv2]; exact (BC.tile k).disjoint_AB
          · rw [ite_eq_right hv2]
            obtain ⟨c, hcm, hce, hray⟩ := hpassive_col (slot k v) hv1 hv2
            rw [hray]
            exact ((BC.tile k).trackA_disj_otherCol c oMid hcm hce).mono_right
              (raySeg_subset_range _ _ _)
      · rw [ite_eq_right hu1]
        by_cases hu2 : (slot k u).1 = jOf k + 1
        · rw [ite_eq_left hu2]
          by_cases hv1 : (slot k v).1 = jOf k
          · rw [ite_eq_left hv1]; exact (BC.tile k).disjoint_AB.symm
          · rw [ite_eq_right hv1]
            by_cases hv2 : (slot k v).1 = jOf k + 1
            · exact (hr (Fin.ext (hu2.trans hv2.symm))).elim
            · rw [ite_eq_right hv2]
              obtain ⟨c, hcm, _, hray⟩ := hpassive_col (slot k v) hv1 hv2
              rw [hray]
              exact ((BC.tile k).trackB_disj_otherCol c oMid hcm).mono_right
                (raySeg_subset_range _ _ _)
        · rw [ite_eq_right hu2]
          by_cases hv1 : (slot k v).1 = jOf k
          · rw [ite_eq_left hv1]
            obtain ⟨c, hcm, hce, hray⟩ := hpassive_col (slot k u) hu1 hu2
            rw [hray]
            exact ((BC.tile k).trackA_disj_otherCol c oMid hcm hce).symm.mono_left
              (raySeg_subset_range _ _ _)
          · rw [ite_eq_right hv1]
            by_cases hv2 : (slot k v).1 = jOf k + 1
            · rw [ite_eq_left hv2]
              obtain ⟨c, hcm, _, hray⟩ := hpassive_col (slot k u) hu1 hu2
              rw [hray]
              exact ((BC.tile k).trackB_disj_otherCol c oMid hcm).symm.mono_left
                (raySeg_subset_range _ _ _)
            · rw [ite_eq_right hv2]
              have hne_ray : inRay k (slot k u) ≠ inRay k (slot k v) :=
                (hinRay_mono k).injective.ne hr
              exact (hR hne_ray).mono (raySeg_subset_range _ _ _)
                (raySeg_subset_range _ _ _)
  -- 6. Connectivity and entry/exit endpoints of every piece:
  have hlayer_conn : ∀ k s u, (G.induce (layerPiece k s u)).Connected := by
    intro k s u
    dsimp only [layerPiece]
    by_cases hact : slot k u = shiftActiveIdx s.1 s.2
    · rw [ite_eq_left hact]
      exact (BC.layers k s).horizInterval_connected min_le_max
    · rw [ite_eq_right hact]
      exact connected_induce_raySeg _ (BC.layers k s).lo_le_hi
  have hlayer_start : ∀ k s u,
      (R (pos k s.1 (slot k u))).1 (BC.layers k s).lo ∈ layerPiece k s u := by
    intro k s u
    dsimp only [layerPiece]
    split_ifs with hact
    · rw [hact]
      exact raySeg_subset_horizInterval (BC.layers k s) (min_le_left _ _) (le_max_left _ _)
        ⟨(BC.layers k s).lo, le_rfl, (BC.layers k s).lo_le_hi, rfl⟩
    · exact ⟨(BC.layers k s).lo, le_rfl, (BC.layers k s).lo_le_hi, rfl⟩
  have hlayer_end : ∀ k s u,
      (R (pos k (s.1 + 1) (slot k u))).1 (BC.layers k s).hi ∈ layerPiece k s u := by
    intro k s u
    dsimp only [layerPiece]
    split_ifs with hact
    · rw [hact]
      exact raySeg_subset_horizInterval (BC.layers k s) (min_le_right _ _) (le_max_right _ _)
        ⟨(BC.layers k s).hi, (BC.layers k s).lo_le_hi, le_rfl, rfl⟩
    · have heq : pos k (s.1 + 1) (slot k u) = pos k s.1 (slot k u) :=
        shiftPos_step_eq_of_ne (arrRay k) (inRay k) s.2 hact
      rw [heq]
      exact ⟨(BC.layers k s).hi, (BC.layers k s).lo_le_hi, le_rfl, rfl⟩
  have hgap_conn : ∀ k s u, (G.induce (gapPiece k s u)).Connected := fun k s u ↦ by
    have hord := BC.layers_ord k ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩
      (by change s.1 < s.1 + 1; omega)
    exact connected_induce_raySeg _ (by omega)
  have htile_conn : ∀ k u, (G.induce (tilePiece k u)).Connected := by
    intro k u
    dsimp only [tilePiece]
    by_cases h1 : (slot k u).1 = jOf k
    · rw [ite_eq_left h1]; exact (BC.tile k).trackA_conn
    · rw [ite_eq_right h1]
      by_cases h2 : (slot k u).1 = jOf k + 1
      · rw [ite_eq_left h2]; exact (BC.tile k).trackB_conn
      · rw [ite_eq_right h2]; exact connected_induce_raySeg _ (BC.tile k).n₀_lt_hi
  have htile_start : ∀ k u, (R (inRay k (slot k u))).1 (BC.nMid k + 1) ∈ tilePiece k u := by
    intro k u
    dsimp only [tilePiece]
    split_ifs with h1 h2
    · rw [← htileEntry_eq k (slot k u) h1]; exact (BC.tile k).startA_mem
    · rw [hinRay_B k (slot k u) h2]; exact (BC.tile k).startB_mem
    · exact ⟨BC.nMid k + 1, le_rfl, (BC.tile k).n₀_lt_hi, rfl⟩
  have htile_end : ∀ k u, (R (exitRayPre k (slot k u))).1 (BC.tile k).hi ∈ tilePiece k u := by
    intro k u
    dsimp only [tilePiece]
    split_ifs with h1 h2
    · rw [← htileExit_eq k (slot k u) h1]; exact (BC.tile k).endA_mem
    · rw [hexitRay_B k (slot k u) h2]; exact (BC.tile k).endB_mem
    · rw [hin_eq_exit_passive k (slot k u) h1 h2]
      exact ⟨(BC.tile k).hi, (BC.tile k).n₀_lt_hi, le_rfl, rfl⟩
  have hblockGap_conn : ∀ k hk u, (G.induce (blockGapPiece k hk u)).Connected := fun k hk u ↦ by
    have hord := BC.block_ord k ⟨k.1 + 1, hk⟩ (by change k.1 < k.1 + 1; omega)
    exact connected_induce_raySeg _ (by omega)
  -- Assemble each full stage `k` for label `u` and prove it is connected:
  let routeBlock (k : Fin B) (u : Fin m) : Set V :=
    (⋃ s : Fin (2 * m), layerPiece k s u) ∪ (⋃ s : Fin (2 * m - 1), gapPiece k s u)
  have hrouteBlock_conn : ∀ k u, (G.induce (routeBlock k u)).Connected := by
    intro k u
    let pref (d : ℕ) : Set V :=
      (⋃ s : {s : Fin (2 * m) // s.1 ≤ d}, layerPiece k s.1 u) ∪
        (⋃ s : {s : Fin (2 * m - 1) // s.1 < d}, gapPiece k s.1 u)
    have hpref : ∀ d (hd : d < 2 * m), (G.induce (pref d)).Connected := by
      intro d
      induction d with
      | zero =>
        intro hd
        have heq : pref 0 = layerPiece k ⟨0, hd⟩ u := by
          ext v
          simp only [pref, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (⟨⟨s, hs⟩, hv⟩ | ⟨⟨s, hs⟩, _⟩)
            · have : s = ⟨0, hd⟩ := Fin.ext (by change s.1 = 0; omega)
              exact this ▸ hv
            · omega
          · intro hv; exact .inl ⟨⟨⟨0, hd⟩, le_rfl⟩, hv⟩
        rw [heq]; exact hlayer_conn k ⟨0, hd⟩ u
      | succ d ih =>
        intro hd
        have hconn_d := ih (by omega)
        let s₀ : Fin (2 * m) := ⟨d, by omega⟩
        let s₁ : Fin (2 * m) := ⟨d + 1, hd⟩
        let sg : Fin (2 * m - 1) := ⟨d, by omega⟩
        have hord := BC.layers_ord k s₀ s₁ (by change d < d + 1; omega)
        have hconn_gap : (G.induce (pref d ∪ gapPiece k sg u)).Connected :=
          connected_induce_union_of_adj' hconn_d (hgap_conn k sg u)
            (.inl (Set.mem_iUnion.mpr ⟨⟨s₀, le_rfl⟩, hlayer_end k s₀ u⟩))
            ⟨(BC.layers k s₀).hi + 1, le_rfl,
              by change (BC.layers k s₀).hi + 1 ≤ (BC.layers k s₁).lo - 1; omega, rfl⟩
            ((R (pos k (d + 1) (slot k u))).adj (BC.layers k s₀).hi)
        have hlo_sub : (BC.layers k s₁).lo - 1 + 1 = (BC.layers k s₁).lo := by omega
        have hconn_next :
            (G.induce ((pref d ∪ gapPiece k sg u) ∪ layerPiece k s₁ u)).Connected :=
          connected_induce_union_of_adj' hconn_gap (hlayer_conn k s₁ u)
            (.inr ⟨(BC.layers k s₁).lo - 1,
              by change (BC.layers k s₀).hi + 1 ≤ (BC.layers k s₁).lo - 1; omega,
              le_rfl, rfl⟩)
            (hlayer_start k s₁ u)
            (hlo_sub ▸ (R (pos k (d + 1) (slot k u))).adj ((BC.layers k s₁).lo - 1))
        have heq : pref (d + 1) = (pref d ∪ gapPiece k sg u) ∪ layerPiece k s₁ u := by
          ext v
          simp only [pref, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (⟨⟨s, hs⟩, hv⟩ | ⟨⟨s, hs⟩, hv⟩)
            · by_cases hsd : s.1 ≤ d
              · exact .inl (.inl (.inl ⟨⟨s, hsd⟩, hv⟩))
              · have hs1 : s = s₁ := Fin.ext (by change s.1 = d + 1; omega)
                exact .inr (hs1 ▸ hv)
            · by_cases hsd : s.1 < d
              · exact .inl (.inl (.inr ⟨⟨s, hsd⟩, hv⟩))
              · have hsg : s = sg := Fin.ext (by change s.1 = d; omega)
                exact .inl (.inr (hsg ▸ hv))
          · rintro (((⟨⟨s, hs⟩, hv⟩ | ⟨⟨s, hs⟩, hv⟩) | hv) | hv)
            · exact .inl ⟨⟨s, by omega⟩, hv⟩
            · exact .inr ⟨⟨s, by omega⟩, hv⟩
            · exact .inr ⟨⟨sg, by dsimp [sg]; omega⟩, hv⟩
            · exact .inl ⟨⟨s₁, le_rfl⟩, hv⟩
        rw [heq]; exact hconn_next
    have heq_full : routeBlock k u = pref (2 * m - 1) := by
      ext v
      simp only [routeBlock, pref, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨s, hv⟩ | ⟨s, hv⟩)
        · exact .inl ⟨⟨s, by omega⟩, hv⟩
        · exact .inr ⟨⟨s, by omega⟩, hv⟩
      · rintro (⟨⟨s, _⟩, hv⟩ | ⟨⟨s, _⟩, hv⟩)
        · exact .inl ⟨s, hv⟩
        · exact .inr ⟨s, hv⟩
    rw [heq_full]
    exact hpref (2 * m - 1) (by omega)
  let stageSet (k : Fin B) (u : Fin m) : Set V := routeBlock k u ∪ tilePiece k u
  have hstage_conn : ∀ k u, (G.induce (stageSet k u)).Connected := by
    intro k u
    let sLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hpos_end : pos k (sLast.1 + 1) (slot k u) = inRay k (slot k u) := by
      have heq : sLast.1 + 1 = 2 * m := by dsimp [sLast]; omega
      dsimp only [pos]; rw [heq, shiftPos_end]
    have hmem_last : (R (inRay k (slot k u))).1 (BC.nMid k) ∈ routeBlock k u := by
      have h1 := hlayer_end k sLast u
      rw [hpos_end, ← BC.nMid_eq k] at h1
      exact .inl (Set.mem_iUnion.mpr ⟨sLast, h1⟩)
    exact connected_induce_union_of_adj' (hrouteBlock_conn k u) (htile_conn k u)
      hmem_last (htile_start k u) ((R (inRay k (slot k u))).adj (BC.nMid k))
  -- Branch set `φ u := ⋃ sl : StageSlice B m, slicePiece sl u`:
  let φ (u : Fin m) : Set V := ⋃ sl : StageSlice B m, slicePiece sl u
  have hφ_conn : ∀ u : Fin m, (G.induce (φ u)).Connected := by
    intro u
    let prefB (d : ℕ) (hd : d < B) : Set V :=
      (⋃ k : {k : Fin B // k.1 ≤ d}, stageSet k.1 u) ∪
        (⋃ k : {k : Fin B // k.1 < d}, blockGapPiece k.1 (by omega) u)
    have hprefB : ∀ d (hd : d < B), (G.induce (prefB d hd)).Connected := by
      intro d
      induction d with
      | zero =>
        intro hd
        have heq : prefB 0 hd = stageSet ⟨0, hd⟩ u := by
          ext v
          simp only [prefB, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (⟨⟨k, hk⟩, hv⟩ | ⟨⟨k, hk⟩, _⟩)
            · have : k = ⟨0, hd⟩ := Fin.ext (by change k.1 = 0; omega)
              exact this ▸ hv
            · omega
          · intro hv; exact .inl ⟨⟨⟨0, hd⟩, le_rfl⟩, hv⟩
        rw [heq]; exact hstage_conn ⟨0, hd⟩ u
      | succ d ih =>
        intro hd
        have hd_lt : d < B := by omega
        have hconn_d := ih hd_lt
        let k₀ : Fin B := ⟨d, hd_lt⟩
        let k₁ : Fin B := ⟨d + 1, hd⟩
        have hk₀_lt : k₀.1 + 1 < B := hd
        have hord := BC.block_ord k₀ k₁ (by change d < d + 1; omega)
        have hconn_bg : (G.induce (prefB d hd_lt ∪ blockGapPiece k₀ hk₀_lt u)).Connected :=
          connected_induce_union_of_adj' hconn_d (hblockGap_conn k₀ hk₀_lt u)
            (.inl (Set.mem_iUnion.mpr ⟨⟨k₀, le_rfl⟩, .inr (htile_end k₀ u)⟩))
            ⟨(BC.tile k₀).hi + 1, le_rfl,
              by change (BC.tile k₀).hi + 1 ≤
                (BC.layers k₁ ⟨0, by omega⟩).lo - 1; omega, rfl⟩
            ((R (exitRayPre k₀ (slot k₀ u))).adj (BC.tile k₀).hi)
        have hlo_sub : (BC.layers k₁ ⟨0, by omega⟩).lo - 1 + 1 =
            (BC.layers k₁ ⟨0, by omega⟩).lo := by omega
        have hstart_k₁ : (R (exitRayPre k₀ (slot k₀ u))).1
            (BC.layers k₁ ⟨0, by omega⟩).lo ∈ stageSet k₁ u := by
          have h1 := hlayer_start k₁ ⟨0, by omega⟩ u
          have hpos0 : pos k₁ 0 (slot k₁ u) = exitRayPre k₀ (slot k₀ u) := by
            dsimp only [pos]; rw [shiftPos_zero]
            exact harr_next k₀ hk₀_lt u
          rw [hpos0] at h1
          exact .inl (.inl (Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, h1⟩))
        have hconn_next :
            (G.induce ((prefB d hd_lt ∪ blockGapPiece k₀ hk₀_lt u) ∪
              stageSet k₁ u)).Connected :=
          connected_induce_union_of_adj' hconn_bg (hstage_conn k₁ u)
            (.inr ⟨(BC.layers k₁ ⟨0, by omega⟩).lo - 1,
              by change (BC.tile k₀).hi + 1 ≤ (BC.layers k₁ ⟨0, by omega⟩).lo - 1; omega,
              le_rfl, rfl⟩)
            hstart_k₁
            (hlo_sub ▸ (R (exitRayPre k₀ (slot k₀ u))).adj
              ((BC.layers k₁ ⟨0, by omega⟩).lo - 1))
        have heq :
            prefB (d + 1) hd =
              (prefB d hd_lt ∪ blockGapPiece k₀ hk₀_lt u) ∪ stageSet k₁ u := by
          ext v
          simp only [prefB, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (⟨⟨k, hk⟩, hv⟩ | ⟨⟨k, hk⟩, hv⟩)
            · by_cases hkd : k.1 ≤ d
              · exact .inl (.inl (.inl ⟨⟨k, hkd⟩, hv⟩))
              · have hk1 : k = k₁ := Fin.ext (by change k.1 = d + 1; omega)
                exact .inr (hk1 ▸ hv)
            · by_cases hkd : k.1 < d
              · exact .inl (.inl (.inr ⟨⟨k, hkd⟩, hv⟩))
              · have hk0 : k = k₀ := Fin.ext (by change k.1 = d; omega)
                subst hk0
                exact .inl (.inr hv)
          · rintro (((⟨⟨k, hk⟩, hv⟩ | ⟨⟨k, hk⟩, hv⟩) | hv) | hv)
            · exact .inl ⟨⟨k, by omega⟩, hv⟩
            · exact .inr ⟨⟨k, by omega⟩, hv⟩
            · exact .inr ⟨⟨k₀, by dsimp [k₀]; omega⟩, hv⟩
            · exact .inl ⟨⟨k₁, le_rfl⟩, hv⟩
        rw [heq]; exact hconn_next
    have heq_φ : φ u = prefB (B - 1) (by omega) := by
      ext v
      simp only [φ, prefB, stageSet, routeBlock, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨sl, hv⟩
        cases sl with
        | routeLayer k s => exact .inl ⟨⟨k, by omega⟩, .inl (.inl ⟨s, hv⟩)⟩
        | routeGap k s => exact .inl ⟨⟨k, by omega⟩, .inl (.inr ⟨s, hv⟩)⟩
        | tile k => exact .inl ⟨⟨k, by omega⟩, .inr hv⟩
        | blockGap k hk => exact .inr ⟨⟨k, by omega⟩, hv⟩
      · rintro (⟨⟨k, _⟩, (⟨s, hv⟩ | ⟨s, hv⟩) | hv⟩ | ⟨⟨k, hk⟩, hv⟩)
        · exact ⟨.routeLayer k s, hv⟩
        · exact ⟨.routeGap k s, hv⟩
        · exact ⟨.tile k, hv⟩
        · exact ⟨.blockGap k (by omega), hv⟩
    rw [heq_φ]
    exact hprefB (B - 1) (by omega)
  -- Assemble `G.HasCliqueMinor m`:
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨φ, fun u ↦ ?_, hφ_conn, ?_, ?_⟩
  · obtain ⟨⟨x, hx⟩⟩ := (hφ_conn u).nonempty
    exact ⟨x, hx⟩
  · intro u v huv
    dsimp only [φ]
    rw [Set.disjoint_iUnion_left]
    intro sl₁
    rw [Set.disjoint_iUnion_right]
    intro sl₂
    by_cases hsl : sl₁ = sl₂
    · subst hsl; exact hpiece_disj sl₁ huv
    · exact (hcarrier_disj hsl).mono (hpiece_sub sl₁ u) (hpiece_sub sl₂ v)
  · intro u v huv
    obtain ⟨k, hk⟩ := hmoves u v huv
    obtain ⟨a, haA, b, hbB, hab⟩ := (BC.tile k).adj_AB
    have hmem_tile : ∀ w : Fin m, tilePiece k w ⊆ φ w := fun w ↦
      Set.subset_iUnion (fun sl ↦ slicePiece sl w) (.tile k)
    rcases hk with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hsu : (slot k u).1 = jOf k := by
        dsimp only [slot, σ]
        rw [← hu, (moveState hℓ moves k.castSucc).symm_apply_apply]
      have hsv : (slot k v).1 = jOf k + 1 := by
        dsimp only [slot, σ]
        rw [← hv, (moveState hℓ moves k.castSucc).symm_apply_apply]
      have ha_u : a ∈ tilePiece k u := by
        dsimp only [tilePiece]; rw [ite_eq_left hsu]; exact haA
      have hb_v : b ∈ tilePiece k v := by
        dsimp only [tilePiece]; rw [ite_eq_right (by omega), ite_eq_left hsv]; exact hbB
      exact ⟨a, hmem_tile u ha_u, b, hmem_tile v hb_v, hab⟩
    · have hsv : (slot k v).1 = jOf k := by
        dsimp only [slot, σ]
        rw [← hv, (moveState hℓ moves k.castSucc).symm_apply_apply]
      have hsu : (slot k u).1 = jOf k + 1 := by
        dsimp only [slot, σ]
        rw [← hu, (moveState hℓ moves k.castSucc).symm_apply_apply]
      have hb_u : b ∈ tilePiece k u := by
        dsimp only [tilePiece]; rw [ite_eq_right (by omega), ite_eq_left hsu]; exact hbB
      have ha_v : a ∈ tilePiece k v := by
        dsimp only [tilePiece]; rw [ite_eq_left hsv]; exact haA
      exact ⟨b, hmem_tile u hb_u, a, hmem_tile v ha_v, hab.symm⟩

end CliqueFromUniformChain

section MainTheorem

variable {V : Type u}

/-- **Clique-Minor Forcing from a Tile-Stage Builder**: if a locally finite, vertex-transitive,
one-ended simple graph `G` admits a `TileStage` builder on every cofinal
`(2 * m + 1) * (2 * S + 3)`-ray comb system (for some `S ≥ 1`), then `G` contains `K_m` as a
minor for every `m : ℕ`. -/
theorem forall_hasCliqueMinor_of_tileStage_builder
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    (S : ℕ) (hS : 1 ≤ S)
    (htile : ∀ (m : ℕ), 2 ≤ m →
      ∀ (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray),
      Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)) →
      (∀ (F : Set V), F.Finite → ∀ n₀ : ℕ,
        ∃ L : CombLayer G R, n₀ ≤ L.lo ∧ Disjoint L.verts F) →
      ∀ (F : Set V), F.Finite → ∀ (n₀ : ℕ),
      (∀ i, raySeg (R i) 0 n₀ ⊆ F) →
      (∀ i n, n₀ < n → (R i).1 n ∉ F) →
      Nonempty (TileStage G R ⟨0, by omega⟩ ⟨S + 1, by omega⟩
        ⟨2 * S + 2, by omega⟩ F n₀)) :
    ∀ m : ℕ, G.HasCliqueMinor m := by
  classical
  intro m
  by_cases hm0 : m = 0
  · subst hm0
    rw [hasCliqueMinor_iff, isMinor_iff]
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hconn : G.Connected := hvt.connected_of_isOneEnded h1
    obtain ⟨v₀⟩ := hconn.nonempty
    rw [hasCliqueMinor_iff, isMinor_iff]
    refine ⟨fun _ ↦ {v₀}, fun _ ↦ ⟨v₀, rfl⟩, fun _ ↦ ?_,
      fun i j hne ↦ (hne (Subsingleton.elim i j)).elim,
      fun i j hadj ↦ (hadj.ne (Subsingleton.elim i j)).elim⟩
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v₀, rfl⟩⟩⟩
    have heq : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst heq; rfl
  have hm : 2 ≤ m := by omega
  let W : ℕ := 2 * S + 3
  let K : ℕ := (2 * m + 1) * W
  have hK : 2 ≤ K := by
    have h1' : 5 ≤ 2 * m + 1 := by omega
    have h2' : 5 ≤ W := by dsimp [W]; omega
    exact le_trans (by decide : 2 ≤ 5 * 5) (Nat.mul_le_mul h1' h2')
  rcases exists_hasCliqueMinor_or_cofinal_combRays G hvt h1 m K hm hK with
    hmin | ⟨R, hR, hcofinal⟩
  · exact hmin
  let oWest : Fin W := ⟨0, by omega⟩
  let oMid : Fin W := ⟨S + 1, by omega⟩
  let oEast : Fin W := ⟨2 * S + 2, by omega⟩
  have hWM : oWest.1 < oMid.1 := by dsimp [oWest, oMid]; omega
  have hME : oMid.1 < oEast.1 := by dsimp [oMid, oEast]; omega
  have hWE_rev : W - 1 - oWest.1 = oEast.1 := rfl
  have hM_rev : W - 1 - oMid.1 = oMid.1 := by dsimp [W, oMid]; omega
  let B : ℕ := routeBudget m
  have hB_pos : 0 < B := by
    have h1' : 0 < 2 * m := Nat.mul_pos (by decide) (by omega)
    have h2' : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos h1' h2'
  let N : ℕ := (2 * m + 2) * B
  obtain ⟨BC⟩ := build_blockChain hm hR hcofinal
    (fun F hF n₀ hpref htail ↦ htile m hm R hR hcofinal F hF n₀ hpref htail) N
  -- Pigeonhole over the `2 * m + 2` exit column outcomes `Option (Fin (2 * m + 1))`:
  let exitCol (t : Fin N) : Option (Fin (2 * m + 1)) := Prod.fst <$> (BC.tile t).exitSpec
  have hcard_opt : (Finset.univ : Finset (Option (Fin (2 * m + 1)))).card = 2 * m + 2 := by
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hcard_lt : (Finset.univ : Finset (Option (Fin (2 * m + 1)))).card * (B - 1) <
      (Finset.univ : Finset (Fin N)).card := by
    rw [hcard_opt, Finset.card_univ, Fintype.card_fin]
    have hmul : (2 * m + 2) * (B - 1) + (2 * m + 2) = (2 * m + 2) * B := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hB_pos]
    dsimp only [N]; omega
  obtain ⟨cOpt, -, hfib_gt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := exitCol) (fun _ _ ↦ Finset.mem_univ _) hcard_lt
  let fib : Finset (Fin N) := Finset.univ.filter fun t ↦ exitCol t = cOpt
  have hfib_ge : B ≤ fib.card := by change B - 1 < fib.card at hfib_gt; omega
  let eFib := fib.orderEmbOfFin rfl
  let idx (k : Fin B) : Fin N := eFib ⟨k.1, lt_of_lt_of_le k.2 hfib_ge⟩
  have hidx_mono : StrictMono idx := fun k₁ k₂ hlt ↦
    eFib.strictMono (show (⟨k₁.1, _⟩ : Fin fib.card) < ⟨k₂.1, _⟩ from hlt)
  have hidx_col (k : Fin B) : exitCol (idx k) = cOpt :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem fib rfl _)).2
  let BC' : BlockChain G hm R oWest oMid oEast B := BC.subseq idx hidx_mono
  cases cOpt with
  | none =>
    have hnone : ∀ k : Fin B, (BC'.tile k).exitSpec = none := fun k ↦ by
      have hk := hidx_col k
      dsimp only [BC', BlockChain.subseq, exitCol] at hk ⊢
      cases hsp : (BC.tile (idx k)).exitSpec with
      | none => rfl
      | some p => rw [hsp] at hk; cases hk
    exact hasCliqueMinor_of_uniform_blockChain hm hR hWM hME
      (show 0 < m by omega) (show m < 2 * m + 1 by omega) BC' (fun _ ↦ oEast)
      (.inl ⟨rfl, rfl, fun k ↦ ⟨hnone k, rfl⟩⟩)
  | some c =>
    have hsome : ∀ k : Fin B, ∃ o : Fin W, (BC'.tile k).exitSpec = some (c, o) := fun k ↦ by
      have hk := hidx_col k
      dsimp only [BC', BlockChain.subseq, exitCol] at hk ⊢
      cases hsp : (BC.tile (idx k)).exitSpec with
      | none => rw [hsp] at hk; cases hk
      | some p =>
        rw [hsp] at hk
        have hc_eq : p.1 = c := Option.some.inj hk
        exact ⟨p.2, by rw [← hc_eq]⟩
    have hc_ne_m : c.1 ≠ m := by
      obtain ⟨o₀, ho₀⟩ := hsome ⟨0, hB_pos⟩
      exact (BC'.tile ⟨0, hB_pos⟩).exitCol_ne c o₀ ho₀
    by_cases hlt : c.1 < m
    · -- Left jump: mirror across `revRays R` to get a uniform right jump!
      let BC_rev := BC'.reverseLeftJump hWE_rev hM_rev hlt hsome
      let ℓ : ℕ := m - 1 - c.1
      have hℓ : ℓ < m := by dsimp [ℓ]; omega
      have hcExit : m + 1 + ℓ < 2 * m + 1 := by omega
      let oExit (k : Fin B) : Fin W := ⟨W - 1 - (hsome k).choose.1, by omega⟩
      have hspec_rev : ∀ k : Fin B,
          (BC_rev.tile k).exitSpec = some (⟨m + 1 + ℓ, hcExit⟩, oExit k) := fun k ↦ by
        change some ((⟨2 * m - c.1, by omega⟩ : Fin (2 * m + 1)), oExit k) =
          some (⟨m + 1 + ℓ, hcExit⟩, oExit k)
        congr 1; apply Prod.ext
        · exact Fin.ext (by dsimp [ℓ]; omega)
        · rfl
      exact hasCliqueMinor_of_uniform_blockChain hm (revRays_pairwise_disj hR) hWM hME
        hℓ hcExit BC_rev oExit (.inr ⟨rfl, hspec_rev⟩)
    · -- Right jump: `m < c.1 < 2 * m + 1`
      let ℓ : ℕ := c.1 - (m + 1)
      have hℓ : ℓ < m := by have := c.2; dsimp [ℓ]; omega
      have hcExit : m + 1 + ℓ < 2 * m + 1 := by omega
      let oExit (k : Fin B) : Fin W := (hsome k).choose
      have hspec_r : ∀ k : Fin B,
          (BC'.tile k).exitSpec = some (⟨m + 1 + ℓ, hcExit⟩, oExit k) := fun k ↦ by
        rw [(hsome k).choose_spec]
        congr 1; apply Prod.ext
        · exact Fin.ext (by dsimp [ℓ]; omega)
        · rfl
      exact hasCliqueMinor_of_uniform_blockChain hm hR hWM hME
        hℓ hcExit BC' oExit (.inr ⟨rfl, hspec_r⟩)

end MainTheorem

end SimpleGraph
