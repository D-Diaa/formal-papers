/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.FrontierMeasure

/-!
# Fiber Limits and Non-Closed Frontier Transfer

Develops the non-closed segment-IVT frontier transfer lemma
`HausdorffLimit.frontier_subset_of_subset_of_frontier_subset` and thickened-slab fiber
approximation for Speissegger's compact Hausdorff limit class `IsCompactLimit D` (`ℋ_n(D)`):

* `IsCompactLimit.exists_fiber_approx_fixed_data`
* `IsCompactLimit.fiber_left_one`
* `IsCompactLimit.cast_dim`
* `IsCompactLimit.fiber_right_one`
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Real

private lemma fl_splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    OMinimalStructure.splitLeft (p := p) (n := n) z i = z (Fin.castAdd n i) := rfl

private lemma fl_splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    OMinimalStructure.splitRight (p := p) (n := n) z j = z (Fin.natAdd p j) := rfl

private lemma fl_squashPi_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    OMinimalStructure.squashPi x i = OMinimalStructure.squash (x i) := rfl

/-! ### 1. Non-Closed Segment-IVT Frontier Transfer and Thickened-Slab Fiber Approximation -/

/-- Non-closed segment-IVT transfer of frontiers under Hausdorff convergence: if `F m ⊆ X` for all
`m`, `HausdorffLimit F (closure X)`, `HausdorffLimit K Z` (`Z` closed), and `frontier (F m) ⊆ K m`
for all `m`, then `frontier X ⊆ Z`. -/
theorem HausdorffLimit.frontier_subset_of_subset_of_frontier_subset {n : ℕ}
    {X : Set (Fin n → ℝ)} {F K : ℕ → Set (Fin n → ℝ)} {Z : Set (Fin n → ℝ)}
    (hF_sub : ∀ m, F m ⊆ X) (hFX : HausdorffLimit F (closure X))
    (hZ_cl : IsClosed Z) (hKZ : HausdorffLimit K Z)
    (hfr : ∀ m, frontier (F m) ⊆ K m) :
    frontier X ⊆ Z := by
  intro x hx
  rw [← hZ_cl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hx_cl : x ∈ closure X := hx.1
  have hx_compl : x ∈ closure Xᶜ := by rw [closure_compl]; exact hx.2
  obtain ⟨u, huXc, hxu⟩ := Metric.mem_closure_iff.mp hx_compl (ε / 4) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hFX (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hKZ (ε / 4) (by linarith)
  let m := max N₁ N₂
  have hm₁ := hN₁ m (le_max_left N₁ N₂)
  have hm₂ := hN₂ m (le_max_right N₁ N₂)
  have hu_not : u ∉ F m := fun huFm ↦ huXc (hF_sub m huFm)
  obtain ⟨v, hvFm, hvx⟩ := hm₁.2 x hx_cl
  have hxv : dist x v < ε / 4 := dist_comm v x ▸ hvx
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • u + t • v
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ1 : γ 1 = v := by simp [γ]
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ F m}
  have hT_ne : T.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, hγ1.symm ▸ hvFm⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf T
  have ht₀_ge : 0 ≤ t₀ := le_csInf hT_ne fun _ ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ 1 := csInf_le hT_bdd ⟨⟨by norm_num, le_rfl⟩, hγ1.symm ▸ hvFm⟩
  have hγt₀_cl : γ t₀ ∈ closure (F m) := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt η hη
    obtain ⟨t, htT, htt₀⟩ := exists_lt_of_csInf_lt hT_ne (show t₀ < t₀ + ρ by linarith)
    have ht_ge : t₀ ≤ t := csInf_le hT_bdd htT
    have hdt : dist t t₀ < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith
    exact ⟨γ t, htT.2, dist_comm (γ t) (γ t₀) ▸ hρ_ball hdt⟩
  have hγt₀_not_int : γ t₀ ∉ interior (F m) := by
    rcases eq_or_lt_of_le ht₀_ge with ht0 | ht0
    · rw [← ht0, hγ0]
      exact fun hint ↦ hu_not (interior_subset hint)
    · change γ t₀ ∈ (interior (F m))ᶜ
      rw [← closure_compl]
      rw [Metric.mem_closure_iff]
      intro η hη
      obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt η hη
      let t : ℝ := max 0 (t₀ - ρ / 2)
      have ht_ge : 0 ≤ t := le_max_left _ _
      have ht_lt : t < t₀ := max_lt ht0 (by linarith)
      have ht_le1 : t ≤ 1 := ht_lt.le.trans ht₀_le
      have hγt_not : γ t ∉ F m := fun hmem ↦
        not_le_of_gt ht_lt (csInf_le hT_bdd ⟨⟨ht_ge, ht_le1⟩, hmem⟩)
      have hdt : dist t t₀ < ρ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        have : t₀ - ρ / 2 ≤ t := le_max_right _ _
        linarith
      exact ⟨γ t, hγt_not, dist_comm (γ t) (γ t₀) ▸ hρ_ball hdt⟩
  have hγt₀_K : γ t₀ ∈ K m := hfr m ⟨hγt₀_cl, hγt₀_not_int⟩
  obtain ⟨z, hzZ, hγz⟩ := hm₂.1 (γ t₀) hγt₀_K
  have hduγ : dist u (γ t₀) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : u - γ t₀ = t₀ • (u - v) := by
      ext i; simp only [γ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀_ge]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le
  have hduv : dist u v < ε / 2 := by
    calc dist u v ≤ dist u x + dist x v := dist_triangle u x v
      _ = dist x u + dist x v := by rw [dist_comm u x]
      _ < ε / 4 + ε / 4 := by linarith
      _ = ε / 2 := by ring
  refine ⟨z, hzZ, ?_⟩
  calc dist x z ≤ dist x (γ t₀) + dist (γ t₀) z := dist_triangle x (γ t₀) z
    _ ≤ (dist x u + dist u (γ t₀)) + dist (γ t₀) z := by linarith [dist_triangle x u (γ t₀)]
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- Coordinate reindexing helper moving coordinate `0` of `1 + n` into the projected-out
`1 + r` coordinates. -/
private def fiberSwapEquiv (n r : ℕ) : Fin ((1 + n) + r) ≃ Fin (n + (1 + r)) where
  toFun := Fin.addCases
    (Fin.addCases (fun a ↦ Fin.natAdd n (Fin.castAdd r a)) (fun i ↦ Fin.castAdd (1 + r) i))
    (fun j ↦ Fin.natAdd n (Fin.natAdd 1 j))
  invFun := Fin.addCases
    (fun i ↦ Fin.castAdd r (Fin.natAdd 1 i))
    (Fin.addCases (fun a ↦ Fin.castAdd r (Fin.castAdd n a)) (fun j ↦ Fin.natAdd (1 + n) j))
  left_inv k := by
    refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) k
    · refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) c
      · simp
      · simp
    · simp
  right_inv k := by
    refine Fin.addCases (fun i ↦ ?_) (fun c ↦ ?_) k
    · simp
    · refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) c
      · simp
      · simp

/-- **Fixed-Data Thickened-Slab Fiber Approximation**: for any `B ∈ ℋ_{1 + n}(D)`, there exists a
SINGLE fixed Pfaffian family `(S', U', a', L')` with parameter dimension `p'` such that EVERY
coordinate fiber `B_t := {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ B}` is the Hausdorff
limit of fibers from that SAME family. -/
theorem IsCompactLimit.exists_fiber_approx_fixed_data {D : OMinimalStructure} {n : ℕ}
    {B : Set (Fin (1 + n) → ℝ)} (hB : IsCompactLimit D B) :
    ∃ (p' r' k' : ℕ) (S' : Set (Fin (p' + (n + r')) → ℝ))
      (U' : Fin k' → Set (Fin (n + r') → ℝ))
      (a' : Fin k' → (Fin (n + r') → ℝ) → Fin (n + r') → ℝ)
      (L' : Fin k' → Set (Fin (n + r') → ℝ)),
      D.IsDefinable S' ∧
      (∀ j, D.IsDefinable (U' j)) ∧ (∀ j, IsOpen (U' j)) ∧
      (∀ j, D.IsDefinableMap (U' j) (a' j)) ∧
      (∀ j, ContDiffOn ℝ 1 (a' j) (U' j)) ∧
      (∀ j, ∀ y ∈ U' j, a' j y ≠ 0) ∧
      (∀ j, IsRolleLeaf (U' j) (a' j) (L' j)) ∧
      ∀ t : ℝ, ∃ w' : ℕ → Fin p' → ℝ,
        HausdorffLimit
          (fun m ↦ (OMinimalStructure.splitLeft (p := n) (n := r') ∘
            OMinimalStructure.squashPi) ''
            {y : Fin (n + r') → ℝ | Fin.append (w' m) y ∈ S' ∧ ∀ j : Fin k', y ∈ L' j})
          {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ B} := by
  have hB_comp : IsCompact B := hB.isCompact
  obtain ⟨_, _, p, r, k, S, U, a, L, w_seq, hS, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL,
    hlim⟩ := hB
  let σ : Fin ((1 + n) + r) ≃ Fin (n + (1 + r)) := fiberSwapEquiv n r
  have hpull : ∀ j : Fin k, ∃ (Uj : Set (Fin (n + (1 + r)) → ℝ))
      (aj : (Fin (n + (1 + r)) → ℝ) → Fin (n + (1 + r)) → ℝ),
      D.IsDefinable Uj ∧ IsOpen Uj ∧ D.IsDefinableMap Uj aj ∧
      ContDiffOn ℝ 1 aj Uj ∧ (∀ y ∈ Uj, aj y ≠ 0) ∧
      IsRolleLeaf Uj aj {y' : Fin (n + (1 + r)) → ℝ | y' ∘ σ ∈ L j} := fun j ↦
    exists_rolleLeaf_preimage_comp_inj σ.injective
      (hU_def j) (hU_open j) (ha_def j) (ha_cd j) (ha_nz j) (hL j)
  choose U' a' hU'_def hU'_open ha'_def ha'_cd ha'_nz hL' using hpull
  let p' : ℕ := (p + 1) + 1
  let r' : ℕ := 1 + r
  let L' : Fin k → Set (Fin (n + r') → ℝ) := fun j ↦ {y' | y' ∘ σ ∈ L j}
  let idxS : Fin (p' + (n + r')) := Fin.natAdd p' (Fin.natAdd n (Fin.castAdd r (0 : Fin 1)))
  let idxT : Fin (p' + (n + r')) := Fin.castAdd (n + r') (Fin.last p).castSucc
  let idxD : Fin (p' + (n + r')) := Fin.castAdd (n + r') (Fin.last (p + 1))
  let eS : Fin (p + ((1 + n) + r)) → Fin (p' + (n + r')) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + r') i.castSucc.castSucc)
      (fun j ↦ Fin.natAdd p' (σ j))
  let S' : Set (Fin (p' + (n + r')) → ℝ) :=
    {z | z ∘ eS ∈ S ∧
      z idxT - z idxD ≤ OMinimalStructure.squash (z idxS) ∧
      OMinimalStructure.squash (z idxS) ≤ z idxT + z idxD}
  have hS'_def : D.IsDefinable S' := by
    have huniv : D.IsDefinable (Set.univ : Set (Fin (p' + (n + r')) → ℝ)) :=
      OMinimalStructure.IsDefinable.univ D _
    have h1 : D.IsDefinable {z : Fin (p' + (n + r')) → ℝ | z ∘ eS ∈ S} := hS.preimage_coord eS
    have hsq : D.IsDefinableFun Set.univ
        (fun z : Fin (p' + (n + r')) → ℝ ↦ OMinimalStructure.squash (z idxS)) :=
      (OMinimalStructure.IsDefinableFun.comp_map
        (OMinimalStructure.IsDefinableFun.squash_unary D)
        ⟨huniv, fun _ : Fin 1 ↦ OMinimalStructure.IsDefinableFun.proj huniv idxS⟩
        (fun _ _ ↦ Set.mem_univ _)).congr fun _ _ ↦ rfl
    have hlo : D.IsDefinableFun Set.univ
        (fun z : Fin (p' + (n + r')) → ℝ ↦ z idxT - z idxD) :=
      (OMinimalStructure.IsDefinableFun.proj huniv idxT).sub
        (OMinimalStructure.IsDefinableFun.proj huniv idxD)
    have hhi : D.IsDefinableFun Set.univ
        (fun z : Fin (p' + (n + r')) → ℝ ↦ z idxT + z idxD) :=
      (OMinimalStructure.IsDefinableFun.proj huniv idxT).add
        (OMinimalStructure.IsDefinableFun.proj huniv idxD)
    have h2 : D.IsDefinable {z : Fin (p' + (n + r')) → ℝ |
        z idxT - z idxD ≤ OMinimalStructure.squash (z idxS)} :=
      (OMinimalStructure.IsDefinable.le_fun hlo hsq).of_eq (by ext z; simp)
    have h3 : D.IsDefinable {z : Fin (p' + (n + r')) → ℝ |
        OMinimalStructure.squash (z idxS) ≤ z idxT + z idxD} :=
      (OMinimalStructure.IsDefinable.le_fun hsq hhi).of_eq (by ext z; simp)
    exact (h1.inter (h2.inter h3)).of_eq (by
      ext z; simp only [S', Set.mem_inter_iff, Set.mem_ofPred_eq])
  refine ⟨p', r', k, S', U', a', L', hS'_def, hU'_def, hU'_open, ha'_def, ha'_cd, ha'_nz, hL',
    fun t ↦ ?_⟩
  let F : (Fin p → ℝ) → Set (Fin (1 + n) → ℝ) := fun w ↦
    (OMinimalStructure.splitLeft (p := 1 + n) (n := r) ∘ OMinimalStructure.squashPi) ''
      {y : Fin ((1 + n) + r) → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}
  let G : (Fin p → ℝ) → ℝ → Set (Fin n → ℝ) := fun w δ ↦
    (OMinimalStructure.splitLeft (p := n) (n := r') ∘ OMinimalStructure.squashPi) ''
      {y' : Fin (n + r') → ℝ |
        Fin.append (Fin.snoc (Fin.snoc w t) δ) y' ∈ S' ∧ ∀ j : Fin k, y' ∈ L' j}
  have hG_eq : ∀ w δ, G w δ =
      {x : Fin n → ℝ | ∃ s : ℝ, |s - t| ≤ δ ∧ Fin.append (fun _ : Fin 1 ↦ s) x ∈ F w} := by
    intro w δ
    ext x
    simp only [G, F, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨y', ⟨hy'S, hy'L⟩, rfl⟩
      let y : Fin ((1 + n) + r) → ℝ := y' ∘ σ
      have heS_app : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' ∘ eS = Fin.append w y := by
        ext q
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
        · simp [eS, p', Fin.snoc_castSucc]
        · simp [eS, y, p']
      have hidxT : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' idxT = t := by
        simp [idxT, p', Fin.snoc_castSucc]
      have hidxD : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' idxD = δ := by
        simp [idxD, p']
      have hidxS : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' idxS =
          y (Fin.castAdd r (Fin.castAdd n (0 : Fin 1))) := by
        simp [idxS, y, σ, fiberSwapEquiv, p', r']
      refine ⟨OMinimalStructure.squash (y (Fin.castAdd r (Fin.castAdd n (0 : Fin 1)))), ?_,
        y, ⟨heS_app ▸ hy'S.1, hy'L⟩, ?_⟩
      · rw [abs_le]
        have hlo := hy'S.2.1; have hhi := hy'S.2.2
        rw [hidxT, hidxD, hidxS] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · ext q
        refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) q
        · have ha0 : a = 0 := Subsingleton.elim a 0
          subst ha0
          simp [fl_splitLeft_apply, fl_squashPi_apply]
        · simp [fl_splitLeft_apply, fl_squashPi_apply, y, σ, fiberSwapEquiv, r']
    · rintro ⟨s, hst, y, ⟨hyS, hyL⟩, hxy⟩
      let y' : Fin (n + r') → ℝ := y ∘ σ.symm
      have hy'σ : y' ∘ σ = y := by ext q; simp [y']
      have heS_app : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' ∘ eS = Fin.append w y := by
        ext q
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
        · simp [eS, p', Fin.snoc_castSucc]
        · simp [eS, y', p']
      have hs_eq : OMinimalStructure.squash
          (y (Fin.castAdd r (Fin.castAdd n (0 : Fin 1)))) = s := by
        have h0 := congrFun hxy (Fin.castAdd n (0 : Fin 1))
        simpa [fl_splitLeft_apply, fl_squashPi_apply] using h0
      have hidxT : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' idxT = t := by
        simp [idxT, p', Fin.snoc_castSucc]
      have hidxD : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' idxD = δ := by
        simp [idxD, p']
      have hidxS : Fin.append (Fin.snoc (Fin.snoc w t) δ) y' idxS =
          y (Fin.castAdd r (Fin.castAdd n (0 : Fin 1))) := by
        simp [idxS, y', σ, fiberSwapEquiv, p', r']
      refine ⟨y', ⟨⟨heS_app.symm ▸ hyS, ?_, ?_⟩, fun j ↦ by
        change y' ∘ σ ∈ L j; rw [hy'σ]; exact hyL j⟩, ?_⟩
      · rw [hidxT, hidxD, hidxS, hs_eq]; linarith [(abs_le.mp hst).1]
      · rw [hidxT, hidxD, hidxS, hs_eq]; linarith [(abs_le.mp hst).2]
      · ext i
        have hi := congrFun hxy (Fin.natAdd 1 i)
        simpa [fl_splitLeft_apply, fl_squashPi_apply, y', σ,
          fiberSwapEquiv, r'] using hi
  let Bt : Set (Fin n → ℝ) := {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ B}
  -- Compactness slab lemma: for every `ε > 0`, points in `B` with `|s - t| ≤ 2δ` are within `ε`
  -- of `Bt`.
  have hslab : ∀ ε > 0, ∃ δ > 0, δ < ε ∧
      ∀ z ∈ B, |z (Fin.castAdd n (0 : Fin 1)) - t| ≤ 2 * δ →
        ∃ x' ∈ Bt, dist (OMinimalStructure.splitRight (p := 1) (n := n) z) x' < ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hseq : ∀ j : ℕ, ∃ z ∈ B, |z (Fin.castAdd n (0 : Fin 1)) - t| ≤ 2 * (min (ε / 2)
        (1 / ((j : ℝ) + 1))) ∧
        ∀ x' ∈ Bt, ε ≤ dist (OMinimalStructure.splitRight (p := 1) (n := n) z) x' := by
      intro j
      let δj : ℝ := min (ε / 2) (1 / ((j : ℝ) + 1))
      have hδj_pos : 0 < δj := lt_min (half_pos hε) (by positivity)
      have hδj_lt : δj < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      exact hno δj hδj_pos hδj_lt
    choose z_seq hzB hz_s hz_far using hseq
    obtain ⟨z₀, hz₀B, φ, hφ, hconv⟩ := hB_comp.tendsto_subseq hzB
    have h0_conv : Tendsto (fun j ↦ z_seq (φ j) (Fin.castAdd n (0 : Fin 1))) atTop
        (𝓝 (z₀ (Fin.castAdd n (0 : Fin 1)))) :=
      (continuous_apply (Fin.castAdd n (0 : Fin 1))).continuousAt.tendsto.comp hconv
    have hz₀_t : z₀ (Fin.castAdd n (0 : Fin 1)) = t := by
      apply eq_of_abs_sub_le_all
      intro η hη
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h0_conv) (η / 2) (half_pos hη)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / η)
      let j := max N₁ N₂
      have hj1 := hN₁ j (le_max_left _ _)
      have hφj : (N₂ : ℝ) ≤ (φ j : ℝ) := by
        have h1 : N₂ ≤ j := le_max_right _ _
        have h2 : j ≤ φ j := hφ.id_le j
        exact_mod_cast h1.trans h2
      have h2_lt : 2 * min (ε / 2) (1 / ((φ j : ℝ) + 1)) ≤ η / 2 := by
        calc 2 * min (ε / 2) (1 / ((φ j : ℝ) + 1))
            ≤ 2 * (1 / ((φ j : ℝ) + 1)) := by gcongr; exact min_le_right _ _
          _ ≤ η / 2 := by
            have hpos : (0 : ℝ) < (φ j : ℝ) + 1 := by positivity
            rw [mul_one_div, div_le_iff₀ hpos]
            have h4 : 4 / η < (φ j : ℝ) + 1 := by linarith
            have h4' := (div_lt_iff₀ hη).mp h4
            linarith
      rw [Real.dist_eq] at hj1
      have htr : |z₀ (Fin.castAdd n (0 : Fin 1)) - t| ≤
          |z_seq (φ j) (Fin.castAdd n (0 : Fin 1)) - z₀ (Fin.castAdd n (0 : Fin 1))| +
          |z_seq (φ j) (Fin.castAdd n (0 : Fin 1)) - t| := by
        rw [abs_sub_comm (z_seq (φ j) _) (z₀ _)]
        exact abs_sub_le (z₀ _) (z_seq (φ j) _) t
      linarith [hz_s (φ j)]
    have hz₀R : OMinimalStructure.splitRight (p := 1) (n := n) z₀ ∈ Bt := by
      change Fin.append (fun _ : Fin 1 ↦ t) (OMinimalStructure.splitRight (p := 1) (n := n) z₀) ∈ B
      have hEq : Fin.append (fun _ : Fin 1 ↦ t)
          (OMinimalStructure.splitRight (p := 1) (n := n) z₀) = z₀ := by
        ext q
        refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) q
        · have ha0 : a = 0 := Subsingleton.elim a 0
          subst ha0; simpa using hz₀_t.symm
        · simp [fl_splitRight_apply]
      rwa [hEq]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) ε hε
    have hfar := hz_far (φ N) _ hz₀R
    have hcl := (dist_splitRight_le (z_seq (φ N)) z₀).trans_lt (hN N le_rfl)
    linarith
  have hpick : ∀ m : ℕ, ∃ (δ : ℝ) (l : ℕ), 0 < δ ∧
      (∀ x ∈ G (w_seq l) δ, ∃ y ∈ Bt, dist x y < 1 / ((m : ℝ) + 1)) ∧
      (∀ y ∈ Bt, ∃ x ∈ G (w_seq l) δ, dist x y < 1 / ((m : ℝ) + 1)) := by
    intro m
    let εm : ℝ := 1 / ((m : ℝ) + 1)
    have hεm : 0 < εm := by positivity
    obtain ⟨δ, hδ_pos, _, hδ_slab⟩ := hslab (εm / 2) (half_pos hεm)
    let η : ℝ := min (δ / 2) (εm / 2)
    have hη : 0 < η := lt_min (half_pos hδ_pos) (half_pos hεm)
    obtain ⟨l, hl⟩ := hlim η hη
    refine ⟨δ, l, hδ_pos, ?_, ?_⟩
    · intro x hx
      rw [hG_eq] at hx
      obtain ⟨s, hst, hsxF⟩ := hx
      obtain ⟨z, hzB, hxz⟩ := (hl l le_rfl).1 _ hsxF
      have hs_dist : |z (Fin.castAdd n (0 : Fin 1)) - s| < δ / 2 := by
        have h1 := (dist_le_pi_dist (Fin.append (fun _ : Fin 1 ↦ s) x) z
          (Fin.castAdd n (0 : Fin 1))).trans_lt (hxz.trans_le (min_le_left _ _))
        rw [Fin.append_left, Real.dist_eq, abs_sub_comm] at h1
        exact h1
      have hzs_t : |z (Fin.castAdd n (0 : Fin 1)) - t| ≤ 2 * δ := by
        have htr := abs_sub_le (z (Fin.castAdd n (0 : Fin 1))) s t
        linarith
      obtain ⟨x', hx'B, hzx'⟩ := hδ_slab z hzB hzs_t
      have hx_zR : dist x (OMinimalStructure.splitRight (p := 1) (n := n) z) < εm / 2 := by
        have h1 := dist_splitRight_le (Fin.append (fun _ : Fin 1 ↦ s) x) z
        rw [OMinimalStructure.splitRight_append] at h1
        exact h1.trans_lt (hxz.trans_le (min_le_right _ _))
      exact ⟨x', hx'B, by
        calc dist x x' ≤ dist x (OMinimalStructure.splitRight (p := 1) (n := n) z) +
              dist (OMinimalStructure.splitRight (p := 1) (n := n) z) x' := dist_triangle _ _ _
          _ < εm / 2 + εm / 2 := by linarith
          _ = εm := by ring⟩
    · intro y hyB
      obtain ⟨z, hzF, hzy⟩ := (hl l le_rfl).2 _ hyB
      let s := z (Fin.castAdd n (0 : Fin 1))
      let x := OMinimalStructure.splitRight (p := 1) (n := n) z
      have hz_eq : Fin.append (fun _ : Fin 1 ↦ s) x = z := by
        ext q
        refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) q
        · have ha0 : a = 0 := Subsingleton.elim a 0
          subst ha0; simp [s]
        · simp [x, fl_splitRight_apply]
      have hst : |s - t| ≤ δ := by
        have h1 := (dist_le_pi_dist z (Fin.append (fun _ : Fin 1 ↦ t) y)
          (Fin.castAdd n (0 : Fin 1))).trans_lt (hzy.trans_le (min_le_left _ _))
        rw [Fin.append_left, Real.dist_eq] at h1
        linarith
      have hxy : dist x y < εm := by
        have h1 := dist_splitRight_le z (Fin.append (fun _ : Fin 1 ↦ t) y)
        rw [OMinimalStructure.splitRight_append] at h1
        exact h1.trans_lt ((hzy.trans_le (min_le_right _ _)).trans (half_lt_self hεm))
      refine ⟨x, ?_, hxy⟩
      rw [hG_eq]
      exact ⟨s, hst, hz_eq.symm ▸ hzF⟩
  choose δ_seq l_seq _ hfwd hbwd using hpick
  refine ⟨fun m ↦ Fin.snoc (Fin.snoc (w_seq (l_seq m)) t) (δ_seq m), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 1 / ε < (m : ℝ) + 1 := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  exact ⟨fun x hx ↦ let ⟨y, hy, hxy⟩ := hfwd m x hx; ⟨y, hy, hxy.trans hm_lt⟩,
    fun y hy ↦ let ⟨x, hx, hxy⟩ := hbwd m y hy; ⟨x, hx, hxy.trans hm_lt⟩⟩

/-- Coordinate fibers `B_t` of a compact Hausdorff limit `B ∈ ℋ_{1 + n}(D)` belong to `ℋ_n(D)`. -/
theorem IsCompactLimit.fiber_left_one {D : OMinimalStructure} {n : ℕ}
    {B : Set (Fin (1 + n) → ℝ)} (hB : IsCompactLimit D B) (t : ℝ) :
    IsCompactLimit D {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ B} := by
  have hsub : {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ B} ⊆ closedCube n := by
    intro x hx
    rw [mem_closedCube]
    intro i
    have h := (mem_closedCube.mp (hB.subset_closedCube hx)) (Fin.natAdd 1 i)
    simpa using h
  have hcl : IsClosed {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ B} := by
    have hcont : Continuous (fun x : Fin n → ℝ ↦ Fin.append (fun _ : Fin 1 ↦ t) x) :=
      continuous_pi fun q ↦ Fin.addCases (fun _ ↦ by simpa using continuous_const)
        (fun i ↦ by simpa using continuous_apply i) q
    exact hB.isClosed.preimage hcont
  obtain ⟨p', r', k', S', U', a', L', hS', hU', hUo', ha', hac', hanz', hL', hfib⟩ :=
    hB.exists_fiber_approx_fixed_data
  obtain ⟨w', hw'⟩ := hfib t
  exact ⟨hsub, hcl, p', r', k', S', U', a', L', w', hS', hU', hUo', ha', hac', hanz', hL', hw'⟩

/-- Dimension-cast transport for `IsCompactLimit`. -/
theorem IsCompactLimit.cast_dim {D : OMinimalStructure} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {A : Set (Fin n₁ → ℝ)} (hA : IsCompactLimit D A) :
    IsCompactLimit D {x : Fin n₂ → ℝ | x ∘ Fin.cast h ∈ A} := by
  subst h
  simpa using hA

/-- Right-coordinate fibers `{x | Fin.snoc x t ∈ B}` of `B ∈ ℋ_{n + 1}(D)` belong to `ℋ_n(D)`. -/
theorem IsCompactLimit.fiber_right_one {D : OMinimalStructure} {n : ℕ}
    {B : Set (Fin (n + 1) → ℝ)} (hB : IsCompactLimit D B) (t : ℝ) :
    IsCompactLimit D {x : Fin n → ℝ | Fin.snoc x t ∈ B} := by
  let f : Fin (n + 1) → Fin (1 + n) :=
    Fin.lastCases (Fin.castAdd n (0 : Fin 1)) (fun i ↦ Fin.natAdd 1 i)
  let e : Fin (n + 1) ≃ Fin (1 + n) :=
    { toFun := f
      invFun := Fin.addCases (fun _ ↦ Fin.last n) (fun i ↦ i.castSucc)
      left_inv := Fin.lastCases (by simp [f]) (fun i ↦ by simp [f])
      right_inv := Fin.addCases (fun a ↦ by
        have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0; simp [f]) (fun i ↦ by simp [f]) }
  have hB' : IsCompactLimit D {z : Fin (1 + n) → ℝ | z ∘ e ∈ B} := by
    have h1 := hB.cast_dim (Nat.add_comm n 1)
    let σ : Fin (1 + n) ≃ Fin (1 + n) := (finCongr (Nat.add_comm n 1)).symm.trans e
    have h2 := h1.preimage_equiv σ
    have hEq : {z : Fin (1 + n) → ℝ | z ∘ σ ∈ {y | y ∘ Fin.cast (Nat.add_comm n 1) ∈ B}} =
        {z : Fin (1 + n) → ℝ | z ∘ e ∈ B} := by
      ext z
      have hfun : (z ∘ σ) ∘ Fin.cast (Nat.add_comm n 1) = z ∘ e := by
        ext i; simp [σ, Function.comp_apply]
      change (z ∘ σ) ∘ Fin.cast (Nat.add_comm n 1) ∈ B ↔ z ∘ e ∈ B
      rw [hfun]
    rwa [hEq] at h2
  have hfib := hB'.fiber_left_one t
  have hEq : {x : Fin n → ℝ | Fin.append (fun _ : Fin 1 ↦ t) x ∈ {z | z ∘ e ∈ B}} =
      {x : Fin n → ℝ | Fin.snoc x t ∈ B} := by
    ext x
    have hfun : Fin.append (fun _ : Fin 1 ↦ t) x ∘ e = Fin.snoc x t := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e, f]
      · simp [e, f]
    change Fin.append (fun _ : Fin 1 ↦ t) x ∘ e ∈ B ↔ Fin.snoc x t ∈ B
    rw [hfun]
  rwa [hEq] at hfib


end Real
