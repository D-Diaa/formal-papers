/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralSwapIndex
public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralSpectrum
public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralHyperbolicity

/-!
# Fixed-Point Index Formula and Matrix Hyperbolicity for Toral Topological Anosov Maps

Using the unit-valued swap index `D.swapIndex hn` (`(D.swapIndex hn) ^ 2 = 1`) from
`ToralSwapIndex` and the positive unstable orientation scalars on the index-`≤ 2` orientation
sublattice cover from `ToralOrient`, this file establishes:

1. A uniform positive lower bound `m₀ > 0` for `‖D.swapMap p z‖` on `sphere p D.r₀`.
2. Identification of the local index of the bracket-shearing map
   `φ(z) = D.br (ψ (D.br z p)) (D.br p z)` at a fixed point `ψ p = p` with
   `unstableScalar D hψ` via Künneth factorization (`localIndex_eq_unstableScalar_of_prodMap`).
3. Uniform constancy of the fixed-point index `localIndex (id - h) p = D.swapIndex hn` for
   sufficiently large iterates `M ≥ N₀` with positive unstable scalar
   (`ToralLocalBracket.exists_threshold_localIndex_sub_eq_swapIndex`).
4. The exact periodic-point count `Nat.card (Fix (g ^ m)) = |(1 - C ^ m).det|` on an even iterate
   of the orientation sublattice cover, and hence hyperbolicity `IsEuclideanHyperbolicMatrix A`
   of the induced matrix `A ∈ GL(n, ℤ)` of any topological Anosov toral homeomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Topology Metric Set TauCeti
open scoped Matrix

namespace Dynamics

section FixedPointIndex

variable {n : ℕ} {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A : Matrix (Fin n) (Fin n) ℤ}

/-! ### 1. Uniform boundary lower bound for `D.swapMap` -/

/-- Every point `p : ℝ^n` translates by a lattice vector `k : Fin n → ℤ` into the closed ball
`closedBall 0 (Real.sqrt n)`. -/
private lemma exists_lattice_shift_norm_le_sqrt (p : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ, p - euclideanIntCastHom n k ∈ Metric.closedBall 0 (Real.sqrt n) := by
  let k : Fin n → ℤ := fun i ↦ ⌊p i⌋
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p - euclideanIntCastHom n k‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(p - euclideanIntCastHom n k) i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h0 : (0 : ℝ) ≤ p i - (⌊p i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (p i))
          have h1 : p i - (⌊p i⌋ : ℝ) < 1 :=
            sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (p i))
          have hval : (p - euclideanIntCastHom n k) i = p i - (⌊p i⌋ : ℝ) := rfl
          rw [hval, Real.norm_of_nonneg h0]
          nlinarith
      _ = (n : ℝ) := by simp
  have hnn : 0 ≤ ‖p - euclideanIntCastHom n k‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- **Uniform boundary lower bound for `D.swapMap`**: there exists `m₀ > 0` independent of `p`
such that `m₀ ≤ ‖D.swapMap p z‖` for all `p : ℝ^n` and all `z ∈ sphere p D.r₀`. -/
theorem ToralLocalBracket.exists_pos_norm_swapMap_sphere (D : ToralLocalBracket f fLift A) :
    ∃ m₀ > 0, ∀ (p z : EuclideanSpace ℝ (Fin n)),
      z ∈ Metric.sphere p D.r₀ → m₀ ≤ ‖D.swapMap p z‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set (E × E) := Metric.closedBall 0 (Real.sqrt n) ×ˢ Metric.sphere 0 D.r₀
  by_cases hne : K.Nonempty
  · have hKc : IsCompact K :=
      (isCompact_closedBall 0 (Real.sqrt n)).prod (isCompact_sphere 0 D.r₀)
    let g : E × E → ℝ := fun q ↦ ‖D.br q.1 (q.1 + q.2) - D.br (q.1 + q.2) q.1‖
    have hg_cont : ContinuousOn g K := by
      have h1 : ContinuousOn (fun q : E × E ↦ D.br q.1 (q.1 + q.2)) K := by
        refine D.continuousOn_br.comp
          (continuous_fst.prodMk (continuous_fst.add continuous_snd)).continuousOn fun q hq ↦ ?_
        have hq2 : ‖q.2‖ = D.r₀ := by simpa [K, mem_sphere_zero_iff_norm] using hq.2
        have hdist : dist q.1 (q.1 + q.2) = D.r₀ := by
          rw [dist_eq_norm, show q.1 - (q.1 + q.2) = -q.2 by abel, norm_neg, hq2]
        change dist q.1 (q.1 + q.2) < D.δ₀
        rw [hdist]
        exact D.hr₀_lt_δ₀
      have h2 : ContinuousOn (fun q : E × E ↦ D.br (q.1 + q.2) q.1) K := by
        refine D.continuousOn_br.comp
          ((continuous_fst.add continuous_snd).prodMk continuous_fst).continuousOn fun q hq ↦ ?_
        have hq2 : ‖q.2‖ = D.r₀ := by simpa [K, mem_sphere_zero_iff_norm] using hq.2
        have hdist : dist (q.1 + q.2) q.1 = D.r₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, hq2]
        change dist (q.1 + q.2) q.1 < D.δ₀
        rw [hdist]
        exact D.hr₀_lt_δ₀
      exact (h1.sub h2).norm
    obtain ⟨q₀, hq₀K, hq₀_min⟩ := hKc.exists_isMinOn hne hg_cont
    have hm₀_pos : 0 < g q₀ := by
      rw [norm_pos_iff]
      intro hzero
      have hq₀2 : ‖q₀.2‖ = D.r₀ := by simpa [K, mem_sphere_zero_iff_norm] using hq₀K.2
      have hdist : dist (q₀.1 + q₀.2) q₀.1 = D.r₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, hq₀2]
      have hsw0 : D.swapMap q₀.1 (q₀.1 + q₀.2) = 0 := by
        rw [D.swapMap_apply_of_dist_le hdist.le]
        exact hzero
      have heq := D.eq_of_swapMap_eq_zero (mem_closedBall.mpr hdist.le) hsw0
      have hv0 : q₀.2 = 0 := by
        have := congrArg (· - q₀.1) heq
        simpa using this
      rw [hv0, norm_zero] at hq₀2
      linarith [D.hr₀_pos]
    refine ⟨g q₀, hm₀_pos, fun p z hz ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_lattice_shift_norm_le_sqrt p
    let p' : E := p - euclideanIntCastHom n k
    let v : E := z - p
    have hv : v ∈ Metric.sphere (0 : E) D.r₀ := by
      rw [mem_sphere_zero_iff_norm]
      simpa [v, mem_sphere_iff_norm] using hz
    have hmem : (p', v) ∈ K := ⟨hk, hv⟩
    have hmin : g q₀ ≤ g (p', v) := hq₀_min hmem
    have hz_dist : dist z p = D.r₀ := mem_sphere.mp hz
    have hp'_dist : dist p' (p' + v) < D.δ₀ := by
      have : dist p' (p' + v) = D.r₀ := by
        rw [dist_eq_norm, show p' - (p' + v) = -v by abel, norm_neg]
        simpa [mem_sphere_zero_iff_norm] using hv
      exact this.symm ▸ D.hr₀_lt_δ₀
    have hp'_dist' : dist (p' + v) p' < D.δ₀ := by rwa [dist_comm]
    have hp_eq : p = p' + euclideanIntCastHom n k := by simp [p']
    have hz_eq : z = (p' + v) + euclideanIntCastHom n k := by simp [p', v]
    have hsw : D.swapMap p z = D.br p' (p' + v) - D.br (p' + v) p' := by
      rw [D.swapMap_apply_of_dist_le hz_dist.le, hp_eq, hz_eq,
        D.hbr_lat p' (p' + v) k hp'_dist, D.hbr_lat (p' + v) p' k hp'_dist']
      abel
    rw [hsw]
    exact hmin
  · refine ⟨1, zero_lt_one, fun p z hz ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_lattice_shift_norm_le_sqrt p
    have hv : z - p ∈ Metric.sphere (0 : E) D.r₀ := by
      rw [mem_sphere_zero_iff_norm]
      simpa [mem_sphere_iff_norm] using hz
    exact (hne ⟨(p - euclideanIntCastHom n k, z - p), hk, hv⟩).elim

/-! ### 2. Künneth identification of local index with `unstableScalar` -/

/-- Helper open embedding `plaqueU p ρ → plaqueU q D.rMax` when `q = p` and `ρ ≤ D.rMax`. -/
private lemma isOpenEmbedding_plaqueUIncl_of_eq (D : ToralLocalBracket f fLift A)
    {p q : EuclideanSpace ℝ (Fin n)} (hq : q = p) {ρ : ℝ} (hρ : ρ ≤ D.rMax) :
    IsOpenEmbedding (fun u : D.plaqueU p ρ ↦
      (⟨u.1, by rw [hq]; exact u.2.1.trans_le hρ, by rw [hq]; exact u.2.2⟩ :
        D.plaqueU q D.rMax)) := by
  subst hq
  exact D.isOpenEmbedding_plaqueUIncl q hρ

/-- Helper open embedding `plaqueS p ρ → plaqueS q D.rMax` when `q = p` and `ρ ≤ D.rMax`. -/
private lemma isOpenEmbedding_plaqueSIncl_of_eq (D : ToralLocalBracket f fLift A)
    {p q : EuclideanSpace ℝ (Fin n)} (hq : q = p) {ρ : ℝ} (hρ : ρ ≤ D.rMax) :
    IsOpenEmbedding (fun s : D.plaqueS p ρ ↦
      (⟨s.1, by rw [hq]; exact s.2.1.trans_le hρ, by rw [hq]; exact s.2.2⟩ :
        D.plaqueS q D.rMax)) := by
  subst hq
  let fS : D.plaqueS q ρ → D.plaqueS q D.rMax := fun s ↦ ⟨s.1, s.2.1.trans_le hρ, s.2.2⟩
  let V : Set (D.plaqueS q D.rMax) := {s | dist s.1 q < ρ}
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  let e : D.plaqueS q ρ ≃ₜ V :=
    { toFun := fun s ↦ ⟨fS s, s.2.1⟩
      invFun := fun s ↦ ⟨s.1.1, s.2, s.1.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val (fun s ↦ ⟨s.2.1.trans_le hρ, s.2.2⟩))
        (fun s ↦ s.2.1)
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) (fun s ↦ ⟨s.2, s.1.2.2⟩) }
  exact hV_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- Compatibility of `isOpenEmbedding_plaqueUIncl_of_eq` with `eqToIso (congrArg D.uFiber hq)`. -/
private lemma localHomologyIso_plaqueUIncl_of_eq (D : ToralLocalBracket f fLift A)
    {p q : EuclideanSpace ℝ (Fin n)} (hq : q = p) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ D.rMax) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (isOpenEmbedding_plaqueUIncl_of_eq D hq hρ)
        ⟨p, D.mem_plaqueU_self p hρ0⟩ D.dimU ≪≫
      localHomologySetEqIso
        (congrArg Set.singleton
          (Subtype.ext hq.symm :
            (⟨p, by rw [hq]; exact (D.mem_plaqueU_self p hρ0).1.trans_le hρ,
              by rw [hq]; exact (D.mem_plaqueU_self p hρ0).2⟩ : D.plaqueU q D.rMax) =
            ⟨q, D.mem_plaqueU_self q D.hrMax_pos⟩)) D.dimU) ≪≫
      eqToIso (congrArg D.uFiber hq) =
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D.isOpenEmbedding_plaqueUIncl p hρ) ⟨p, D.mem_plaqueU_self p hρ0⟩ D.dimU := by
  subst hq
  apply Iso.ext
  simp only [Iso.trans_hom, localHomologySetEqIso_hom, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_refl]
  exact localHomologyMap_congr (ModuleCat.of ℚ ℚ) (ContinuousMap.ext fun _ ↦ rfl) _ _

/-- If `φ : C(ℝ^n, ℝ^n)` has `p` as an isolated preimage of `p` and locally acts in product
coordinates `(u, s) ↦ D.br (ψ u) s` for a bracket-intertwining homeomorphism `ψ` fixing `p`,
then `(localIndex φ p : ℚ) = unstableScalar D hψ`. -/
private theorem localIndex_rat_eq_unstableScalar_of_prodMap
    (D : ToralLocalBracket f fLift A) (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    (hψ : IsBracketIntertwining D D ψ) {p : EuclideanSpace ℝ (Fin n)} (hfix : ψ p = p)
    (φ : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hφp : φ p = p)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρMax : ρ ≤ D.rMax)
    (hmap : ∀ a b, dist a b < ρ →
      dist (ψ a) (ψ b) < D.rMax ∧ ψ (D.br a b) = D.br (ψ a) (ψ b))
    (hφ_iso : ∀ z ∈ D.prodNbhd p ρ, φ z = p → z = p)
    (hφ_prod : ∀ (u : D.plaqueU p ρ) (s : D.plaqueS p ρ),
      φ (D.prodEmbed p hρMax (u, s)) = D.br (ψ u.1) s.1) :
    ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p : ℚ) =
      unstableScalar D hψ := by
  let E := EuclideanSpace ℝ (Fin n)
  let R := ModuleCat.of ℚ ℚ
  let W : TopologicalSpace.Opens E := ⟨D.prodNbhd p ρ, D.isOpen_prodNbhd p ρ⟩
  let uρ : D.plaqueU p ρ := ⟨p, D.mem_plaqueU_self p hρ0⟩
  let sρ : D.plaqueS p ρ := ⟨p, D.mem_plaqueS_self p hρ0⟩
  let uM : D.plaqueU (ψ p) D.rMax := ⟨ψ p, D.mem_plaqueU_self (ψ p) D.hrMax_pos⟩
  let sM : D.plaqueS (ψ p) D.rMax := ⟨ψ p, D.mem_plaqueS_self (ψ p) D.hrMax_pos⟩
  have hpW : p ∈ W.1 := D.br_self p ▸ (D.prodChart p hρMax (uρ, sρ)).2
  let pW : W := ⟨p, hpW⟩
  let hjW : IsOpenEmbedding (Subtype.val : W → E) := W.isOpen.isOpenEmbedding_subtypeVal
  let φW : C(W, E) := ⟨fun z ↦ φ z.1, φ.continuous.comp hjW.continuous⟩
  have hφW_pre : φW ⁻¹' ({p} : Set E) ⊆ {pW} := fun z hz ↦
    Subtype.ext (hφ_iso z.1 z.2 hz)
  have hφW_idx :
      ((euclideanOrientation n hn).comap hjW).localIndex (euclideanOrientation n hn) φW pW =
        (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p :=
    localIndex_restrict_opens_of_isolated hn W φ hpW (fun z hz h ↦ hφ_iso z hz (h.trans hφp))
  let c : ℚ := ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p : ℚ)
  have hφW_rat :
      localHomologyMap R φW hφW_pre n =
        c • (localHomologyIsoOfIsOpenEmbedding R hjW pW n).hom := by
    rw [localHomologyMap_rat_eq_localIndex_smul hn W φW pW hφp hφW_pre, hφW_idx]
  -- Define product-coordinate maps into `plaqueU (ψ p) rMax × plaqueS (ψ p) rMax`.
  have huIncl_emb := isOpenEmbedding_plaqueUIncl_of_eq D hfix hρMax
  have hsIncl_emb := isOpenEmbedding_plaqueSIncl_of_eq D hfix hρMax
  have huMap_emb := isOpenEmbedding_plaqueMap_of_br (D₁ := D) (D₂ := D) p hmap
  let uIncl : C(D.plaqueU p ρ, D.plaqueU (ψ p) D.rMax) := ⟨_, huIncl_emb.continuous⟩
  let sIncl : C(D.plaqueS p ρ, D.plaqueS (ψ p) D.rMax) := ⟨_, hsIncl_emb.continuous⟩
  let uMap : C(D.plaqueU p ρ, D.plaqueU (ψ p) D.rMax) := ⟨_, huMap_emb.continuous⟩
  have huIncl_pt : uIncl uρ = uM := Subtype.ext hfix.symm
  have hsIncl_pt : sIncl sρ = sM := Subtype.ext hfix.symm
  have huMap_pt : uMap uρ = uM := rfl
  have huIncl_pre : uIncl ⁻¹' ({uM} : Set (D.plaqueU (ψ p) D.rMax)) ⊆ {uρ} := fun u hu ↦
    huIncl_emb.injective (hu.trans huIncl_pt.symm)
  have hsIncl_pre : sIncl ⁻¹' ({sM} : Set (D.plaqueS (ψ p) D.rMax)) ⊆ {sρ} := fun s hs ↦
    hsIncl_emb.injective (hs.trans hsIncl_pt.symm)
  have huMap_pre : uMap ⁻¹' ({uM} : Set (D.plaqueU (ψ p) D.rMax)) ⊆ {uρ} := fun u hu ↦
    huMap_emb.injective (hu.trans huMap_pt.symm)
  -- Relate `uMap × sIncl` and `uIncl × sIncl` to `φW` and `hjW` via `prodEmbed`.
  let eρ_emb := D.isOpenEmbedding_prodEmbed p hρMax
  let eM_emb := D.isOpenEmbedding_prodEmbed (ψ p) le_rfl
  let eρ : C(D.plaqueU p ρ × D.plaqueS p ρ, E) := ⟨D.prodEmbed p hρMax, eρ_emb.continuous⟩
  let eM : C(D.plaqueU (ψ p) D.rMax × D.plaqueS (ψ p) D.rMax, E) :=
    ⟨D.prodEmbed (ψ p) le_rfl, eM_emb.continuous⟩
  let ch : C(D.plaqueU p ρ × D.plaqueS p ρ, W) :=
    ⟨fun q ↦ (D.prodChart p hρMax q), (D.prodChart p hρMax).continuous⟩
  have hch_pre : ch ⁻¹' ({pW} : Set W) ⊆ {(uρ, sρ)} := fun q hq ↦ by
    apply (D.prodChart p hρMax).injective
    exact hq.trans (Subtype.ext (D.br_self p).symm)
  have hφ_eq_comp : eM.comp (uMap.prodMap sIncl) = φW.comp ch :=
    ContinuousMap.ext fun ⟨u, s⟩ ↦ (hφ_prod u s).symm
  have hid_eq_comp : eM.comp (uIncl.prodMap sIncl) =
      (⟨Subtype.val, hjW.continuous⟩ : C(W, E)).comp ch :=
    ContinuousMap.ext fun ⟨_, _⟩ ↦ rfl
  have heM_pre : eM ⁻¹' ({p} : Set E) ⊆ {(uM, sM)} := fun q hq ↦
    eM_emb.injective (hq.trans (hfix.symm.trans (D.br_self (ψ p)).symm))
  have hprodMap_pre :
      (uMap.prodMap sIncl) ⁻¹' ({(uM, sM)} : Set _) ⊆ {(uρ, sρ)} := fun _ hq ↦
    Prod.ext (huMap_pre (congrArg Prod.fst hq)) (hsIncl_pre (congrArg Prod.snd hq))
  have hprodIncl_pre :
      (uIncl.prodMap sIncl) ⁻¹' ({(uM, sM)} : Set _) ⊆ {(uρ, sρ)} := fun _ hq ↦
    Prod.ext (huIncl_pre (congrArg Prod.fst hq)) (hsIncl_pre (congrArg Prod.snd hq))
  have hprod_map_eq :
      localHomologyMap R (uMap.prodMap sIncl) hprodMap_pre n =
        c • localHomologyMap R (uIncl.prodMap sIncl) hprodIncl_pre n := by
    have hL :
        localHomologyMap R (uMap.prodMap sIncl) hprodMap_pre n ≫
          localHomologyMap R eM heM_pre n =
        localHomologyMap R ch hch_pre n ≫ localHomologyMap R φW hφW_pre n := by
      rw [localHomologyMap_comp, localHomologyMap_comp]
      exact localHomologyMap_congr R hφ_eq_comp _ n
    have hR :
        localHomologyMap R (uIncl.prodMap sIncl) hprodIncl_pre n ≫
          localHomologyMap R eM heM_pre n =
        localHomologyMap R ch hch_pre n ≫
          (localHomologyIsoOfIsOpenEmbedding R hjW pW n).hom := by
      rw [localHomologyMap_comp, localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
      exact localHomologyMap_congr R hid_eq_comp _ n
    have hiso_eM : IsIso (localHomologyMap R eM heM_pre n) := by
      have hset : ({p} : Set E) = {eM (uM, sM)} := by
        congr 1; change p = D.br (ψ p) (ψ p); rw [D.br_self, hfix]
      have hpre_eq : eM ⁻¹' ({eM (uM, sM)} : Set E) = {(uM, sM)} := by
        ext q
        exact ⟨fun h ↦ eM_emb.injective h, fun h ↦ by rw [Set.mem_singleton_iff.mp h]; rfl⟩
      have h1 : IsIso (localHomologyMap R eM hpre_eq.subset n) := by
        rw [← localHomologyIsoOfIsOpenEmbedding_hom R eM_emb (uM, sM) n]
        exact Iso.isIso_hom _
      have h2 : localHomologyMap R eM heM_pre n =
          localHomologyMap R eM hpre_eq.subset n ≫ (localHomologySetEqIso hset.symm n).hom := by
        rw [localHomologySetEqIso_hom, localHomologyMap_comp_localHomologyRestriction]
      rw [h2]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom _)
    rw [← cancel_mono (localHomologyMap R eM heM_pre n), hL, hφW_rat, Linear.comp_smul,
      Linear.smul_comp, hR]
  -- Pass across `localHomologySetEqIso` and `localHomologyKunnethIso` to `tensorHom`.
  have hprod_set_eq :
      localHomologyMap R (uMap.prodMap sIncl)
          (show (uMap.prodMap sIncl) ⁻¹' ({uM} ×ˢ {sM}) ⊆ {uρ} ×ˢ {sρ} from
            fun _ hq ↦ ⟨huMap_pre hq.1, hsIncl_pre hq.2⟩) n =
        c • localHomologyMap R (uIncl.prodMap sIncl)
          (show (uIncl.prodMap sIncl) ⁻¹' ({uM} ×ˢ {sM}) ⊆ {uρ} ×ˢ {sρ} from
            fun _ hq ↦ ⟨huIncl_pre hq.1, hsIncl_pre hq.2⟩) n := by
    let eSrc := localHomologySetEqIso (Set.singleton_prod_singleton (a := uρ) (b := sρ)) n
    let eTgt := localHomologySetEqIso (Set.singleton_prod_singleton (a := uM) (b := sM)) n
    have hnat1 : eSrc.hom ≫
        localHomologyMap R (uMap.prodMap sIncl) hprodMap_pre n =
        localHomologyMap R (uMap.prodMap sIncl)
          (show (uMap.prodMap sIncl) ⁻¹' ({uM} ×ˢ {sM}) ⊆ {uρ} ×ˢ {sρ} from
            fun _ hq ↦ ⟨huMap_pre hq.1, hsIncl_pre hq.2⟩) n ≫ eTgt.hom := by
      simp only [R, eSrc, eTgt, localHomologySetEqIso_hom,
        localHomologyRestriction_comp_localHomologyMap,
        localHomologyMap_comp_localHomologyRestriction]
    have hnat2 : eSrc.hom ≫
        localHomologyMap R (uIncl.prodMap sIncl) hprodIncl_pre n =
        localHomologyMap R (uIncl.prodMap sIncl)
          (show (uIncl.prodMap sIncl) ⁻¹' ({uM} ×ˢ {sM}) ⊆ {uρ} ×ˢ {sρ} from
            fun _ hq ↦ ⟨huIncl_pre hq.1, hsIncl_pre hq.2⟩) n ≫ eTgt.hom := by
      simp only [R, eSrc, eTgt, localHomologySetEqIso_hom,
        localHomologyRestriction_comp_localHomologyMap,
        localHomologyMap_comp_localHomologyRestriction]
    rw [← cancel_mono eTgt.hom, ← hnat1, hprod_map_eq, Linear.comp_smul,
      Linear.smul_comp, hnat2]
  -- Transfer via Künneth naturality and concentration in `(D.dimU, D.dimS)`.
  let fUMap := fun k ↦ localHomologyMap R uMap huMap_pre k
  let fUIncl := fun k ↦ localHomologyMap R uIncl huIncl_pre k
  let fSIncl := fun k ↦ localHomologyMap R sIncl hsIncl_pre k
  have htens_eq :
      GradedObject.Monoidal.tensorHom fUMap fSIncl n =
        c • GradedObject.Monoidal.tensorHom fUIncl fSIncl n := by
    have hnatM := localHomologyKunnethIso_hom_naturality isClosed_singleton isClosed_singleton
      isClosed_singleton isClosed_singleton uMap sIncl huMap_pre hsIncl_pre n
    have hnatI := localHomologyKunnethIso_hom_naturality isClosed_singleton isClosed_singleton
      isClosed_singleton isClosed_singleton uIncl sIncl huIncl_pre hsIncl_pre n
    rw [← cancel_mono (localHomologyKunnethIso (K_u := ({uM} : Set (D.plaqueU (ψ p) D.rMax)))
      (K_s := ({sM} : Set (D.plaqueS (ψ p) D.rMax))) isClosed_singleton isClosed_singleton n).hom,
      hnatM, Linear.smul_comp, hnatI, hprod_set_eq, Linear.comp_smul]
  have hdimsρ := D.uniform_plaque_dims p hρ0 hρMax uρ sρ
  have hdimsM := D.uniform_plaque_dims (ψ p) D.hrMax_pos le_rfl uM sM
  let eL := tensorObjConcentratedIso
    (fun k ↦ localHomology R ({uρ} : Set (D.plaqueU p ρ)) k)
    (fun k ↦ localHomology R ({sρ} : Set (D.plaqueS p ρ)) k)
    D.dimU_add_dimS hdimsρ.2.2.2
  let eR := tensorObjConcentratedIso
    (fun k ↦ localHomology R ({uM} : Set (D.plaqueU (ψ p) D.rMax)) k)
    (fun k ↦ localHomology R ({sM} : Set (D.plaqueS (ψ p) D.rMax)) k)
    D.dimU_add_dimS hdimsM.2.2.2
  have hdeg_eq :
      (fUMap D.dimU ⊗ₘ fSIncl D.dimS) = c • (fUIncl D.dimU ⊗ₘ fSIncl D.dimS) := by
    have hM := GradedObject.Monoidal.ι_tensorHom fUMap fSIncl D.dimU D.dimS n D.dimU_add_dimS
    have hI := GradedObject.Monoidal.ι_tensorHom fUIncl fSIncl D.dimU D.dimS n D.dimU_add_dimS
    change eL.hom ≫ GradedObject.Monoidal.tensorHom fUMap fSIncl n =
      (fUMap D.dimU ⊗ₘ fSIncl D.dimS) ≫ eR.hom at hM
    change eL.hom ≫ GradedObject.Monoidal.tensorHom fUIncl fSIncl n =
      (fUIncl D.dimU ⊗ₘ fSIncl D.dimS) ≫ eR.hom at hI
    rw [← cancel_mono eR.hom, ← hM, htens_eq, Linear.comp_smul, hI, Linear.smul_comp]
  -- Cancel the isomorphisms `fUIncl D.dimU` and `fSIncl D.dimS` to isolate the unstable scalar.
  let isoUI := localHomologyIsoOfIsOpenEmbedding R huIncl_emb uρ D.dimU ≪≫
    localHomologySetEqIso (congrArg Set.singleton huIncl_pt) D.dimU
  let isoSI := localHomologyIsoOfIsOpenEmbedding R hsIncl_emb sρ D.dimS ≪≫
    localHomologySetEqIso (congrArg Set.singleton hsIncl_pt) D.dimS
  let isoUM := localHomologyIsoOfIsOpenEmbedding R huMap_emb uρ D.dimU
  have hfUI : fUIncl D.dimU = isoUI.hom := by
    simp only [R, fUIncl, isoUI, Iso.trans_hom, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologySetEqIso_hom, localHomologyMap_comp_localHomologyRestriction]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ _
  have hfSI : fSIncl D.dimS = isoSI.hom := by
    simp only [R, fSIncl, isoSI, Iso.trans_hom, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologySetEqIso_hom, localHomologyMap_comp_localHomologyRestriction]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ _
  have hfUM : fUMap D.dimU = isoUM.hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom]
  have hwhisk : (isoUI.inv ≫ isoUM.hom) ▷ D.sFiber (ψ p) =
      c • 𝟙 (D.uFiber (ψ p) ⊗ D.sFiber (ψ p)) := by
    have hcomp := congrArg ((isoUI.inv ⊗ₘ isoSI.inv) ≫ ·) hdeg_eq
    rw [hfUM, hfUI, hfSI, Linear.comp_smul, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, tensorHom_id, id_whiskerRight] at hcomp
    exact hcomp
  have hscalar_psi : isoUI.inv ≫ isoUM.hom = c • 𝟙 (D.uFiber (ψ p)) :=
    (eq_smul_id_iff_whiskerRight hdimsM.2.1 (isoUI.inv ≫ isoUM.hom) c).mpr hwhisk
  -- Identify `isoUI.inv ≫ isoUM.hom` with the conjugate of `inducedUnstableIso hψ p`.
  let eFix : D.uFiber (ψ p) ≅ D.uFiber p := eqToIso (congrArg D.uFiber hfix)
  have hisoUI_eq : isoUI ≪≫ eFix =
      localHomologyIsoOfIsOpenEmbedding R (D.isOpenEmbedding_plaqueUIncl p hρMax) uρ D.dimU :=
    localHomologyIso_plaqueUIncl_of_eq D hfix hρ0 hρMax
  have hind : (inducedUnstableIso hψ p ≪≫ eFix).hom = c • 𝟙 (D.uFiber p) := by
    have hdeg := inducedUnstableIsoDeg_eq_of_radius hψ p D.dimU hρ0 hρMax hmap
    have hdimU_rfl : inducedUnstableIso hψ p = inducedUnstableIsoDeg hψ p D.dimU := by
      apply Iso.ext
      exact Category.comp_id _
    have hmain : (inducedUnstableIso hψ p).hom =
        (isoUI ≪≫ eFix).inv ≫ isoUM.hom := by
      rw [hdimU_rfl, hdeg, hisoUI_eq]
      simp only [Iso.trans_hom, Iso.symm_hom]
      congr 1
    calc (inducedUnstableIso hψ p ≪≫ eFix).hom
        = eFix.inv ≫ (isoUI.inv ≫ isoUM.hom) ≫ eFix.hom := by
            rw [Iso.trans_hom, hmain]; simp [Category.assoc]
      _ = eFix.inv ≫ (c • 𝟙 (D.uFiber (ψ p))) ≫ eFix.hom := by rw [hscalar_psi]
      _ = c • 𝟙 (D.uFiber p) := by simp
  have hsc := inducedUnstableIso_hom_eq_unstableScalar_smul_of_fixed D hψ hfix
  have hfin_p := (D.uniform_plaque_dims p D.hrMax_pos le_rfl
    ⟨p, D.mem_plaqueU_self p D.hrMax_pos⟩ ⟨p, D.mem_plaqueS_self p D.hrMax_pos⟩).1
  exact (existsUnique_scalar_of_finrank_one hfin_p
    (inducedUnstableIso hψ p ≪≫ eFix).hom).unique hind hsc

/-! ### 3. Uniform constancy of the fixed-point index for large iterates -/

/-- Distance-invariance and iterate-shift identities for a lattice-shifted iterate
`h = (fLift ^ M) - ι k`. -/
private lemma shifted_iterate_dist_identities
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (heq : ∀ x k,
      fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (M : ℕ) (k : Fin n → ℤ) :
    let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (fLift ^ (M : ℤ)).trans (Homeomorph.addRight (-euclideanIntCastHom n k))
    (∀ a b, dist (h a) (h b) = dist ((fLift ^ (M : ℤ)) a) ((fLift ^ (M : ℤ)) b)) ∧
    (∀ a b, dist (h.symm a) (h.symm b) =
      dist ((fLift ^ (-(M : ℤ))) a) ((fLift ^ (-(M : ℤ))) b)) ∧
    (∀ (j : ℕ) a b, dist ((fLift ^ (j : ℤ)) (h a)) ((fLift ^ (j : ℤ)) (h b)) =
      dist ((fLift ^ ((j + M : ℕ) : ℤ)) a) ((fLift ^ ((j + M : ℕ) : ℤ)) b)) ∧
    (∀ (j : ℕ) a b,
      dist ((fLift ^ (-(j : ℤ))) (h.symm a)) ((fLift ^ (-(j : ℤ))) (h.symm b)) =
      dist ((fLift ^ (-((j + M : ℕ) : ℤ))) a) ((fLift ^ (-((j + M : ℕ) : ℤ))) b)) ∧
    (∀ t : ℕ, ∃ v : Fin n → ℤ, ∀ a,
      (h ^ t) a = (fLift ^ ((t * M : ℕ) : ℤ)) a + euclideanIntCastHom n v) ∧
    (∀ t : ℕ, ∃ v : Fin n → ℤ, ∀ a,
      (h.symm ^ t) a = (fLift ^ (-((t * M : ℕ) : ℤ))) a + euclideanIntCastHom n v) := by
  intro h
  have h_apply : ∀ a, h a = (fLift ^ (M : ℤ)) a + euclideanIntCastHom n (-k) := fun a ↦ by
    change (fLift ^ (M : ℤ)) a + -euclideanIntCastHom n k = _
    rw [map_neg]
  have hsymm_apply : ∀ a, h.symm a = (fLift ^ (-(M : ℤ))) (a + euclideanIntCastHom n k) := by
    intro a
    apply h.injective
    rw [h.apply_symm_apply]
    symm
    change (fLift ^ (M : ℤ)) ((fLift ^ (-(M : ℤ))) (a + euclideanIntCastHom n k)) +
      -euclideanIntCastHom n k = a
    rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero]
    simp
  have h1 : ∀ a b, dist (h a) (h b) = dist ((fLift ^ (M : ℤ)) a) ((fLift ^ (M : ℤ)) b) := by
    intro a b; rw [h_apply, h_apply, dist_add_right]
  have h2 : ∀ a b,
      dist (h.symm a) (h.symm b) = dist ((fLift ^ (-(M : ℤ))) a) ((fLift ^ (-(M : ℤ))) b) := by
    intro a b
    obtain ⟨B, hB⟩ := toralLift_zpow_equivariant hA heq (-(M : ℤ))
    rw [hsymm_apply, hsymm_apply, hB, hB, dist_add_right]
  have h3 : ∀ (j : ℕ) a b, dist ((fLift ^ (j : ℤ)) (h a)) ((fLift ^ (j : ℤ)) (h b)) =
      dist ((fLift ^ ((j + M : ℕ) : ℤ)) a) ((fLift ^ ((j + M : ℕ) : ℤ)) b) := by
    intro j a b
    obtain ⟨B, hB⟩ := toralLift_zpow_equivariant hA heq (j : ℤ)
    rw [h_apply, h_apply, hB, hB, dist_add_right, ← homeomorph_zpow_add_apply,
      ← homeomorph_zpow_add_apply, Nat.cast_add]
  have h4 : ∀ (j : ℕ) a b,
      dist ((fLift ^ (-(j : ℤ))) (h.symm a)) ((fLift ^ (-(j : ℤ))) (h.symm b)) =
        dist ((fLift ^ (-((j + M : ℕ) : ℤ))) a) ((fLift ^ (-((j + M : ℕ) : ℤ))) b) := by
    intro j a b
    obtain ⟨B, hB⟩ := toralLift_zpow_equivariant hA heq (-((j + M : ℕ) : ℤ))
    have hcomp : ∀ x, (fLift ^ (-(j : ℤ))) (h.symm x) =
        (fLift ^ (-((j + M : ℕ) : ℤ))) (x + euclideanIntCastHom n k) := fun x ↦ by
      rw [hsymm_apply, ← homeomorph_zpow_add_apply,
        show -(j : ℤ) + -(M : ℤ) = -((j + M : ℕ) : ℤ) by push_cast; omega]
    rw [hcomp, hcomp, hB, hB, dist_add_right]
  have h5 : ∀ t : ℕ, ∃ v : Fin n → ℤ, ∀ a,
      (h ^ t) a = (fLift ^ ((t * M : ℕ) : ℤ)) a + euclideanIntCastHom n v := by
    intro t
    induction t with
    | zero => exact ⟨0, fun a ↦ by simp⟩
    | succ t ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨B, hB⟩ := toralLift_zpow_equivariant hA heq (M : ℤ)
      refine ⟨B *ᵥ v + (-k), fun a ↦ ?_⟩
      rw [pow_succ', Homeomorph.mul_apply, hv, h_apply, hB, ← homeomorph_zpow_add_apply,
        map_add, add_assoc,
        show (M : ℤ) + ((t * M : ℕ) : ℤ) = (((t + 1) * M : ℕ) : ℤ) by push_cast; ring]
  have h6 : ∀ t : ℕ, ∃ v : Fin n → ℤ, ∀ a,
      (h.symm ^ t) a = (fLift ^ (-((t * M : ℕ) : ℤ))) a + euclideanIntCastHom n v := by
    intro t
    induction t with
    | zero => exact ⟨0, fun a ↦ by simp⟩
    | succ t ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨B, hB⟩ := toralLift_zpow_equivariant hA heq (-(M : ℤ))
      refine ⟨B *ᵥ (v + k), fun a ↦ ?_⟩
      rw [pow_succ', Homeomorph.mul_apply, hv, hsymm_apply, add_assoc, ← map_add, hB,
        ← homeomorph_zpow_add_apply,
        show -(M : ℤ) + -((t * M : ℕ) : ℤ) = -(((t + 1) * M : ℕ) : ℤ) by push_cast; ring]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Uniform threshold for constant fixed-point index**: there exists `N₀ ≥ 1` depending only
on `D` such that for every `M ≥ N₀`, every deck shift `k : Fin n → ℤ`, and every fixed point
`p` of `h = (fLift ^ M) - ι k` with positive unstable scalar `0 < unstableScalar D h_int.symm`,
the local index of `z ↦ z - h z` at `p` equals `D.swapIndex hn`. -/
theorem ToralLocalBracket.exists_threshold_localIndex_sub_eq_swapIndex
    (D : ToralLocalBracket f fLift A) (hn : 1 ≤ n) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (M : ℕ) (k : Fin n → ℤ) (p : EuclideanSpace ℝ (Fin n)),
      N₀ ≤ M →
      let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
        (fLift ^ (M : ℤ)).trans (Homeomorph.addRight (-euclideanIntCastHom n k))
      h p = p →
      (∀ (h_int : IsBracketIntertwining D D h), 0 < unstableScalar D h_int.symm) →
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn)
          ⟨fun z ↦ z - h z, continuous_id.sub h.continuous⟩ p =
        D.swapIndex hn := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := D.exists_pos_norm_swapMap_sphere
  obtain ⟨δ', hδ'_pos, hδ'⟩ := D.hbr_unif (m₀ / 2) (half_pos hm₀_pos)
  let η : ℝ := min (min δ' (m₀ / 2)) (D.rHol / 2)
  have hη_pos : 0 < η := lt_min (lt_min hδ'_pos (half_pos hm₀_pos)) (half_pos D.hrHol_pos)
  obtain ⟨N, hN⟩ := D.exists_uniform_plaque_contraction hη_pos
  refine ⟨max N 1, le_max_right N 1, fun M k p hM hfix hpos ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (fLift ^ (M : ℤ)).trans (Homeomorph.addRight (-euclideanIntCastHom n k))
  have hM_ge_N : N ≤ M := (le_max_left N 1).trans hM
  have hM_pos : 1 ≤ M := (le_max_right N 1).trans hM
  have hfix_symm : h.symm p = p := (h.symm_apply_eq).mpr hfix.symm
  obtain ⟨hd_fwd, hd_bwd, hd_j_fwd, hd_j_bwd, hpow_fwd, hpow_bwd⟩ :=
    shifted_iterate_dist_identities D.hA D.heq M k
  have h_add_eq : Homeomorph.addRight (-euclideanIntCastHom n k) =
      Homeomorph.addRight (euclideanIntCastHom n (-k)) := by rw [map_neg]
  have h_int : IsBracketIntertwining D D h :=
    ((isBracketIntertwining_fLift D).zpow (M : ℤ)).trans
      ((isBracketIntertwining_addRight D (-k)).congr h_add_eq.symm)
  -- Step 1: Uniform bounds on `u(z) = [clamp(z), p]`, `s(z) = [p, clamp(z)]`, and `h.symm (u(z))`.
  have hcl_le : ∀ z : E, dist (clampBall p D.r₀ z) p ≤ D.r₀ :=
    fun z ↦ dist_clampBall_le p z D.hr₀_pos
  have hcl_lt_δ₀ : ∀ z : E, dist (clampBall p D.r₀ z) p < D.δ₀ :=
    fun z ↦ (hcl_le z).trans_lt D.hr₀_lt_δ₀
  have hu_dist : ∀ z : E, dist (D.br (clampBall p D.r₀ z) p) p < D.rHol / 2 := fun z ↦
    (D.hr₀_br (clampBall p D.r₀ z) p (by linarith [hcl_le z, D.hr₀_pos])).2
  have hs_dist : ∀ z : E, dist (D.br p (clampBall p D.r₀ z)) p < D.rHol / 2 := fun z ↦
    (D.hr₀_br p (clampBall p D.r₀ z) (by rw [dist_comm]; linarith [hcl_le z, D.hr₀_pos])).1
  have hu_unst : ∀ z : E,
      D.br (clampBall p D.r₀ z) p ∈ localUnstableSet fLift D.ε₀ p := fun z ↦
    (D.hbr_mem (clampBall p D.r₀ z) p (hcl_lt_δ₀ z)).2
  have hs_st : ∀ z : E,
      D.br p (clampBall p D.r₀ z) ∈ localStableSet fLift D.ε₀ p := fun z ↦
    (D.hbr_mem p (clampBall p D.r₀ z) (by rw [dist_comm]; exact hcl_lt_δ₀ z)).1
  have hhu_lt_η : ∀ z : E, dist (h.symm (D.br (clampBall p D.r₀ z) p)) p < η := fun z ↦ by
    have hdist : dist (h.symm (D.br (clampBall p D.r₀ z) p)) p =
        dist (h.symm (D.br (clampBall p D.r₀ z) p)) (h.symm p) := by rw [hfix_symm]
    rw [hdist, hd_bwd]
    exact (hN M hM_ge_N p (D.br (clampBall p D.r₀ z) p)).2 (hu_unst z)
  have hhu_unst : ∀ z : E,
      h.symm (D.br (clampBall p D.r₀ z) p) ∈ localUnstableSet fLift D.ε₀ p := by
    intro z j
    have hdist : dist ((fLift ^ (-(j : ℤ))) p)
        ((fLift ^ (-(j : ℤ))) (h.symm (D.br (clampBall p D.r₀ z) p))) =
      dist ((fLift ^ (-(j : ℤ))) (h.symm p))
        ((fLift ^ (-(j : ℤ))) (h.symm (D.br (clampBall p D.r₀ z) p))) := by rw [hfix_symm]
    change dist ((fLift ^ (-(j : ℤ))) p)
      ((fLift ^ (-(j : ℤ))) (h.symm (D.br (clampBall p D.r₀ z) p))) ≤ D.ε₀
    rw [hdist, hd_j_bwd]
    exact hu_unst z (j + M)
  have hhu_s_lt : ∀ z : E,
      dist (h.symm (D.br (clampBall p D.r₀ z) p)) (D.br p (clampBall p D.r₀ z)) < D.rHol := by
    intro z
    have htri := dist_triangle (h.symm (D.br (clampBall p D.r₀ z) p)) p
      (D.br p (clampBall p D.r₀ z))
    rw [dist_comm p (D.br p (clampBall p D.r₀ z))] at htri
    linarith [hhu_lt_η z, hs_dist z, min_le_right (min δ' (m₀ / 2)) (D.rHol / 2)]
  have hrHol_lt_δ₀ : D.rHol < D.δ₀ := by
    linarith [D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
  -- Step 2: Construct the continuous shearing map `φ` and verify `φ p = p` and isolated zero.
  have hcl_cont : Continuous (clampBall p D.r₀) := continuous_clampBall p D.hr₀_pos
  have hu_cont : Continuous (fun z : E ↦ D.br (clampBall p D.r₀ z) p) :=
    D.continuousOn_br.comp_continuous (hcl_cont.prodMk continuous_const) hcl_lt_δ₀
  have hs_cont : Continuous (fun z : E ↦ D.br p (clampBall p D.r₀ z)) :=
    D.continuousOn_br.comp_continuous (continuous_const.prodMk hcl_cont)
      (fun z ↦ by
        change dist p (clampBall p D.r₀ z) < D.δ₀
        rw [dist_comm]
        exact hcl_lt_δ₀ z)
  let φ : C(E, E) :=
    ⟨fun z ↦ D.br (h.symm (D.br (clampBall p D.r₀ z) p)) (D.br p (clampBall p D.r₀ z)),
      D.continuousOn_br.comp_continuous ((h.symm.continuous.comp hu_cont).prodMk hs_cont)
        (fun z ↦ (hhu_s_lt z).trans hrHol_lt_δ₀)⟩
  have hφp : φ p = p := by
    change D.br (h.symm (D.br (clampBall p D.r₀ p) p)) (D.br p (clampBall p D.r₀ p)) = p
    rw [clampBall_self, D.br_self, hfix_symm, D.br_self]
  have hbr_hu_p : ∀ z : E, D.br (h.symm (D.br (clampBall p D.r₀ z) p)) p =
      h.symm (D.br (clampBall p D.r₀ z) p) := by
    intro z
    have hlt : dist (h.symm (D.br (clampBall p D.r₀ z) p)) p < D.δ₀ :=
      ((hhu_lt_η z).trans_le (min_le_right _ _)).trans (by linarith [D.hrHol_pos, hrHol_lt_δ₀])
    exact (D.hbr_uniq _ p _ hlt
      (fun j ↦ by rw [dist_self]; linarith [D.hc₀_pos])
      (fun j ↦ (hhu_unst z j).trans (by linarith [D.hε₀_le, D.hε₀_pos]))).symm
  have hbr_p_s : ∀ z : E,
      D.br p (D.br p (clampBall p D.r₀ z)) = D.br p (clampBall p D.r₀ z) := by
    intro z
    have hlt : dist (D.br p (clampBall p D.r₀ z)) p < D.δ₀ :=
      (hs_dist z).trans (by linarith [D.hrHol_pos, hrHol_lt_δ₀])
    exact (D.hbr_uniq p _ _ (by rwa [dist_comm])
      (fun j ↦ (hs_st z j).trans (by linarith [D.hε₀_le, D.hε₀_pos]))
      (fun j ↦ by rw [dist_self]; linarith [D.hc₀_pos])).symm
  have hφ_iso_ball : ∀ z ∈ Metric.closedBall p D.r₀, φ z = p → z = p := by
    intro z hz hφz
    have hz_le : dist z p ≤ D.r₀ := mem_closedBall.mp hz
    have hcl : clampBall p D.r₀ z = z := clampBall_eq_self D.hr₀_pos hz_le
    let u : E := D.br z p
    let s : E := D.br p z
    have hw : D.br (h.symm u) s = p := by simpa [φ, hcl, u, s] using hφz
    have hhu_lt_δ₀ : dist (h.symm u) p < D.δ₀ := by
      have := hhu_lt_η z; rw [hcl] at this
      exact (this.trans_le (min_le_right _ _)).trans (by linarith [D.hrHol_pos, hrHol_lt_δ₀])
    have hs_lt_δ₀ : dist p s < D.δ₀ := by
      rw [dist_comm]; have := hs_dist z; rw [hcl] at this
      exact this.trans (by linarith [D.hrHol_pos, hrHol_lt_δ₀])
    have hhus_lt_δ₀ : dist (h.symm u) s < D.δ₀ := by
      have := hhu_s_lt z; rw [hcl] at this; exact this.trans hrHol_lt_δ₀
    have hu_eq : u = p := by
      have h1 : D.br (D.br (h.symm u) s) p = D.br (h.symm u) p :=
        D.br_left_absorb hhus_lt_δ₀ hhu_lt_δ₀ (by rw [hw, dist_self]; exact D.hδ₀_pos)
      rw [hw, D.br_self] at h1
      have h2 := hbr_hu_p z; rw [hcl] at h2
      have h3 : h.symm u = p := h2.symm.trans h1.symm
      exact h.symm.injective (h3.trans hfix_symm.symm)
    have hs_eq : s = p := by
      have h1 : D.br p (D.br (h.symm u) s) = D.br p s :=
        D.br_right_absorb hhus_lt_δ₀ hs_lt_δ₀ (by rw [hw, dist_self]; exact D.hδ₀_pos)
      rw [hw, D.br_self] at h1
      have h2 := hbr_p_s z; rw [hcl] at h2
      exact h2.symm.trans h1.symm
    have hus_lt_δ₀ : dist u s < D.δ₀ := by rw [hu_eq, hs_eq, dist_self]; exact D.hδ₀_pos
    have hrec : D.br u s = z := D.br_reconstruct (hz_le.trans_lt D.hr₀_lt_δ₀) hus_lt_δ₀
    rw [← hrec, hu_eq, hs_eq, D.br_self]
  -- Step 3: Isolated zero of `G = id - h` at `p`, and isolated zero of `G ∘ φ` on `closedBall`.
  let G : C(E, E) := ⟨fun z ↦ z - h z, continuous_id.sub h.continuous⟩
  have hGp : G p = 0 := sub_eq_zero.mpr hfix.symm
  have hG_iso : ∀ᶠ z in 𝓝[≠] p, G z ≠ G p := by
    have hfin_tor : (Function.fixedPoints ⇑(f ^ M)).Finite :=
      finite_fixedPoints_pow_of_isTopologicalAnosov D.hTA hM_pos
    let S : Set E := {z ∈ Metric.ball p (1 / 4) | h z = z}
    have hS_fin : S.Finite := by
      refine Set.Finite.of_finite_image (f := euclideanTorusMk n) ?_ ?_
      · refine hfin_tor.subset fun y hy ↦ ?_
        rcases hy with ⟨z, ⟨_, hhz⟩, rfl⟩
        change (f ^ M) (euclideanTorusMk n z) = euclideanTorusMk n z
        have hliftM :
            euclideanTorusMk n ((fLift ^ (M : ℤ)) z) = (f ^ M) (euclideanTorusMk n z) := by
          have := toralLift_zpow_semiconj D.hlift (M : ℤ) z
          simpa using this
        have hmk_h : euclideanTorusMk n (h z) = euclideanTorusMk n ((fLift ^ (M : ℤ)) z) := by
          change euclideanTorusMk n ((fLift ^ (M : ℤ)) z + -euclideanIntCastHom n k) = _
          have hk0 : euclideanTorusMk n (euclideanIntCastHom n k) = 0 :=
            (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩
          rw [map_add, map_neg, hk0, neg_zero, add_zero]
        rw [← hliftM, ← hmk_h, hhz]
      · intro x hx y hy hxy
        have hinj := (isOpenEmbedding_euclideanTorusMk_ball p le_rfl).injective
        exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx.1⟩) (a₂ := ⟨y, hy.1⟩) hxy)
    have hS'_closed : IsClosed (S \ {p}) := (hS_fin.sdiff).isClosed
    have hp_not : p ∉ S \ {p} := fun h ↦ h.2 rfl
    have hnhds : (S \ {p})ᶜ ∩ Metric.ball p (1 / 4) ∈ 𝓝 p :=
      (hS'_closed.isOpen_compl.inter Metric.isOpen_ball).mem_nhds
        ⟨hp_not, Metric.mem_ball_self (by norm_num)⟩
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z ⟨hzS, hzB⟩ hzp
    rw [hGp]
    intro hGz
    have hhz : h z = z := (sub_eq_zero.mp hGz).symm
    exact hzS ⟨⟨hzB, hhz⟩, hzp⟩
  have hGφ_iso : ∀ z ∈ Metric.closedBall p D.r₀, (G.comp φ) z = 0 → z = p := by
    intro z hz hGφz
    have hz_le : dist z p ≤ D.r₀ := mem_closedBall.mp hz
    have hcl : clampBall p D.r₀ z = z := clampBall_eq_self D.hr₀_pos hz_le
    let u : E := D.br z p
    let s : E := D.br p z
    let w : E := D.br (h.symm u) s
    have hw_eq : φ z = w := by simp [φ, hcl, u, s, w]
    have hhw : h w = w := (sub_eq_zero.mp (by simpa [G, hw_eq] using hGφz)).symm
    have hhus_lt_δ₀ : dist (h.symm u) s < D.δ₀ := by
      have := hhu_s_lt z; rw [hcl] at this; exact this.trans hrHol_lt_δ₀
    have hw_mem := D.hbr_mem (h.symm u) s hhus_lt_δ₀
    have hu_mem := D.hbr_mem z p (hz_le.trans_lt D.hr₀_lt_δ₀)
    have hs_mem := D.hbr_mem p z (by rw [dist_comm]; exact hz_le.trans_lt D.hr₀_lt_δ₀)
    -- `w = z` by lifted two-sided expansivity.
    have hwz : w = z := by
      apply D.hexp.2
      intro j
      by_cases hj : 0 ≤ j
      · lift j to ℕ using hj
        have h1 : dist ((fLift ^ (j : ℤ)) w) ((fLift ^ (j : ℤ)) u) ≤ D.ε₀ := by
          have hstep :
              dist ((fLift ^ (j : ℤ)) (h w)) ((fLift ^ (j : ℤ)) (h (h.symm u))) =
                dist ((fLift ^ ((j + M : ℕ) : ℤ)) w)
                  ((fLift ^ ((j + M : ℕ) : ℤ)) (h.symm u)) :=
            hd_j_fwd j w (h.symm u)
          rw [hhw, h.apply_symm_apply] at hstep
          rw [hstep, dist_comm]
          exact hw_mem.1 (j + M)
        have h2 : dist ((fLift ^ (j : ℤ)) u) ((fLift ^ (j : ℤ)) z) ≤ D.ε₀ := by
          rw [dist_comm]; exact hu_mem.1 j
        have htri := dist_triangle ((fLift ^ (j : ℤ)) w) ((fLift ^ (j : ℤ)) u)
          ((fLift ^ (j : ℤ)) z)
        linarith [D.hε₀_le, D.hε₀_pos]
      · let m : ℕ := (-j).toNat
        have hjm : j = -(m : ℤ) := by omega
        rw [hjm]
        have h1 : dist ((fLift ^ (-(m : ℤ))) w) ((fLift ^ (-(m : ℤ))) s) ≤ D.ε₀ := by
          rw [dist_comm]; exact hw_mem.2 m
        have h2 : dist ((fLift ^ (-(m : ℤ))) s) ((fLift ^ (-(m : ℤ))) z) ≤ D.ε₀ := by
          rw [dist_comm]; exact hs_mem.2 m
        have htri := dist_triangle ((fLift ^ (-(m : ℤ))) w) ((fLift ^ (-(m : ℤ))) s)
          ((fLift ^ (-(m : ℤ))) z)
        linarith [D.hε₀_le, D.hε₀_pos]
    -- Left absorption gives `h.symm u = u`, hence `u = p` by backward contraction.
    have hhu_lt_δ₀ : dist (h.symm u) p < D.δ₀ := by
      have := hhu_lt_η z; rw [hcl] at this
      exact (this.trans_le (min_le_right _ _)).trans (by linarith [D.hrHol_pos, hrHol_lt_δ₀])
    have hhu_eq_u : h.symm u = u := by
      have h1 : D.br (D.br (h.symm u) s) p = D.br (h.symm u) p :=
        D.br_left_absorb hhus_lt_δ₀ hhu_lt_δ₀
          (by change dist w p < D.δ₀; rw [hwz]; exact hz_le.trans_lt D.hr₀_lt_δ₀)
      have h2 := hbr_hu_p z; rw [hcl] at h2
      change D.br w p = D.br (h.symm u) p at h1
      rw [hwz, h2] at h1
      exact h1.symm
    have hu_eq_p : u = p := by
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨Nε, hNε⟩ := D.exists_uniform_plaque_contraction hε
      have hfix_t : ∀ t : ℕ, (h.symm ^ t) u = u ∧ (h.symm ^ t) p = p := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          refine ⟨?_, ?_⟩
          · rw [pow_succ', Homeomorph.mul_apply, ih.1, hhu_eq_u]
          · rw [pow_succ', Homeomorph.mul_apply, ih.2, hfix_symm]
      obtain ⟨v, hv⟩ := hpow_bwd Nε
      have hd_eq : dist u p = dist ((fLift ^ (-((Nε * M : ℕ) : ℤ))) u)
          ((fLift ^ (-((Nε * M : ℕ) : ℤ))) p) := by
        calc dist u p = dist ((h.symm ^ Nε) u) ((h.symm ^ Nε) p) := by
              rw [(hfix_t Nε).1, (hfix_t Nε).2]
          _ = dist ((fLift ^ (-((Nε * M : ℕ) : ℤ))) u) ((fLift ^ (-((Nε * M : ℕ) : ℤ))) p) := by
              rw [hv u, hv p, dist_add_right]
      rw [hd_eq]
      have hge : Nε ≤ Nε * M := Nat.le_mul_of_pos_right Nε hM_pos
      have hu_u : u ∈ localUnstableSet fLift D.ε₀ p := hu_mem.2
      exact ((hNε (Nε * M) hge p u).2 hu_u).le
    -- Then `z = w = s`, so `h s = s`, hence `s = p` by forward contraction.
    have hzs : z = s := by
      have hps : D.br p s = s := by have := hbr_p_s z; rwa [hcl] at this
      calc z = w := hwz.symm
        _ = D.br (h.symm p) s := by rw [← hu_eq_p]
        _ = D.br p s := by rw [hfix_symm]
        _ = s := hps
    have hhs : h s = s := by rw [← hzs, ← hwz]; exact hhw
    have hs_eq_p : s = p := by
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨Nε, hNε⟩ := D.exists_uniform_plaque_contraction hε
      have hfix_t : ∀ t : ℕ, (h ^ t) s = s ∧ (h ^ t) p = p := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          refine ⟨?_, ?_⟩
          · rw [pow_succ', Homeomorph.mul_apply, ih.1, hhs]
          · rw [pow_succ', Homeomorph.mul_apply, ih.2, hfix]
      obtain ⟨v, hv⟩ := hpow_fwd Nε
      have hd_eq : dist s p = dist ((fLift ^ ((Nε * M : ℕ) : ℤ)) s)
          ((fLift ^ ((Nε * M : ℕ) : ℤ)) p) := by
        calc dist s p = dist ((h ^ Nε) s) ((h ^ Nε) p) := by
              rw [(hfix_t Nε).1, (hfix_t Nε).2]
          _ = dist ((fLift ^ ((Nε * M : ℕ) : ℤ)) s) ((fLift ^ ((Nε * M : ℕ) : ℤ)) p) := by
              rw [hv s, hv p, dist_add_right]
      rw [hd_eq]
      have hge : Nε ≤ Nε * M := Nat.le_mul_of_pos_right Nε hM_pos
      exact ((hNε (Nε * M) hge p s).1 hs_mem.1).le
    exact hzs.trans hs_eq_p
  -- Step 4: Boundary homotopy from `G ∘ φ` to `D.swapMap p` on `sphere p D.r₀`.
  let H : (G.comp φ).Homotopy (D.swapMap p) :=
    { toFun := fun q ↦ (1 - (q.1 : ℝ)) • (G.comp φ) q.2 + (q.1 : ℝ) • D.swapMap p q.2
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((G.comp φ).continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((D.swapMap p).continuous.comp continuous_snd))
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by simp }
  have hH_bdry : ∀ (t : unitInterval) (z : E),
      z ∈ Metric.sphere p D.r₀ → H (t, z) ≠ 0 := by
    intro t z hz
    have hz_dist : dist z p = D.r₀ := mem_sphere.mp hz
    have hcl : clampBall p D.r₀ z = z := clampBall_eq_self D.hr₀_pos hz_dist.le
    let u : E := D.br z p
    let s : E := D.br p z
    let w : E := D.br (h.symm u) s
    have h1 : dist w s < m₀ / 2 := by
      have hps : D.br p s = s := by have := hbr_p_s z; rwa [hcl] at this
      have hhus_lt_δ₀ : dist (h.symm u) s < D.δ₀ := by
        have := hhu_s_lt z; rw [hcl] at this; exact this.trans hrHol_lt_δ₀
      have hps_lt_δ₀ : dist p s < D.δ₀ := by
        rw [dist_comm]; have := hs_dist z; rw [hcl] at this
        exact this.trans (by linarith [D.hrHol_pos, hrHol_lt_δ₀])
      have hhu_lt_δ' : dist (h.symm u) p < δ' := by
        have := hhu_lt_η z; rw [hcl] at this
        exact this.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      rw [← hps]
      exact hδ' (h.symm u) p s s hhus_lt_δ₀ hps_lt_δ₀ hhu_lt_δ' (by rwa [dist_self])
    have h2 : dist (h w) u < m₀ / 2 := by
      have hhus_lt_δ₀ : dist (h.symm u) s < D.δ₀ := by
        have := hhu_s_lt z; rw [hcl] at this; exact this.trans hrHol_lt_δ₀
      have hw_st : w ∈ localStableSet fLift D.ε₀ (h.symm u) :=
        (D.hbr_mem (h.symm u) s hhus_lt_δ₀).1
      rw [← h.apply_symm_apply u, hd_fwd]
      exact ((hN M hM_ge_N (h.symm u) w).1 hw_st).trans_le
        ((min_le_left _ _).trans (min_le_right _ _))
    have hdiff : ‖(G.comp φ) z - D.swapMap p z‖ < m₀ := by
      have hsw : D.swapMap p z = s - u := D.swapMap_apply_of_dist_le hz_dist.le
      have hGφ : (G.comp φ) z = w - h w := by simp [G, φ, hcl, u, s, w]
      rw [hGφ, hsw, show (w - h w) - (s - u) = (w - s) + (u - h w) by abel]
      calc ‖(w - s) + (u - h w)‖
          ≤ ‖w - s‖ + ‖u - h w‖ := norm_add_le _ _
        _ = dist w s + dist (h w) u := by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u (h w)]
        _ < m₀ / 2 + m₀ / 2 := add_lt_add h1 h2
        _ = m₀ := add_halves m₀
    have hsw_ge : m₀ ≤ ‖D.swapMap p z‖ := hm₀ p z hz
    have ht0 : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have ht1 : 1 - (t : ℝ) ≤ 1 := sub_le_self 1 t.2.1
    have hH_eq : H (t, z) =
        D.swapMap p z + (1 - (t : ℝ)) • ((G.comp φ) z - D.swapMap p z) := by
      change (1 - (t : ℝ)) • (G.comp φ) z + (t : ℝ) • D.swapMap p z = _
      rw [smul_sub]
      module
    intro hzero
    rw [hH_eq] at hzero
    have heq : D.swapMap p z = -((1 - (t : ℝ)) • ((G.comp φ) z - D.swapMap p z)) :=
      eq_neg_of_add_eq_zero_left hzero
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0] at hnorm
    have hlt : (1 - (t : ℝ)) * ‖(G.comp φ) z - D.swapMap p z‖ < ‖D.swapMap p z‖ :=
      calc (1 - (t : ℝ)) * ‖(G.comp φ) z - D.swapMap p z‖
          ≤ 1 * ‖(G.comp φ) z - D.swapMap p z‖ :=
            mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ = ‖(G.comp φ) z - D.swapMap p z‖ := one_mul _
        _ < m₀ := hdiff
        _ ≤ ‖D.swapMap p z‖ := hsw_ge
    linarith
  have hidx_comp :
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) (G.comp φ) p =
        D.swapIndex hn := by
    rw [← D.localIndex_swapMap_eq_swapIndex hn p]
    exact localIndex_eq_of_boundary_homotopy hn H D.hr₀_pos hH_bdry
      (by simp [hφp, hGp]) hGφ_iso (D.swapMap_apply_self p)
      (fun z hz h0 ↦ D.eq_of_swapMap_eq_zero hz h0)
  have hφ_iso_nhds : ∀ᶠ z in 𝓝[≠] p, φ z ≠ φ p := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p D.hr₀_pos),
      self_mem_nhdsWithin] with z hz hzp hφz
    exact hzp (hφ_iso_ball z hz (hφz.trans hφp))
  have hprod_idx :
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p *
        (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) G p =
      D.swapIndex hn := by
    rw [← hidx_comp]
    have hcomp := localIndex_comp_of_isolated (euclideanOrientation n hn)
      (euclideanOrientation n hn) (euclideanOrientation n hn) (finrank_euclidean n)
      (f := φ) (g := G) hφ_iso_nhds (by rw [hφp]; exact hG_iso)
    rw [hφp] at hcomp
    exact hcomp.symm
  -- Step 5: Compute `(localIndex φ p : ℚ) = unstableScalar D h_int.symm > 0`, hence `= 1`.
  obtain ⟨r_int, hr_int_pos, _, _, hmap_int, _⟩ := h_int.symm.2.2
  obtain ⟨d_br, hd_br_pos, hd_br⟩ := D.hbr_unif D.r₀ D.hr₀_pos
  let ρ : ℝ := min (min (min D.rMax D.r₀) d_br) r_int
  have hρ_pos : 0 < ρ := lt_min (lt_min (lt_min D.hrMax_pos D.hr₀_pos) hd_br_pos) hr_int_pos
  have hρ_le_rMax : ρ ≤ D.rMax :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ_le_d : ρ ≤ d_br := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_rint : ρ ≤ r_int := min_le_right _ _
  have hprod_ball : ∀ z ∈ D.prodNbhd p ρ, dist z p < D.r₀ := by
    intro z hz
    let q := (D.prodChart p hρ_le_rMax).symm ⟨z, hz⟩
    have hz_eq : D.br q.1.1 q.2.1 = z :=
      congrArg Subtype.val ((D.prodChart p hρ_le_rMax).right_inv ⟨z, hz⟩)
    rw [← hz_eq]
    have hus : dist q.1.1 q.2.1 < D.δ₀ := by
      have htri := dist_triangle q.1.1 p q.2.1
      rw [dist_comm p q.2.1] at htri
      linarith [q.1.2.1, q.2.2.1, hρ_le_rMax, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    have hpp : dist p p < D.δ₀ := by simpa using D.hδ₀_pos
    have h := hd_br q.1.1 p q.2.1 p hus hpp (q.1.2.1.trans_le hρ_le_d) (q.2.2.1.trans_le hρ_le_d)
    rwa [D.br_self] at h
  have hφ_idx_rat :
      ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p : ℚ) =
        unstableScalar D h_int.symm := by
    refine localIndex_rat_eq_unstableScalar_of_prodMap D hn h_int.symm hfix_symm φ hφp
      hρ_pos hρ_le_rMax
      (fun a b hab ↦
        ⟨(hmap_int a b (hab.trans_le hρ_le_rint)).1.trans_le
          (D.hr₀_le.trans (by linarith [D.hrHol_le, D.hrHol_pos, D.hrMax_pos])),
          (hmap_int a b (hab.trans_le hρ_le_rint)).2⟩)
      (fun z hz hφz ↦ hφ_iso_ball z (mem_closedBall.mpr (hprod_ball z hz).le) hφz)
      (fun u s ↦ ?_)
    have hz_mem : D.prodEmbed p hρ_le_rMax (u, s) ∈ D.prodNbhd p ρ :=
      (D.prodChart p hρ_le_rMax (u, s)).2
    have hcl_z : clampBall p D.r₀ (D.prodEmbed p hρ_le_rMax (u, s)) =
        D.prodEmbed p hρ_le_rMax (u, s) :=
      clampBall_eq_self D.hr₀_pos (hprod_ball _ hz_mem).le
    have hleft : (D.prodChart p hρ_le_rMax).symm ⟨D.prodEmbed p hρ_le_rMax (u, s), hz_mem⟩ =
        (u, s) := (D.prodChart p hρ_le_rMax).left_inv (u, s)
    have hbr_zp : D.br (D.prodEmbed p hρ_le_rMax (u, s)) p = u.1 :=
      congrArg (fun q : D.plaqueU p ρ × D.plaqueS p ρ ↦ q.1.1) hleft
    have hbr_pz : D.br p (D.prodEmbed p hρ_le_rMax (u, s)) = s.1 :=
      congrArg (fun q : D.plaqueU p ρ × D.plaqueS p ρ ↦ q.2.1) hleft
    change D.br (h.symm (D.br (clampBall p D.r₀ (D.prodEmbed p hρ_le_rMax (u, s))) p))
        (D.br p (clampBall p D.r₀ (D.prodEmbed p hρ_le_rMax (u, s)))) = D.br (h.symm u.1) s.1
    rw [hcl_z, hbr_zp, hbr_pz]
  have hφ_idx_pos :
      0 < (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p := by
    have hq : (0 : ℚ) <
        ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p : ℚ) := by
      rw [hφ_idx_rat]; exact hpos h_int
    exact_mod_cast hq
  have hφ_idx_eq_one :
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p = 1 := by
    have hsq : ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) φ p) ^ 2 *
        ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) G p) ^ 2 = 1 := by
      rw [← mul_pow, hprod_idx, D.swapIndex_sq hn]
    have hG_ne : (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) G p ≠ 0 := by
      intro hz; rw [hz, zero_pow two_ne_zero, mul_zero] at hsq; omega
    have hG_sq_ge :
        1 ≤ ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) G p) ^ 2 := by
      have : 0 < ((euclideanOrientation n hn).localIndex (euclideanOrientation n hn) G p) ^ 2 :=
        sq_pos_of_ne_zero hG_ne
      omega
    nlinarith
  rw [hφ_idx_eq_one, one_mul] at hprod_idx
  exact hprod_idx

end FixedPointIndex

/-! ### 4. Periodic-point count on orientation cover and matrix hyperbolicity -/

section ToralHyperbolicityTheorem

variable {n : ℕ}

/-- **Exact periodic-point count on an even iterate of the orientation sublattice cover**: for
any topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` (`n ≥ 1`) with lift `fLift` and matrix
`A`, there exist an index-`≤ 2` sublattice cover `(P, B, eP, fHat, fHatLift)` and a threshold
`k₀ ≥ 1` such that `g = fHat ^ (2 * k₀)` and `C = B ^ (2 * k₀)` satisfy
`Nat.card (Function.fixedPoints ⇑(g ^ m)) = ((1 - C ^ m).det).natAbs` for all `m ≥ 1`. -/
theorem exists_cover_pow_card_fixedPoints_eq_abs_det (hn : 1 ≤ n)
    {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k,
      fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (hTA : IsTopologicalAnosov f) :
    ∃ (P B : Matrix (Fin n) (Fin n) ℤ)
      (eP : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (fHat : EuclideanTorus n ≃ₜ EuclideanTorus n)
      (fHatLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (k₀ : ℕ),
      1 ≤ k₀ ∧ (P.det = 1 ∨ P.det = 2) ∧ A * P = P * B ∧ |B.det| = 1 ∧
      (∀ x, eP x = euclideanMatrixCLM P x) ∧
      (∀ x, fHatLift x = eP.symm (fLift (eP x))) ∧
      (∀ x, euclideanTorusMk n (fHatLift x) = fHat (euclideanTorusMk n x)) ∧
      (∀ x k, fHatLift (x + euclideanIntCastHom n k) =
        fHatLift x + euclideanIntCastHom n (B *ᵥ k)) ∧
      IsTopologicalAnosov fHat ∧
      (∀ m : ℕ, 1 ≤ m →
        Nat.card (Function.fixedPoints ⇑((fHat ^ (2 * k₀)) ^ m)) =
          (((1 : Matrix (Fin n) (Fin n) ℤ) - (B ^ (2 * k₀)) ^ m).det).natAbs) := by
  obtain ⟨D⟩ := exists_toralBracketData hA hlift heq hTA
  obtain ⟨P, B, eP, fHat, fHatLift, hPdet, hker, hAP, hBdet, heP, hconj, hfHat_lift, hfHat_eq,
      hfHat_TA⟩ :=
    exists_sublattice_cover_toralAnosov hA hlift heq hTA D.orientHom D.orientHom_mulVec
  obtain ⟨D_hat⟩ := exists_toralBracketData hBdet hfHat_lift hfHat_eq hfHat_TA
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := D_hat.exists_threshold_localIndex_sub_eq_swapIndex hn
  refine ⟨P, B, eP, fHat, fHatLift, N₀, hN₀_pos, hPdet, hAP, hBdet, heP, hconj, hfHat_lift,
    hfHat_eq, hfHat_TA, fun m hm ↦ ?_⟩
  let M : ℕ := 2 * N₀ * m
  have hM_ge : N₀ ≤ M := by dsimp [M]; nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hg_pow : (fHat ^ (2 * N₀)) ^ m = fHat ^ M := by rw [← pow_mul]
  have hgl_pow : (fHatLift ^ (2 * N₀)) ^ m = fHatLift ^ M := by rw [← pow_mul]
  have hB_pow : (B ^ (2 * N₀)) ^ m = B ^ M := by rw [← pow_mul]
  rw [hg_pow, hB_pow]
  let gM : C(EuclideanTorus n, EuclideanTorus n) := ⟨⇑(fHat ^ M), (fHat ^ M).continuous⟩
  let gMLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨⇑(fHatLift ^ M), (fHatLift ^ M).continuous⟩
  have hfin : {q : EuclideanTorus n | gM q = q}.Finite :=
    finite_fixedPoints_pow_of_isTopologicalAnosov hfHat_TA hM_pos
  have hliftM : ∀ x,
      euclideanTorusMk n (gMLift x) = gM (euclideanTorusMk n x) := by
    intro x
    have := toralLift_zpow_semiconj hfHat_lift (M : ℤ) x
    simpa [gM, gMLift] using this
  have heqM : ∀ x k, gMLift (x + euclideanIntCastHom n k) =
      gMLift x + euclideanIntCastHom n ((B ^ M) *ᵥ k) :=
    toralLift_pow_equivariant hfHat_eq M
  have hsum := sum_localIndex_sub_eq_det hn gM gMLift (B ^ M) hliftM heqM hfin
  have hconst : ∀ q ∈ hfin.toFinset,
      (torusOrientation n hn).localIndex (torusOrientation n hn)
        ⟨fun z ↦ z - gM z, continuous_id.sub gM.continuous⟩ q =
      D_hat.swapIndex hn := by
    intro q hq
    have hq_fix : gM q = q := hfin.mem_toFinset.mp hq
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hdiff : euclideanTorusMk n ((fHatLift ^ M) p) = euclideanTorusMk n p :=
      (hliftM p).trans hq_fix
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hdiff
    have hfix_h :
        ((fHatLift ^ (M : ℤ)).trans (Homeomorph.addRight (-euclideanIntCastHom n k))) p = p := by
      change (fHatLift ^ M) p + -euclideanIntCastHom n k = p
      rw [← sub_eq_add_neg, hk]
      abel
    have hpos_h :
        ∀ (h_int : IsBracketIntertwining D_hat D_hat
            ((fHatLift ^ (M : ℤ)).trans (Homeomorph.addRight (-euclideanIntCastHom n k)))),
          0 < unstableScalar D_hat h_int.symm := by
      intro h_int
      rw [unstableScalar_symm D_hat h_int, inv_pos]
      have h_add_eq : Homeomorph.addRight (-euclideanIntCastHom n k) =
          Homeomorph.addRight (euclideanIntCastHom n (-k)) := by rw [map_neg]
      have h_int' : IsBracketIntertwining D_hat D_hat
          ((fHatLift ^ (M : ℤ)).trans (Homeomorph.addRight (-euclideanIntCastHom n k))) :=
        ((isBracketIntertwining_fLift D_hat).zpow (M : ℤ)).trans
          ((isBracketIntertwining_addRight D_hat (-k)).congr h_add_eq.symm)
      rw [unstableScalar_congr D_hat h_int h_int' rfl,
        unstableScalar_trans D_hat ((isBracketIntertwining_fLift D_hat).zpow (M : ℤ))
          ((isBracketIntertwining_addRight D_hat (-k)).congr h_add_eq.symm)]
      have h1 : 0 < unstableScalar D_hat ((isBracketIntertwining_fLift D_hat).zpow (M : ℤ)) := by
        have hM_even : (M : ℤ) = 2 * ((N₀ * m : ℕ) : ℤ) := by push_cast [M]; ring
        have h1' := unstableScalar_even_zpow_pos D_hat (isBracketIntertwining_fLift D_hat)
          ((N₀ * m : ℕ) : ℤ)
        rw [unstableScalar_congr D_hat ((isBracketIntertwining_fLift D_hat).zpow (M : ℤ))
          ((isBracketIntertwining_fLift D_hat).zpow (2 * ((N₀ * m : ℕ) : ℤ)))
          (by rw [hM_even])]
        exact h1'
      have h2 : 0 < unstableScalar D_hat
          ((isBracketIntertwining_addRight D_hat (-k)).congr h_add_eq.symm) := by
        rw [unstableScalar_congr D_hat _ (isBracketIntertwining_addRight D_hat (-k)) h_add_eq]
        exact unstableScalar_pos_of_sublattice_cover D D_hat eP hker heP hconj (-k)
      exact mul_pos h1 h2
    have hloc_eq := localIndex_toralSub_eq_liftSub hn gM gMLift hliftM p k
    have hfun_eq :
        (⟨fun z ↦ z - (gMLift z - euclideanIntCastHom n k),
            continuous_id.sub (gMLift.continuous.sub continuous_const)⟩ :
          C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) =
        ⟨fun z ↦ z - ((fHatLift ^ (M : ℤ)).trans
            (Homeomorph.addRight (-euclideanIntCastHom n k))) z,
          continuous_id.sub ((fHatLift ^ (M : ℤ)).trans
            (Homeomorph.addRight (-euclideanIntCastHom n k))).continuous⟩ := by
      refine ContinuousMap.ext fun z ↦ ?_
      change z - ((fHatLift ^ M) z - euclideanIntCastHom n k) =
        z - ((fHatLift ^ M) z + -euclideanIntCastHom n k)
      abel
    change (torusOrientation n hn).localIndex (torusOrientation n hn)
      ⟨fun q ↦ q - gM q, continuous_id.sub gM.continuous⟩ (euclideanTorusMk n p) = _
    rw [hloc_eq, hfun_eq]
    exact hN₀ M k p hM_ge hfix_h hpos_h
  have hsum' : (hfin.toFinset.card : ℤ) * D_hat.swapIndex hn =
      ((1 : Matrix (Fin n) (Fin n) ℤ) - B ^ M).det := by
    rw [← hsum, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsw_abs : (D_hat.swapIndex hn).natAbs = 1 := by
    have hsq := congrArg Int.natAbs (D_hat.swapIndex_sq hn)
    rw [Int.natAbs_pow] at hsq
    change (D_hat.swapIndex hn).natAbs ^ 2 = 1 at hsq
    have hne0 : (D_hat.swapIndex hn).natAbs ≠ 0 := by
      intro h0; rw [h0] at hsq; norm_num at hsq
    have hle : (D_hat.swapIndex hn).natAbs ≤ 1 := by nlinarith
    omega
  have hcard_eq : hfin.toFinset.card =
      (((1 : Matrix (Fin n) (Fin n) ℤ) - B ^ M).det).natAbs := by
    have := congrArg Int.natAbs hsum'
    rw [Int.natAbs_mul, Int.natAbs_natCast, hsw_abs, mul_one] at this
    exact this
  have hfp_eq : Function.fixedPoints ⇑(fHat ^ M) = {q : EuclideanTorus n | gM q = q} := rfl
  rw [hfp_eq, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin, hcard_eq]

/-- **Hyperbolicity of the induced matrix** (Franks 1970, Manning 1974, Hiraide 1989): for
every topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` (`n ≥ 1`) with universal-cover lift
`fLift` and induced unimodular matrix `A ∈ GL(n, ℤ)`, `A` is a Euclidean hyperbolic matrix
(has no eigenvalues on the unit circle). -/
theorem isEuclideanHyperbolicMatrix_of_isTopologicalAnosov (hn : 1 ≤ n)
    {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k,
      fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (hTA : IsTopologicalAnosov f) :
    IsEuclideanHyperbolicMatrix A := by
  obtain ⟨P, B, eP, fHat, fHatLift, k₀, hk₀_pos, hPdet, hAP, _, _, _, _, _, hfHat_TA,
      hcard⟩ :=
    exists_cover_pow_card_fixedPoints_eq_abs_det hn hA hlift heq hTA
  let g : EuclideanTorus n ≃ₜ EuclideanTorus n := fHat ^ (2 * k₀)
  let C : Matrix (Fin n) (Fin n) ℤ := B ^ (2 * k₀)
  have hg_TA : IsTopologicalAnosov g :=
    (isTopologicalAnosov_pow_iff_of_compactSpace (by omega : 0 < 2 * k₀)).mpr hfHat_TA
  have hpos : ∃ p : ℕ, 1 ≤ p ∧ ((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ p).det ≠ 0 := by
    obtain ⟨p, hp_pos, hne⟩ := exists_fixedPoint_pow_of_isTopologicalAnosov hg_TA
    have hfin := finite_fixedPoints_pow_of_isTopologicalAnosov hg_TA hp_pos
    have hcard_pos : 0 < Nat.card (Function.fixedPoints ⇑(g ^ p)) := by
      rw [Nat.card_coe_set_eq, Set.ncard_pos hfin]
      exact hne
    rw [hcard p hp_pos] at hcard_pos
    exact ⟨p, hp_pos, Int.natAbs_pos.mp hcard_pos⟩
  have hsuper : ∃ K : ℕ, 1 ≤ K ∧ ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
      (|((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ m).det| : ℝ) ^ r ≤
        (K : ℝ) ^ r * (|((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ (r * m)).det| : ℝ) := by
    obtain ⟨K, hK_pos, hK⟩ :=
      exists_supermultiplicative_fixedPoints_of_isTopologicalAnosov hg_TA
    refine ⟨K, hK_pos, fun m r hm hr ↦ ?_⟩
    have hrm : 1 ≤ r * m := Nat.mul_pos hr hm
    have hineq := hK m r hm hr
    rw [hcard m hm, hcard (r * m) hrm] at hineq
    have hreal : ((((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ m).det.natAbs : ℝ)) ^ r ≤
        (K : ℝ) ^ r * (((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ (r * m)).det.natAbs : ℝ) := by
      exact_mod_cast hineq
    have hcast : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z ↦ by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simpa only [hcast] using hreal
  have hno := no_unit_circle_eigenvalue_of_supermultiplicative_det C hpos hsuper
  have hP_ne : P.det ≠ 0 := by rcases hPdet with h | h <;> omega
  exact isEuclideanHyperbolicMatrix_of_conj_pow hn hA hP_ne hAP hno

end ToralHyperbolicityTheorem

end Dynamics
