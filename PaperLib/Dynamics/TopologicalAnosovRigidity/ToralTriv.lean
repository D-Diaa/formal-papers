/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralPlaque

/-!
# Flat Unstable Local Homology Trivialization

Constructs the canonical local transport `localTransport hxy : D.uFiber x ≅ D.uFiber y` on unstable
plaques of a toral topological Anosov homeomorphism, proves the triangle identity
`localTransport hxy ≪≫ localTransport hyz = localTransport hxz`, and builds the global flat
trivialization `globalTriv x : D.uFiber 0 ≅ D.uFiber x` over `ℝ^n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Topology Metric Set TauCeti
open scoped Matrix

namespace Dynamics

section FlatTrivialization

variable {n : ℕ} {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A : Matrix (Fin n) (Fin n) ℤ}

private lemma localHomologySetEqIso_comp_openEmbedding_inv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {g : X → Y} (hg : IsOpenEmbedding g)
    {u₁ u₂ : X} (h : u₁ = u₂) (k : ℕ) :
    (localHomologySetEqIso (show ({g u₁} : Set Y) = {g u₂} by rw [h]) k).hom ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hg u₂ k).inv =
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hg u₁ k).inv ≫
      (localHomologySetEqIso (show ({u₁} : Set X) = {u₂} by rw [h]) k).hom := by
  subst h
  simp

private lemma localHomologySetEqIso_comp_openEmbedding_hom {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {g : X → Y} (hg : IsOpenEmbedding g)
    {u₁ u₂ : X} (h : u₁ = u₂) (k : ℕ) :
    (localHomologySetEqIso (show ({u₁} : Set X) = {u₂} by rw [h]) k).hom ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hg u₂ k).hom =
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hg u₁ k).hom ≫
      (localHomologySetEqIso (show ({g u₁} : Set Y) = {g u₂} by rw [h]) k).hom := by
  subst h
  simp

/-- Unstable projection `w ↦ [w, x]` from `closedBall x (2 * D.r₀)` into `plaqueU x rHol`. -/
def ToralLocalBracket.projPlaqueU (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (hw : dist w x ≤ 2 * D.r₀) : D.plaqueU x D.rHol :=
  ⟨D.br w x, by
    have h1 := (D.hr₀_br w x hw).2
    have hwx0 : dist w x < D.δ₀ := by
      linarith [hw, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    have hbx0 : dist (D.br w x) x < D.δ₀ := by
      linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    exact ⟨by linarith [D.hrHol_pos], D.br_left_absorb hwx0 hwx0 hbx0⟩⟩

lemma ToralLocalBracket.continuousOn_projPlaqueU (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun w : EuclideanSpace ℝ (Fin n) ↦ D.br w x) (closedBall x (2 * D.r₀)) := by
  refine D.continuousOn_br.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw ↦ ?_
  have hw' : dist w x ≤ 2 * D.r₀ := mem_closedBall.mp hw
  change dist w x < D.δ₀
  linarith [hw', D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]

/-- Comparison isomorphism `H_{dimU}(plaqueU x r | u₁) ≅ H_{dimU}(plaqueU x r | u₂)` along any
compact connected subset `K ⊆ plaqueU x r` containing both `u₁` and `u₂`. -/
def ToralLocalBracket.plaqueCompareIso (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.rMax)
    {K : Set (D.plaqueU x r)} (hKc : IsCompact K) (hKconn : _root_.IsConnected K)
    {u₁ u₂ : D.plaqueU x r} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K) :
    localHomology (ModuleCat.of ℚ ℚ) ({u₁} : Set (D.plaqueU x r)) D.dimU ≅
      localHomology (ModuleCat.of ℚ ℚ) ({u₂} : Set (D.plaqueU x r)) D.dimU :=
  have := D.isIso_localHomologyRestriction_plaqueU x hr0 hr hKc hKconn hu₁
  have := D.isIso_localHomologyRestriction_plaqueU x hr0 hr hKc hKconn hu₂
  (asIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu₁) D.dimU)).symm ≪≫
    asIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu₂) D.dimU)

/-- Explicit formula for `plaqueCompareIso` in terms of `asIso` of restriction morphisms. -/
lemma ToralLocalBracket.plaqueCompareIso_def (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.rMax)
    {K : Set (D.plaqueU x r)} (hKc : IsCompact K) (hKconn : _root_.IsConnected K)
    {u₁ u₂ : D.plaqueU x r} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    [IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu₁) D.dimU)]
    [IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu₂) D.dimU)] :
    D.plaqueCompareIso x hr0 hr hKc hKconn hu₁ hu₂ =
      (asIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hu₁) D.dimU)).symm ≪≫
        asIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hu₂) D.dimU) :=
  rfl

/-- Independence of `plaqueCompareIso` from the choice of compact connected set `K` containing
`u₁` and `u₂`. -/
lemma ToralLocalBracket.plaqueCompareIso_eq (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.rMax)
    {K₁ K₂ : Set (D.plaqueU x r)}
    (hK₁c : IsCompact K₁) (hK₁conn : _root_.IsConnected K₁)
    (hK₂c : IsCompact K₂) (hK₂conn : _root_.IsConnected K₂)
    {u₁ u₂ : D.plaqueU x r}
    (h11 : u₁ ∈ K₁) (h12 : u₂ ∈ K₁) (h21 : u₁ ∈ K₂) (h22 : u₂ ∈ K₂) :
    D.plaqueCompareIso x hr0 hr hK₁c hK₁conn h11 h12 =
      D.plaqueCompareIso x hr0 hr hK₂c hK₂conn h21 h22 := by
  have hsub : ∀ {S T : Set (D.plaqueU x r)} (hST : S ⊆ T)
      (hSc : IsCompact S) (hSconn : _root_.IsConnected S)
      (hTc : IsCompact T) (hTconn : _root_.IsConnected T)
      (hS1 : u₁ ∈ S) (hS2 : u₂ ∈ S),
      D.plaqueCompareIso x hr0 hr hSc hSconn hS1 hS2 =
        D.plaqueCompareIso x hr0 hr hTc hTconn (hST hS1) (hST hS2) := by
    intro S T hST hSc hSconn hTc hTconn hS1 hS2
    have := D.isIso_localHomologyRestriction_plaqueU x hr0 hr hSc hSconn hS1
    have := D.isIso_localHomologyRestriction_plaqueU x hr0 hr hSc hSconn hS2
    have := D.isIso_localHomologyRestriction_plaqueU x hr0 hr hTc hTconn (hST hS1)
    have := D.isIso_localHomologyRestriction_plaqueU x hr0 hr hTc hTconn (hST hS2)
    ext : 1
    dsimp only [ToralLocalBracket.plaqueCompareIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      asIso_inv]
    have hfac1 := localHomologyRestriction_comp (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hS1) hST D.dimU
    have hfac2 := localHomologyRestriction_comp (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hS2) hST D.dimU
    have : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ) hST D.dimU) :=
      IsIso.of_isIso_fac_right hfac1
    have hinv :
        inv (localHomologyRestriction (ModuleCat.of ℚ ℚ)
            (Set.singleton_subset_iff.2 (hST hS1)) D.dimU) =
          inv (localHomologyRestriction (ModuleCat.of ℚ ℚ)
              (Set.singleton_subset_iff.2 hS1) D.dimU) ≫
            inv (localHomologyRestriction (ModuleCat.of ℚ ℚ) hST D.dimU) := by
      rw [← cancel_epi (localHomologyRestriction (ModuleCat.of ℚ ℚ)
        (Set.singleton_subset_iff.2 (hST hS1)) D.dimU)]
      rw [IsIso.hom_inv_id, ← hfac1, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id]
    rw [hinv, Category.assoc, ← hfac2, IsIso.inv_hom_id_assoc]
  have hUc : IsCompact (K₁ ∪ K₂) := hK₁c.union hK₂c
  have hUconn : _root_.IsConnected (K₁ ∪ K₂) := hK₁conn.union ⟨u₁, h11, h21⟩ hK₂conn
  exact (hsub Set.subset_union_left hK₁c hK₁conn hUc hUconn h11 h12).trans
    (hsub Set.subset_union_right hK₂c hK₂conn hUc hUconn h21 h22).symm

/-- Canonical local transport isomorphism `localTransport hxy : D.uFiber x ≅ D.uFiber y` for any
pair `x, y : ℝ^n` with `dist x y ≤ D.r₀`. -/
def ToralLocalBracket.localTransport (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀) :
    D.uFiber x ≅ D.uFiber y :=
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall x D.r₀
  let φ : EuclideanSpace ℝ (Fin n) → D.plaqueU x D.rHol := fun w ↦
    if h : dist w x ≤ 2 * D.r₀ then D.projPlaqueU x w h
    else ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩
  have hφ_res : Continuous (B.domRestrict φ) := by
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘ B.domRestrict φ) = fun w : B ↦ D.br w.1 x := by
      funext w
      have hw : dist w.1 x ≤ 2 * D.r₀ :=
        (mem_closedBall.mp w.2).trans (by linarith [D.hr₀_pos])
      change (if h : dist w.1 x ≤ 2 * D.r₀ then D.projPlaqueU x w.1 h
        else ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩).1 = D.br w.1 x
      rw [dite_eq_left hw]; rfl
    rw [hval]
    exact (D.continuousOn_projPlaqueU x).comp_continuous continuous_subtype_val fun w ↦
      (mem_closedBall.mp w.2).trans (by linarith [D.hr₀_pos])
  have hφ_contOn : ContinuousOn φ B := continuousOn_iff_continuous_domRestrict.mpr hφ_res
  let K : Set (D.plaqueU x D.rHol) := φ '' B
  have hB_c : IsCompact B := isCompact_closedBall x D.r₀
  have hB_conn : _root_.IsConnected B :=
    (convex_closedBall x D.r₀).isConnected ⟨x, mem_closedBall_self D.hr₀_pos.le⟩
  have hKc : IsCompact K := hB_c.image_of_continuousOn hφ_contOn
  have hKconn : _root_.IsConnected K := hB_conn.image φ hφ_contOn
  let ux : D.plaqueU x D.rHol := ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩
  let uy : D.plaqueU x D.rHol := D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])
  have hux : ux ∈ K := ⟨x, mem_closedBall_self D.hr₀_pos.le, by
    have h0 : dist x x ≤ 2 * D.r₀ := by rw [dist_self]; linarith [D.hr₀_pos]
    simp only [φ, h0, ↓reduceDIte]
    exact Subtype.ext (D.br_self x)⟩
  have huy : uy ∈ K := ⟨y, by rw [mem_closedBall, dist_comm]; exact hxy, by
    have h0 : dist y x ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hxy, D.hr₀_pos]
    simp only [φ, h0, ↓reduceDIte]
    rfl⟩
  have hhol_uy : D.holU hxy uy = ⟨y, D.mem_plaqueU_self y D.hrMax_pos⟩ := by
    apply Subtype.ext
    have hyx0 : dist y x < D.δ₀ := by rw [dist_comm]; linarith [hxy, D.hr₀_lt_δ₀]
    have hbyy : dist (D.br y x) y < D.δ₀ := by
      have h1 := (D.hr₀_br y x (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])).1
      linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    exact (D.br_left_absorb hyx0 (by simpa using D.hδ₀_pos) hbyy).trans (D.br_self y)
  (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
    (D.isOpenEmbedding_plaqueUIncl x (D.hrHol_le.trans (by linarith [D.hrMax_pos])))
      ux D.dimU).symm ≪≫
    D.plaqueCompareIso x D.hrHol_pos (D.hrHol_le.trans (by linarith [D.hrMax_pos]))
      hKc hKconn hux huy ≪≫
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D.isOpenEmbedding_holU hxy) uy D.dimU ≪≫
    localHomologySetEqIso (by rw [hhol_uy]) D.dimU

/-- Alternative formula for `localTransport hxy` using ANY compact connected subset
`K ⊆ plaqueU x rHol` containing `x` and `[y, x]`. -/
lemma ToralLocalBracket.localTransport_eq_of_isCompact_isConnected (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀)
    {K : Set (D.plaqueU x D.rHol)} (hKc : IsCompact K) (hKconn : _root_.IsConnected K)
    (hux : (⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩ : D.plaqueU x D.rHol) ∈ K)
    (huy : D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos]) ∈ K) :
    D.localTransport hxy =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl x (D.hrHol_le.trans (by linarith [D.hrMax_pos])))
        ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩ D.dimU).symm ≪≫
      D.plaqueCompareIso x D.hrHol_pos (D.hrHol_le.trans (by linarith [D.hrMax_pos]))
        hKc hKconn hux huy ≪≫
      localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) (D.isOpenEmbedding_holU hxy)
        (D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])) D.dimU ≪≫
      localHomologySetEqIso (by
        have hhol_uy : D.holU hxy
            (D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])) =
            ⟨y, D.mem_plaqueU_self y D.hrMax_pos⟩ := by
          apply Subtype.ext
          have hyx0 : dist y x < D.δ₀ := by rw [dist_comm]; linarith [hxy, D.hr₀_lt_δ₀]
          have hbyy : dist (D.br y x) y < D.δ₀ := by
            have h1 := (D.hr₀_br y x (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])).1
            linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
          exact (D.br_left_absorb hyx0 (by simpa using D.hδ₀_pos) hbyy).trans (D.br_self y)
        rw [hhol_uy]) D.dimU := by
  dsimp only [ToralLocalBracket.localTransport]
  exact congrArg (_ ≪≫ · ≪≫ _ ≪≫ _)
    (D.plaqueCompareIso_eq x D.hrHol_pos (D.hrHol_le.trans (by linarith [D.hrMax_pos]))
      _ _ hKc hKconn _ _ hux huy)

private lemma ToralLocalBracket.localTransport_trans_end (D : ToralLocalBracket f fLift A)
    {x y z : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀)
    (hyz : dist y z ≤ D.r₀) (hxz : dist x z ≤ D.r₀)
    (hinc_le : D.rHol ≤ D.rMax)
    {uxz : D.plaqueU x D.rHol} {uyz : D.plaqueU y D.rHol}
    (hhol_uxz : D.holU hxy uxz = D.plaqueUIncl y hinc_le uyz) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom ≫
      (localHomologySetEqIso (by rw [hhol_uxz]) D.dimU).hom ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom =
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_holU hxz) uxz D.dimU).hom ≫
      (localHomologySetEqIso (by
        have h : D.holU hxz uxz = D.holU hyz uyz := by
          apply Subtype.ext
          have huy0 : dist uxz.1 y < D.δ₀ := by
            have := dist_triangle uxz.1 x y
            linarith [uxz.2.1, hxy, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
          have huz0 : dist uxz.1 z < D.δ₀ := by
            have := dist_triangle uxz.1 x z
            linarith [uxz.2.1, hxz, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
          have hval : D.br uxz.1 y = uyz.1 :=
            congrArg (Subtype.val : D.plaqueU y D.rMax → _) hhol_uxz
          have hbyz0 : dist (D.br uxz.1 y) z < D.δ₀ := by
            rw [hval]
            have := dist_triangle uyz.1 y z
            linarith [uyz.2.1, hyz, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
          exact (D.br_left_absorb huy0 huz0 hbyz0).symm.trans (by rw [hval]; rfl)
        rw [h]) D.dimU).hom := by
  let U : Set (D.plaqueU x D.rHol) := {u | dist (D.holU hxy u).1 y < D.rHol}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_subtype_val.comp (D.isOpenEmbedding_holU hxy).continuous).dist
      continuous_const) continuous_const
  have huxz_U : uxz ∈ U := by
    change dist (D.holU hxy uxz).1 y < D.rHol
    rw [hhol_uxz]
    exact uyz.2.1
  let iU : U → D.plaqueU x D.rHol := Subtype.val
  have hiU : IsOpenEmbedding iU := hU_open.isOpenEmbedding_subtypeVal
  let gU : U → D.plaqueU y D.rHol := fun u ↦ ⟨(D.holU hxy u.1).1, u.2, (D.holU hxy u.1).2.2⟩
  have hgU_comp : D.plaqueUIncl y hinc_le ∘ gU = D.holU hxy ∘ iU := rfl
  have hgU : IsOpenEmbedding gU :=
    (IsOpenEmbedding.of_comp_iff gU (D.isOpenEmbedding_plaqueUIncl y hinc_le)).mp
      (by rw [hgU_comp]; exact (D.isOpenEmbedding_holU hxy).comp hiU)
  have hcomp_xz : D.holU hyz ∘ gU = D.holU hxz ∘ iU := by
    funext u
    apply Subtype.ext
    have huy0 : dist u.1.1 y < D.δ₀ := by
      have := dist_triangle u.1.1 x y
      linarith [u.1.2.1, hxy, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    have huz0 : dist u.1.1 z < D.δ₀ := by
      have := dist_triangle u.1.1 x z
      linarith [u.1.2.1, hxz, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    have hbyz0 : dist (D.br u.1.1 y) z < D.δ₀ := by
      have hu2 : dist (D.br u.1.1 y) y < D.rHol := u.2
      have := dist_triangle (D.br u.1.1 y) y z
      linarith [hu2, hyz, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    exact D.br_left_absorb huy0 huz0 hbyz0
  let u0 : U := ⟨uxz, huxz_U⟩
  have hgu0 : gU u0 = uyz :=
    Subtype.ext (congrArg (Subtype.val : D.plaqueU y D.rMax → _) hhol_uxz)
  have h1 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ) hiU
    (D.isOpenEmbedding_holU hxy) u0 D.dimU
  have h2 := localHomologyIsoOfIsOpenEmbedding_trans (ModuleCat.of ℚ ℚ) hgU
    (D.isOpenEmbedding_plaqueUIncl y hinc_le) u0 D.dimU
  have heq12 :
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hiU u0 D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgU u0 D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) (gU u0) D.dimU).hom := by
    have h1' := congrArg Iso.hom h1
    have h2' := congrArg Iso.hom h2
    simp only [Iso.trans_hom] at h1' h2'
    exact h1'.trans h2'.symm
  have heq34 :
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgU u0 D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) (gU u0) D.dimU).hom =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hiU u0 D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxz) uxz D.dimU).hom ≫
        (localHomologySetEqIso (by
          have := congrFun hcomp_xz u0
          exact congrArg (fun p ↦ ({p} : Set _)) this.symm) D.dimU).hom := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction, localHomologyMap_comp]
    have hc : (⟨D.holU hyz, (D.isOpenEmbedding_holU hyz).continuous⟩ :
          C(D.plaqueU y D.rHol, D.plaqueU z D.rMax)).comp
          ⟨gU, hgU.continuous⟩ =
        (⟨D.holU hxz, (D.isOpenEmbedding_holU hxz).continuous⟩ :
          C(D.plaqueU x D.rHol, D.plaqueU z D.rMax)).comp
          ⟨iU, hiU.continuous⟩ :=
      ContinuousMap.ext (congrFun hcomp_xz)
    exact localHomologyMap_congr (ModuleCat.of ℚ ℚ) hc _ D.dimU
  have hinc_tr := localHomologySetEqIso_comp_openEmbedding_inv
    (D.isOpenEmbedding_plaqueUIncl y hinc_le) hgu0 D.dimU
  have hhol_tr := localHomologySetEqIso_comp_openEmbedding_hom
    (D.isOpenEmbedding_holU hyz) hgu0 D.dimU
  rw [← cancel_epi (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hiU u0 D.dimU).hom]
  calc (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hiU u0 D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxz]) D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom
      = ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hiU u0 D.dimU).hom ≫
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
            (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom) ≫
        ((localHomologySetEqIso (by rw [hhol_uxz]) D.dimU).hom ≫
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
            (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv) ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom := by simp only [Category.assoc]
    _ = ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgU u0 D.dimU).hom ≫
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
            (D.isOpenEmbedding_plaqueUIncl y hinc_le) (gU u0) D.dimU).hom) ≫
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
            (D.isOpenEmbedding_plaqueUIncl y hinc_le) (gU u0) D.dimU).inv ≫
          (localHomologySetEqIso (show ({gU u0} : Set _) = {uyz} by rw [hgu0]) D.dimU).hom) ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom :=
        congrArg₂ (· ≫ ·) heq12 (congrArg (· ≫ _) hinc_tr)
    _ = (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgU u0 D.dimU).hom ≫
        ((localHomologySetEqIso (show ({gU u0} : Set _) = {uyz} by rw [hgu0]) D.dimU).hom ≫
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
            (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ) hgU u0 D.dimU).hom ≫
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
            (D.isOpenEmbedding_holU hyz) (gU u0) D.dimU).hom) ≫
        (localHomologySetEqIso (show ({D.holU hyz (gU u0)} : Set _) = {D.holU hyz uyz} by
          rw [hgu0]) D.dimU).hom := by rw [hhol_tr, Category.assoc]
    _ = _ := by
        rw [heq34]
        simp only [Category.assoc, localHomologySetEqIso_hom, localHomologyRestriction_comp]

private lemma ToralLocalBracket.localTransport_trans_mid (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀)
    (hinc_le : D.rHol ≤ D.rMax)
    {Kx : Set (D.plaqueU x D.rHol)} {Ky : Set (D.plaqueU y D.rHol)}
    (hKxc : IsCompact Kx) (hKxconn : _root_.IsConnected Kx)
    (hKyc : IsCompact Ky) (hKyconn : _root_.IsConnected Ky)
    {uxy uxz : D.plaqueU x D.rHol} {uy uyz : D.plaqueU y D.rHol}
    (huxy : uxy ∈ Kx) (huxz : uxz ∈ Kx) (huy : uy ∈ Ky) (huyz : uyz ∈ Ky)
    (hhol_img : D.holU hxy '' Kx = D.plaqueUIncl y hinc_le '' Ky)
    (hhol_uxy : D.holU hxy uxy = D.plaqueUIncl y hinc_le uy)
    (hhol_uxz : D.holU hxy uxz = D.plaqueUIncl y hinc_le uyz) :
    localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxy) D.dimU ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_holU hxy) uxy D.dimU).hom ≫
      (localHomologySetEqIso (by rw [hhol_uxy]) D.dimU).hom ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
      (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom =
    localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxz) D.dimU ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom ≫
      (localHomologySetEqIso (by rw [hhol_uxz]) D.dimU).hom ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv := by
  let jHol : C(D.plaqueU x D.rHol, D.plaqueU y D.rMax) :=
    ⟨D.holU hxy, (D.isOpenEmbedding_holU hxy).continuous⟩
  let jInc : C(D.plaqueU y D.rHol, D.plaqueU y D.rMax) :=
    ⟨D.plaqueUIncl y hinc_le, (D.isOpenEmbedding_plaqueUIncl y hinc_le).continuous⟩
  let KyMax : Set (D.plaqueU y D.rMax) := jInc '' Ky
  have hpre_hol : jHol ⁻¹' KyMax = Kx := by
    have h1 : KyMax = jHol '' Kx := hhol_img.symm
    rw [h1]
    exact (D.isOpenEmbedding_holU hxy).injective.preimage_image Kx
  have hpre_inc : jInc ⁻¹' KyMax = Ky :=
    (D.isOpenEmbedding_plaqueUIncl y hinc_le).injective.preimage_image Ky
  have hKyMax_c : IsCompact KyMax := hKyc.image jInc.continuous
  have hiso_jHol_K : IsIso (localHomologyMap (ModuleCat.of ℚ ℚ) jHol hpre_hol.subset D.dimU) :=
    isIso_localHomologyMap (ModuleCat.of ℚ ℚ) jHol (D.isOpenEmbedding_holU hxy)
      hpre_hol hKyMax_c.isClosed (by
        rw [show KyMax = jHol '' Kx from hhol_img.symm]
        exact Set.image_subset_range _ _) D.dimU
  have hiso_jInc_K : IsIso (localHomologyMap (ModuleCat.of ℚ ℚ) jInc hpre_inc.subset D.dimU) :=
    isIso_localHomologyMap (ModuleCat.of ℚ ℚ) jInc (D.isOpenEmbedding_plaqueUIncl y hinc_le)
      hpre_inc hKyMax_c.isClosed (Set.image_subset_range _ _) D.dimU
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos hinc_le hKxc hKxconn huxy
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos hinc_le hKxc hKxconn huxz
  have := D.isIso_localHomologyRestriction_plaqueU y D.hrHol_pos hinc_le hKyc hKyconn huy
  have := D.isIso_localHomologyRestriction_plaqueU y D.hrHol_pos hinc_le hKyc hKyconn huyz
  have hjuy : jInc uy ∈ KyMax := ⟨uy, huy, rfl⟩
  have hjuyz : jInc uyz ∈ KyMax := ⟨uyz, huyz, rfl⟩
  have hsq1 :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxy D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxy]; rfl) D.dimU).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) jHol hpre_hol.subset D.dimU ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hjuy) D.dimU := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hsq2 :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxz) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxz]; rfl) D.dimU).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) jHol hpre_hol.subset D.dimU ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hjuyz) D.dimU := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom, localHomologySetEqIso_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hsq3 :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) jInc hpre_inc.subset D.dimU ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hjuy) D.dimU := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hsq4 :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huyz) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) jInc hpre_inc.subset D.dimU ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hjuyz) D.dimU := by
    simp only [localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
    rfl
  have hL :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxy D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxy]) D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
        (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom =
      localHomologyMap (ModuleCat.of ℚ ℚ) jHol hpre_hol.subset D.dimU ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hjuy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
        (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom := by
    have h1 := congrArg (· ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
      (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom) hsq1
    simpa only [Category.assoc] using h1
  have hR :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxz) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxz]) D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv =
      localHomologyMap (ModuleCat.of ℚ ℚ) jHol hpre_hol.subset D.dimU ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.singleton_subset_iff.2 hjuyz) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv := by
    have h2 := congrArg (· ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv) hsq2
    simpa only [Category.assoc] using h2
  rw [hL, hR]
  congr 1
  rw [← cancel_epi (localHomologyMap (ModuleCat.of ℚ ℚ) jInc hpre_inc.subset D.dimU),
    ← Category.assoc, ← hsq3, Category.assoc, Iso.hom_inv_id_assoc]
  dsimp only [ToralLocalBracket.plaqueCompareIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    asIso_inv]
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← hsq4, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **Triangle identity for local transport**: whenever `x, y, z` are pairwise within `D.r₀`,
`localTransport hxy ≪≫ localTransport hyz = localTransport hxz`. -/
theorem ToralLocalBracket.localTransport_trans (D : ToralLocalBracket f fLift A)
    {x y z : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀)
    (hyz : dist y z ≤ D.r₀) (hxz : dist x z ≤ D.r₀) :
    D.localTransport hxy ≪≫ D.localTransport hyz = D.localTransport hxz := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall y D.r₀
  have hB_c : IsCompact B := isCompact_closedBall y D.r₀
  have hB_conn : _root_.IsConnected B :=
    (convex_closedBall y D.r₀).isConnected ⟨y, mem_closedBall_self D.hr₀_pos.le⟩
  have hBx : ∀ w ∈ B, dist w x ≤ 2 * D.r₀ := fun w hw ↦ by
    have := dist_triangle w y x; rw [dist_comm y x] at this
    linarith [mem_closedBall.mp hw, hxy]
  let φx : EuclideanSpace ℝ (Fin n) → D.plaqueU x D.rHol := fun w ↦
    if h : dist w x ≤ 2 * D.r₀ then D.projPlaqueU x w h
    else ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩
  let φy : EuclideanSpace ℝ (Fin n) → D.plaqueU y D.rHol := fun w ↦
    if h : dist w y ≤ 2 * D.r₀ then D.projPlaqueU y w h
    else ⟨y, D.mem_plaqueU_self y D.hrHol_pos⟩
  have hφx_res : Continuous (B.domRestrict φx) := by
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘ B.domRestrict φx) = fun w : B ↦ D.br w.1 x := by
      funext w
      change (if h : dist w.1 x ≤ 2 * D.r₀ then D.projPlaqueU x w.1 h
        else ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩).1 = D.br w.1 x
      rw [dite_eq_left (hBx w.1 w.2)]; rfl
    rw [hval]
    exact (D.continuousOn_projPlaqueU x).comp_continuous continuous_subtype_val
      fun w ↦ hBx w.1 w.2
  have hφy_res : Continuous (B.domRestrict φy) := by
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘ B.domRestrict φy) = fun w : B ↦ D.br w.1 y := by
      funext w
      have hw : dist w.1 y ≤ 2 * D.r₀ :=
        (mem_closedBall.mp w.2).trans (by linarith [D.hr₀_pos])
      change (if h : dist w.1 y ≤ 2 * D.r₀ then D.projPlaqueU y w.1 h
        else ⟨y, D.mem_plaqueU_self y D.hrHol_pos⟩).1 = D.br w.1 y
      rw [dite_eq_left hw]; rfl
    rw [hval]
    exact (D.continuousOn_projPlaqueU y).comp_continuous continuous_subtype_val fun w ↦
      (mem_closedBall.mp w.2).trans (by linarith [D.hr₀_pos])
  have hφx_contOn : ContinuousOn φx B := continuousOn_iff_continuous_domRestrict.mpr hφx_res
  have hφy_contOn : ContinuousOn φy B := continuousOn_iff_continuous_domRestrict.mpr hφy_res
  let Kx : Set (D.plaqueU x D.rHol) := φx '' B
  let Ky : Set (D.plaqueU y D.rHol) := φy '' B
  have hKxc : IsCompact Kx := hB_c.image_of_continuousOn hφx_contOn
  have hKxconn : _root_.IsConnected Kx := hB_conn.image φx hφx_contOn
  have hKyc : IsCompact Ky := hB_c.image_of_continuousOn hφy_contOn
  have hKyconn : _root_.IsConnected Ky := hB_conn.image φy hφy_contOn
  let ux : D.plaqueU x D.rHol := ⟨x, D.mem_plaqueU_self x D.hrHol_pos⟩
  let uxy : D.plaqueU x D.rHol := D.projPlaqueU x y (by rw [dist_comm]; linarith [hxy, D.hr₀_pos])
  let uxz : D.plaqueU x D.rHol := D.projPlaqueU x z (by rw [dist_comm]; linarith [hxz, D.hr₀_pos])
  let uy : D.plaqueU y D.rHol := ⟨y, D.mem_plaqueU_self y D.hrHol_pos⟩
  let uyz : D.plaqueU y D.rHol := D.projPlaqueU y z (by rw [dist_comm]; linarith [hyz, D.hr₀_pos])
  have hux : ux ∈ Kx := ⟨x, mem_closedBall.mpr hxy, by
    have h0 : dist x x ≤ 2 * D.r₀ := by rw [dist_self]; linarith [D.hr₀_pos]
    simp only [φx, h0, ↓reduceDIte]
    exact Subtype.ext (D.br_self x)⟩
  have huxy : uxy ∈ Kx := ⟨y, mem_closedBall_self D.hr₀_pos.le, by
    have h0 : dist y x ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hxy, D.hr₀_pos]
    simp only [φx, h0, ↓reduceDIte]; rfl⟩
  have huxz : uxz ∈ Kx := ⟨z, by rw [mem_closedBall, dist_comm]; exact hyz, by
    have h0 : dist z x ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hxz, D.hr₀_pos]
    simp only [φx, h0, ↓reduceDIte]; rfl⟩
  have huy : uy ∈ Ky := ⟨y, mem_closedBall_self D.hr₀_pos.le, by
    have h0 : dist y y ≤ 2 * D.r₀ := by rw [dist_self]; linarith [D.hr₀_pos]
    simp only [φy, h0, ↓reduceDIte]
    exact Subtype.ext (D.br_self y)⟩
  have huyz : uyz ∈ Ky := ⟨z, by rw [mem_closedBall, dist_comm]; exact hyz, by
    have h0 : dist z y ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hyz, D.hr₀_pos]
    simp only [φy, h0, ↓reduceDIte]; rfl⟩
  have hinc_le : D.rHol ≤ D.rMax := D.hrHol_le.trans (by linarith [D.hrMax_pos])
  have hhol_φ : ∀ w ∈ B, D.holU hxy (φx w) = D.plaqueUIncl y hinc_le (φy w) :=
    fun w hw ↦ by
      have hwx : dist w x ≤ 2 * D.r₀ := hBx w hw
      have hwy : dist w y ≤ 2 * D.r₀ := (mem_closedBall.mp hw).trans (by linarith [D.hr₀_pos])
      simp only [φx, φy, hwx, hwy, ↓reduceDIte]
      apply Subtype.ext
      have hwx0 : dist w x < D.δ₀ := by
        linarith [hwx, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
      have hwy0 : dist w y < D.δ₀ := by linarith [mem_closedBall.mp hw, D.hr₀_lt_δ₀]
      have hbwxy : dist (D.br w x) y < D.δ₀ := by
        have h1 := (D.hr₀_br w x hwx).2
        have := dist_triangle (D.br w x) x y
        linarith [h1, hxy, D.hr₀_le, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
      exact D.br_left_absorb hwx0 hwy0 hbwxy
  have hhol_uxy : D.holU hxy uxy = D.plaqueUIncl y hinc_le uy := by
    have h1 := hhol_φ y (mem_closedBall_self D.hr₀_pos.le)
    have hwx : dist y x ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hxy, D.hr₀_pos]
    have hwy : dist y y ≤ 2 * D.r₀ := by rw [dist_self]; linarith [D.hr₀_pos]
    simp only [φx, φy, hwx, hwy, ↓reduceDIte] at h1
    apply Subtype.ext
    simpa [uxy, uy, ToralLocalBracket.projPlaqueU, D.br_self] using congrArg Subtype.val h1
  have hhol_uxz : D.holU hxy uxz = D.plaqueUIncl y hinc_le uyz := by
    have h1 := hhol_φ z (by rw [mem_closedBall, dist_comm]; exact hyz)
    have hwx : dist z x ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hxz, D.hr₀_pos]
    have hwy : dist z y ≤ 2 * D.r₀ := by rw [dist_comm]; linarith [hyz, D.hr₀_pos]
    simp only [φx, φy, hwx, hwy, ↓reduceDIte] at h1
    exact h1
  have hhol_img : D.holU hxy '' Kx = D.plaqueUIncl y hinc_le '' Ky := by
    ext u
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨φy w, ⟨w, hw, rfl⟩, (hhol_φ w hw).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨φx w, ⟨w, hw, rfl⟩, hhol_φ w hw⟩
  have hmid := D.localTransport_trans_mid hxy hinc_le hKxc hKxconn hKyc hKyconn
    huxy huxz huy huyz hhol_img hhol_uxy hhol_uxz
  have hend := D.localTransport_trans_end hxy hyz hxz hinc_le hhol_uxz
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos hinc_le hKxc hKxconn hux
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos hinc_le hKxc hKxconn huxy
  have := D.isIso_localHomologyRestriction_plaqueU x D.hrHol_pos hinc_le hKxc hKxconn huxz
  have hhol_uyz : D.holU hyz uyz = ⟨z, D.mem_plaqueU_self z D.hrMax_pos⟩ := by
    apply Subtype.ext
    have hzy0 : dist z y < D.δ₀ := by rw [dist_comm]; linarith [hyz, D.hr₀_lt_δ₀]
    have hbyz : dist (D.br z y) z < D.δ₀ := by
      have h1 := (D.hr₀_br z y (by rw [dist_comm]; linarith [hyz, D.hr₀_pos])).1
      linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
    exact (D.br_left_absorb hzy0 (by simpa using D.hδ₀_pos) hbyz).trans (D.br_self z)
  have hmid' := congrArg (· ≫
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom ≫
    (localHomologySetEqIso (by rw [hhol_uyz]) D.dimU).hom) hmid
  simp only [Category.assoc] at hmid'
  have hcore :
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxy D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxy]) D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
        (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uyz]) D.dimU).hom =
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxz) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxz) uxz D.dimU).hom ≫
        (localHomologySetEqIso (by
          have hhol_uxz' : D.holU hxz uxz = ⟨z, D.mem_plaqueU_self z D.hrMax_pos⟩ := by
            apply Subtype.ext
            have hzx0 : dist z x < D.δ₀ := by rw [dist_comm]; linarith [hxz, D.hr₀_lt_δ₀]
            have hbxz : dist (D.br z x) z < D.δ₀ := by
              have h1 := (D.hr₀_br z x (by rw [dist_comm]; linarith [hxz, D.hr₀_pos])).1
              linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
            exact (D.br_left_absorb hzx0 (by simpa using D.hδ₀_pos) hbxz).trans (D.br_self z)
          rw [hhol_uxz']) D.dimU).hom := by
    calc _ = _ := hmid'
      _ = localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxz) D.dimU ≫
            ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
                (D.isOpenEmbedding_holU hxy) uxz D.dimU).hom ≫
              (localHomologySetEqIso (by rw [hhol_uxz]) D.dimU).hom ≫
              (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
                (D.isOpenEmbedding_plaqueUIncl y hinc_le) uyz D.dimU).inv ≫
              (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
                (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom) ≫
            (localHomologySetEqIso (by rw [hhol_uyz]) D.dimU).hom := by simp only [Category.assoc]
      _ = _ := by
          rw [hend]
          simp only [Category.assoc, localHomologySetEqIso_hom, localHomologyRestriction_comp]
  have hwrap := congrArg (fun m ↦
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D.isOpenEmbedding_plaqueUIncl x hinc_le) ux D.dimU).inv ≫
    inv (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hux) D.dimU) ≫
    m) hcore
  have hassoc :
      (((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl x hinc_le) ux D.dimU).inv ≫
        inv (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hux) D.dimU) ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxy D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxy]) D.dimU).hom) ≫
      ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
        (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uyz]) D.dimU).hom)) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl x hinc_le) ux D.dimU).inv ≫
        inv (localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hux) D.dimU) ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 huxy) D.dimU ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hxy) uxy D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uxy]) D.dimU).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_plaqueUIncl y hinc_le) uy D.dimU).inv ≫
        (D.plaqueCompareIso y D.hrHol_pos hinc_le hKyc hKyconn huy huyz).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uyz D.dimU).hom ≫
        (localHomologySetEqIso (by rw [hhol_uyz]) D.dimU).hom := by
    simp only [Category.assoc]
  ext : 1
  simp only [Iso.trans_hom]
  rw [D.localTransport_eq_of_isCompact_isConnected hxy hKxc hKxconn hux huxy,
    D.localTransport_eq_of_isCompact_isConnected hyz hKyc hKyconn huy huyz,
    D.localTransport_eq_of_isCompact_isConnected hxz hKxc hKxconn hux huxz,
    D.plaqueCompareIso_def x D.hrHol_pos hinc_le hKxc hKxconn hux huxy,
    D.plaqueCompareIso_def x D.hrHol_pos hinc_le hKxc hKxconn hux huxz]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  exact hassoc.trans hwrap

@[simp]
lemma ToralLocalBracket.localTransport_self (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) (hxx : dist x x ≤ D.r₀) :
    D.localTransport hxx = Iso.refl (D.uFiber x) := by
  have h := D.localTransport_trans hxx hxx hxx
  ext : 1
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.refl_hom] at h' ⊢
  exact (cancel_epi (D.localTransport hxx).hom).mp (h'.trans (Category.comp_id _).symm)

lemma ToralLocalBracket.localTransport_symm (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀) (hyx : dist y x ≤ D.r₀) :
    D.localTransport hyx = (D.localTransport hxy).symm := by
  have h := D.localTransport_trans hxy hyx (by simpa using D.hr₀_pos.le)
  rw [D.localTransport_self] at h
  ext : 1
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom] at h' ⊢
  exact (cancel_epi (D.localTransport hxy).hom).mp (h'.trans (Iso.hom_inv_id _).symm)

/-- Transport along a discrete chain `p 0, p 1, ..., p m` with step size `≤ D.r₀`. -/
def ToralLocalBracket.chainTransport (D : ToralLocalBracket f fLift A)
    (p : ℕ → EuclideanSpace ℝ (Fin n)) :
    (m : ℕ) → (∀ k < m, dist (p k) (p (k + 1)) ≤ D.r₀) → (D.uFiber (p 0) ≅ D.uFiber (p m))
  | 0, _ => Iso.refl _
  | m + 1, h =>
      D.chainTransport p m (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) ≪≫
        D.localTransport (h m (Nat.lt_succ_self m))

/-- Congruence of `chainTransport` for two chains agreeing on `0, ..., m`. -/
lemma ToralLocalBracket.chainTransport_congr (D : ToralLocalBracket f fLift A)
    {p q : ℕ → EuclideanSpace ℝ (Fin n)} {m : ℕ} (heq : ∀ k ≤ m, p k = q k)
    (hp : ∀ k < m, dist (p k) (p (k + 1)) ≤ D.r₀)
    (hq : ∀ k < m, dist (q k) (q (k + 1)) ≤ D.r₀) :
    D.chainTransport p m hp ≪≫
        D.localTransport (by rw [heq m le_rfl, dist_self]; exact D.hr₀_pos.le) =
      D.localTransport (by rw [heq 0 (Nat.zero_le m), dist_self]; exact D.hr₀_pos.le) ≪≫
        D.chainTransport q m hq := by
  induction m with
  | zero => simp [ToralLocalBracket.chainTransport]
  | succ m ih =>
    have hih := ih (fun k hk ↦ heq k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hq k (Nat.lt_succ_of_lt hk))
    have hpm : p m = q m := heq m (Nat.le_succ m)
    have hpm1 : p (m + 1) = q (m + 1) := heq (m + 1) le_rfl
    have hstep : D.localTransport (hp m (Nat.lt_succ_self m)) ≪≫
        D.localTransport (by rw [hpm1, dist_self]; exact D.hr₀_pos.le) =
      D.localTransport (by rw [hpm, dist_self]; exact D.hr₀_pos.le) ≪≫
        D.localTransport (hq m (Nat.lt_succ_self m)) := by
      have hdiag : dist (p m) (q (m + 1)) ≤ D.r₀ := by
        rw [← hpm1]; exact hp m (Nat.lt_succ_self m)
      rw [D.localTransport_trans _ _ hdiag, D.localTransport_trans _ _ hdiag]
    simp only [ToralLocalBracket.chainTransport]
    rw [Iso.trans_assoc, hstep, ← Iso.trans_assoc, hih, Iso.trans_assoc]

/-- Homotopy invariance of `chainTransport` between two chains staying within `D.r₀ / 2`. -/
lemma ToralLocalBracket.chainTransport_eq_of_close (D : ToralLocalBracket f fLift A)
    (p q : ℕ → EuclideanSpace ℝ (Fin n)) (m : ℕ)
    (hp : ∀ k < m, dist (p k) (p (k + 1)) ≤ D.r₀ / 2)
    (hq : ∀ k < m, dist (q k) (q (k + 1)) ≤ D.r₀ / 2)
    (hpq : ∀ k ≤ m, dist (p k) (q k) ≤ D.r₀ / 2) :
    D.chainTransport p m (fun k hk ↦ (hp k hk).trans (by linarith [D.hr₀_pos])) ≪≫
        D.localTransport ((hpq m le_rfl).trans (by linarith [D.hr₀_pos])) =
      D.localTransport ((hpq 0 (Nat.zero_le m)).trans (by linarith [D.hr₀_pos])) ≪≫
        D.chainTransport q m (fun k hk ↦ (hq k hk).trans (by linarith [D.hr₀_pos])) := by
  induction m with
  | zero => simp [ToralLocalBracket.chainTransport]
  | succ m ih =>
    have hdiag : dist (p m) (q (m + 1)) ≤ D.r₀ := by
      have := dist_triangle (p m) (q m) (q (m + 1))
      linarith [hpq m (Nat.le_succ m), hq m (Nat.lt_succ_self m)]
    have htri1 := D.localTransport_trans
      ((hp m (Nat.lt_succ_self m)).trans (by linarith [D.hr₀_pos]))
      ((hpq (m + 1) le_rfl).trans (by linarith [D.hr₀_pos])) hdiag
    have htri2 := D.localTransport_trans
      ((hpq m (Nat.le_succ m)).trans (by linarith [D.hr₀_pos]))
      ((hq m (Nat.lt_succ_self m)).trans (by linarith [D.hr₀_pos])) hdiag
    have hih := ih (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hq k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hpq k (Nat.le_succ_of_le hk))
    simp only [ToralLocalBracket.chainTransport]
    rw [Iso.trans_assoc, htri1, ← htri2, ← Iso.trans_assoc, hih, Iso.trans_assoc]

/-- Number of radial steps of length `≤ D.r₀ / 2` from `0` to `x`. -/
def ToralLocalBracket.radialSteps (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  Nat.ceil (‖x‖ / (D.r₀ / 2)) + 1

/-- Radial transport from `0` to `x` using `N` equal subdivisions (`N ≥ D.radialSteps x`). -/
def ToralLocalBracket.radialTransport (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) (N : ℕ) (hN : D.radialSteps x ≤ N) :
    D.uFiber 0 ≅ D.uFiber x :=
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) / (N : ℝ)) • x
  have hN_pos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast this
  have hstep : ∀ k < N, dist (p k) (p (k + 1)) ≤ D.r₀ := fun k _ ↦ by
    have h1 : p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • x := by
      simp only [p, ← sub_smul]; congr 1; push_cast; ring
    rw [dist_comm, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hceil : ‖x‖ / (D.r₀ / 2) ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (‖x‖ / (D.r₀ / 2)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hN
      exact (Nat.le_ceil _).trans h1
    have hr2 : 0 < D.r₀ / 2 := half_pos D.hr₀_pos
    have hle : ‖x‖ / (N : ℝ) ≤ D.r₀ / 2 := (div_le_iff₀ hN_pos).mpr
      (by have := (div_le_iff₀ hr2).mp hceil; linarith)
    have hle' : (1 : ℝ) / (N : ℝ) * ‖x‖ ≤ D.r₀ / 2 := by
      simpa [one_div, div_eq_inv_mul] using hle
    linarith [D.hr₀_pos]
  have hp0 : p 0 = 0 := by simp [p]
  have hpN : p N = x := by simp [p, div_self hN_pos.ne']
  (D.localTransport (by rw [hp0]; simp [D.hr₀_pos.le])) ≪≫ D.chainTransport p N hstep ≪≫
    (D.localTransport (by rw [hpN]; simp [D.hr₀_pos.le]))

/-- Global flat trivialization `globalTriv x : D.uFiber 0 ≅ D.uFiber x` of the unstable local
homology bundle over `ℝ^n`. -/
def ToralLocalBracket.globalTriv (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) : D.uFiber 0 ≅ D.uFiber x :=
  D.radialTransport x (D.radialSteps x) le_rfl

lemma ToralLocalBracket.radialTransport_eq (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {N : ℕ} (hN : D.radialSteps x ≤ N) :
    D.radialTransport x N hN = D.globalTriv x := by
  have hsucc : ∀ m (hm : D.radialSteps x ≤ m),
      D.radialTransport x m hm = D.radialTransport x (m + 1) (hm.trans (Nat.le_succ m)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by
      have : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
      exact_mod_cast this
    have hnorm_le : ‖x‖ / (m : ℝ) ≤ D.r₀ / 2 := by
      have hceil : ‖x‖ / (D.r₀ / 2) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hm)
      have hr2 : 0 < D.r₀ / 2 := half_pos D.hr₀_pos
      exact (div_le_iff₀ hm_pos).mpr (by have := (div_le_iff₀ hr2).mp hceil; linarith)
    let p0 : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) / (m : ℝ)) • x
    let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if k ≤ m then p0 k else x
    let q : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) • x
    have hp_step : ∀ k < m + 1, dist (p k) (p (k + 1)) ≤ D.r₀ / 2 := fun k _ ↦ by
      by_cases hkm : k < m
      · have h1 : k ≤ m := hkm.le
        have h2 : k + 1 ≤ m := hkm
        simp only [p, p0, h1, h2, ↓reduceIte]
        have hsub : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) • x - ((k : ℝ) / (m : ℝ)) • x =
            (1 / (m : ℝ)) • x := by rw [← sub_smul]; congr 1; push_cast; ring
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        simpa [one_div, div_eq_inv_mul] using hnorm_le
      · have hkm_eq : k = m := by omega
        subst hkm_eq
        simp only [p, p0, le_rfl, ↓reduceIte, Nat.not_succ_le_self, div_self hm_pos.ne', one_smul,
          dist_self]
        exact (half_pos D.hr₀_pos).le
    have hq_step : ∀ k < m + 1, dist (q k) (q (k + 1)) ≤ D.r₀ / 2 := fun k _ ↦ by
      have hsub : q (k + 1) - q k = (1 / ((m + 1 : ℕ) : ℝ)) • x := by
        simp only [q, ← sub_smul]; congr 1; push_cast; ring
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hle : ‖x‖ / ((m + 1 : ℕ) : ℝ) ≤ ‖x‖ / (m : ℝ) := by
        apply div_le_div_of_nonneg_left (norm_nonneg x) hm_pos
        exact_mod_cast Nat.le_succ m
      simpa [one_div, div_eq_inv_mul] using hle.trans hnorm_le
    have hpq : ∀ k ≤ m + 1, dist (p k) (q k) ≤ D.r₀ / 2 := fun k hk ↦ by
      by_cases hkm : k ≤ m
      · simp only [p, p0, q, hkm, ↓reduceIte]
        have hsub : ((k : ℝ) / (m : ℝ)) • x - ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) • x =
            ((k : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) • x := by
          rw [← sub_smul]; congr 1; push_cast; field_simp; ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hk_le : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
        have hfrac : (k : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]
          nlinarith
        calc (k : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) * ‖x‖
            ≤ (1 / (m : ℝ)) * ‖x‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg x)
          _ = ‖x‖ / (m : ℝ) := by ring
          _ ≤ D.r₀ / 2 := hnorm_le
      · have hkm_eq : k = m + 1 := by omega
        subst hkm_eq
        simp only [p, q, Nat.not_succ_le_self, ↓reduceIte,
          div_self (show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity), one_smul, dist_self]
        exact (half_pos D.hr₀_pos).le
    have hclose := D.chainTransport_eq_of_close p q (m + 1) hp_step hq_step hpq
    have hp_step_r0 : ∀ k < m + 1, dist (p k) (p (k + 1)) ≤ D.r₀ := fun k hk ↦
      (hp_step k hk).trans (by linarith [D.hr₀_pos])
    have hp0_step : ∀ k < m, dist (p0 k) (p0 (k + 1)) ≤ D.r₀ := fun k hk ↦ by
      have h1 := hp_step_r0 k (Nat.lt_succ_of_lt hk)
      have hk1 : k ≤ m := hk.le
      have hk2 : k + 1 ≤ m := hk
      simpa [p, hk1, hk2] using h1
    have hcongr := D.chainTransport_congr (p := p0) (q := p) (m := m)
      (fun k hk ↦ by simp [p, hk]) hp0_step
      (fun k hk ↦ hp_step_r0 k (Nat.lt_succ_of_lt hk))
    have hp0_0 : p0 0 = 0 := by simp [p0]
    have hp_0 : p 0 = 0 := by simp [p, p0]
    have hq_0 : q 0 = 0 := by simp [q]
    have hp0_m : p0 m = x := by simp [p0, div_self hm_pos.ne']
    have hp_m1 : p (m + 1) = x := by simp [p]
    have hq_m1 : q (m + 1) = x := by
      simp only [q]
      rw [div_self (by positivity), one_smul]
    dsimp only [ToralLocalBracket.radialTransport]
    have hL : D.localTransport (by rw [hp0_0, dist_self]; exact D.hr₀_pos.le) ≪≫
        D.chainTransport p0 m hp0_step ≪≫
        D.localTransport (by rw [hp0_m, dist_self]; exact D.hr₀_pos.le) =
      D.localTransport (by rw [hp_0, dist_self]; exact D.hr₀_pos.le) ≪≫
        D.chainTransport p (m + 1) hp_step_r0 ≪≫
        D.localTransport (by rw [hp_m1, dist_self]; exact D.hr₀_pos.le) := by
      have htail :
          D.localTransport (by simp [p, dist_self, D.hr₀_pos.le] : dist (p0 m) (p m) ≤ D.r₀) ≪≫
            D.localTransport (hp_step_r0 m (Nat.lt_succ_self m)) ≪≫
            D.localTransport (by rw [hp_m1, dist_self]; exact D.hr₀_pos.le) =
          D.localTransport (by rw [hp0_m, dist_self]; exact D.hr₀_pos.le) := by
        have hpmx : dist (p m) x ≤ D.r₀ := by
          simp [p, p0, div_self hm_pos.ne', dist_self, D.hr₀_pos.le]
        rw [D.localTransport_trans _ _ hpmx, D.localTransport_trans]
      have h1 : D.chainTransport p0 m hp0_step ≪≫
          D.localTransport (by rw [hp0_m, dist_self]; exact D.hr₀_pos.le) =
        D.localTransport (by rw [hp0_0, hp_0, dist_self]; exact D.hr₀_pos.le) ≪≫
          D.chainTransport p (m + 1) hp_step_r0 ≪≫
          D.localTransport (by rw [hp_m1, dist_self]; exact D.hr₀_pos.le) := by
        rw [← htail, ← Iso.trans_assoc, hcongr]
        simp only [ToralLocalBracket.chainTransport, Iso.trans_assoc]
      rw [h1, ← Iso.trans_assoc, D.localTransport_trans]
    have htail2 :
        D.localTransport ((hpq (m + 1) le_rfl).trans (by linarith [D.hr₀_pos])) ≪≫
          D.localTransport (by rw [hq_m1, dist_self]; exact D.hr₀_pos.le) =
        D.localTransport (by rw [hp_m1, dist_self]; exact D.hr₀_pos.le) :=
      D.localTransport_trans _ _ _
    have hhead2 :
        D.localTransport (by rw [hp_0, dist_self]; exact D.hr₀_pos.le) ≪≫
          D.localTransport ((hpq 0 (Nat.zero_le _)).trans (by linarith [D.hr₀_pos])) =
        D.localTransport (by rw [hq_0, dist_self]; exact D.hr₀_pos.le) :=
      D.localTransport_trans _ _ _
    rw [hL, ← htail2, ← Iso.trans_assoc (D.chainTransport p (m + 1) _), hclose]
    simp only [← Iso.trans_assoc]
    rw [hhead2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp [ToralLocalBracket.globalTriv]
  | succ k ih =>
    have hEq := hsucc (D.radialSteps x + k) (Nat.le_add_right _ _)
    exact hEq.symm.trans (ih (Nat.le_add_right _ _))

/-- **Flatness of `globalTriv`**: for every `x, y : ℝ^n` with `dist x y ≤ D.r₀`,
`globalTriv x ≪≫ localTransport hxy = globalTriv y`. -/
theorem ToralLocalBracket.globalTriv_comp_localTransport (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀) :
    D.globalTriv x ≪≫ D.localTransport hxy = D.globalTriv y := by
  have hhalf : ∀ {a b : EuclideanSpace ℝ (Fin n)} (hab : dist a b ≤ D.r₀ / 2),
      D.globalTriv a ≪≫ D.localTransport (hab.trans (by linarith [D.hr₀_pos])) =
        D.globalTriv b := by
    intro a b hab
    let N : ℕ := max (D.radialSteps a) (D.radialSteps b)
    have hNa : D.radialSteps a ≤ N := le_max_left _ _
    have hNb : D.radialSteps b ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < N := by
      have : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hNa
      exact_mod_cast this
    let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) / (N : ℝ)) • a
    let q : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((k : ℝ) / (N : ℝ)) • b
    have hstep_of : ∀ (z : EuclideanSpace ℝ (Fin n)), D.radialSteps z ≤ N →
        ∀ k < N, dist (((k : ℝ) / (N : ℝ)) • z)
          ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) • z) ≤ D.r₀ / 2 := by
      intro z hNz k _
      have hsub : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • z - ((k : ℝ) / (N : ℝ)) • z =
          (1 / (N : ℝ)) • z := by rw [← sub_smul]; congr 1; push_cast; ring
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hceil : ‖z‖ / (D.r₀ / 2) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hNz)
      have hr2 : 0 < D.r₀ / 2 := half_pos D.hr₀_pos
      have hle : ‖z‖ / (N : ℝ) ≤ D.r₀ / 2 :=
        (div_le_iff₀ hN_pos).mpr (by have := (div_le_iff₀ hr2).mp hceil; linarith)
      simpa [one_div, div_eq_inv_mul] using hle
    have hpq : ∀ k ≤ N, dist (p k) (q k) ≤ D.r₀ / 2 := fun k hk ↦ by
      simp only [p, q, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hN_pos.le)]
      have hle1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
      calc (k : ℝ) / (N : ℝ) * ‖a - b‖
          ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = dist a b := by rw [one_mul, dist_eq_norm]
        _ ≤ D.r₀ / 2 := hab
    have hclose := D.chainTransport_eq_of_close p q N (hstep_of a hNa) (hstep_of b hNb) hpq
    rw [← D.radialTransport_eq a hNa, ← D.radialTransport_eq b hNb]
    dsimp only [ToralLocalBracket.radialTransport]
    have hp0 : p 0 = 0 := by simp [p]
    have hq0 : q 0 = 0 := by simp [q]
    have hpN : p N = a := by simp [p, div_self hN_pos.ne']
    have hqN : q N = b := by simp [q, div_self hN_pos.ne']
    have hpNb : dist (p N) b ≤ D.r₀ := by
      rw [hpN]; exact hab.trans (by linarith [D.hr₀_pos])
    have htail :
        D.localTransport (by rw [hpN, dist_self]; exact D.hr₀_pos.le) ≪≫
          D.localTransport (hab.trans (by linarith [D.hr₀_pos])) =
        D.localTransport ((hpq N le_rfl).trans (by linarith [D.hr₀_pos])) ≪≫
          D.localTransport (by rw [hqN, dist_self]; exact D.hr₀_pos.le) := by
      rw [D.localTransport_trans _ _ hpNb, D.localTransport_trans _ _ hpNb]
    have hhead :
        D.localTransport (by rw [hp0, dist_self]; exact D.hr₀_pos.le) ≪≫
          D.localTransport ((hpq 0 (Nat.zero_le _)).trans (by linarith [D.hr₀_pos])) =
        D.localTransport (by rw [hq0, dist_self]; exact D.hr₀_pos.le) :=
      D.localTransport_trans _ _ _
    simp only [Iso.trans_assoc]
    rw [htail, ← Iso.trans_assoc (D.chainTransport p N _), hclose]
    simp only [← Iso.trans_assoc]
    rw [hhead]
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x + y)
  have hxm : dist x m ≤ D.r₀ / 2 := by
    have hsub : x - m = (1 / 2 : ℝ) • (x - y) := by
      simp only [m, smul_add, smul_sub]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [← dist_eq_norm]; linarith
  have hmy : dist m y ≤ D.r₀ / 2 := by
    have hsub : m - y = (1 / 2 : ℝ) • (x - y) := by
      simp only [m, smul_add, smul_sub]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [← dist_eq_norm]; linarith
  calc D.globalTriv x ≪≫ D.localTransport hxy
      = D.globalTriv x ≪≫
          (D.localTransport (hxm.trans (by linarith [D.hr₀_pos])) ≪≫
            D.localTransport (hmy.trans (by linarith [D.hr₀_pos]))) := by
        rw [D.localTransport_trans]
    _ = (D.globalTriv x ≪≫ D.localTransport (hxm.trans (by linarith [D.hr₀_pos]))) ≪≫
          D.localTransport (hmy.trans (by linarith [D.hr₀_pos])) := by
        simp only [Iso.trans_assoc]
    _ = D.globalTriv m ≪≫ D.localTransport (hmy.trans (by linarith [D.hr₀_pos])) := by
        rw [hhalf hxm]
    _ = D.globalTriv y := hhalf hmy

@[simp]
lemma ToralLocalBracket.globalTriv_zero (D : ToralLocalBracket f fLift A) :
    D.globalTriv 0 = Iso.refl (D.uFiber 0) := by
  have hconst : ∀ (p : ℕ → EuclideanSpace ℝ (Fin n)) (hp : ∀ k, p k = 0) (m : ℕ)
      (hm : ∀ k < m, dist (p k) (p (k + 1)) ≤ D.r₀),
      D.chainTransport p m hm =
        D.localTransport (by rw [hp 0, hp m, dist_self]; exact D.hr₀_pos.le) := by
    intro p hp m hm
    induction m with
    | zero => exact (D.localTransport_self (p 0) _).symm
    | succ m ih =>
      change D.chainTransport p m _ ≪≫ D.localTransport _ = _
      rw [ih, D.localTransport_trans]
  dsimp only [ToralLocalBracket.globalTriv, ToralLocalBracket.radialTransport]
  rw [hconst _ (fun _ ↦ smul_zero _) _ _]
  rw [D.localTransport_trans _ _ (by simp [D.hr₀_pos.le]),
    D.localTransport_trans _ _ (by simp [D.hr₀_pos.le]), D.localTransport_self]

end FlatTrivialization

end Dynamics
