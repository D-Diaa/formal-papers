/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralOrient
public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The Swap Map Index of a Toral Local Bracket

For any `D : ToralLocalBracket f fLift A` on `ℝ^n` (`1 ≤ n`), we define:

1. `clampBall p r`: radial projection of `ℝ^n` onto `Metric.closedBall p r`.
2. `D.swapMap p`: the clamped bracket-swap map `z ↦ [p, c(z)] - [c(z), p]`, which vanishes on
   `closedBall p D.r₀` only at `p`.
3. `D.swapIndex hn`: the integer local index of `D.swapMap 0` at `0`, shown to equal the local
   index of `D.swapMap p` at every `p : ℝ^n` via a global shift homotopy.
4. `D.swapIndex_sq`: `(D.swapIndex hn) ^ 2 = 1`, proved via the involutive product-swap
   homeomorphism `Σ` on `W × W` (`W ≅ U₀ × S₀`) and the product Thom pair isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Metric Set TauCeti

namespace Dynamics

section ClampBall

variable {n : ℕ}

/-- Radial projection of `ℝ^n` onto `Metric.closedBall p r`: the identity on `closedBall p r`,
and radial projection to `sphere p r` outside (or constant `p` if `r ≤ 0`). -/
def clampBall (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if r ≤ 0 then p else p + (r / max ‖z - p‖ r) • (z - p)

@[simp]
lemma clampBall_self (p : EuclideanSpace ℝ (Fin n)) (r : ℝ) : clampBall p r p = p := by
  unfold clampBall
  split_ifs <;> simp

lemma clampBall_eq_self {p z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hz : dist z p ≤ r) : clampBall p r z = z := by
  unfold clampBall
  rw [ite_eq_right (fun h ↦ (hr.not_ge h).elim)]
  have hmax : max ‖z - p‖ r = r := max_eq_right (by rwa [← dist_eq_norm])
  rw [hmax, div_self hr.ne', one_smul, add_sub_cancel]

lemma dist_clampBall_le (p z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    dist (clampBall p r z) p ≤ r := by
  unfold clampBall
  rw [ite_eq_right (fun h ↦ (hr.not_ge h).elim), dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hmax_pos : 0 < max ‖z - p‖ r := lt_of_lt_of_le hr (le_max_right _ _)
  rw [Real.norm_of_nonneg (div_nonneg hr.le hmax_pos.le), div_mul_eq_mul_div,
    div_le_iff₀ hmax_pos]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le

lemma clampBall_add_right (p z v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    clampBall (p + v) r (z + v) = clampBall p r z + v := by
  unfold clampBall
  split_ifs with h
  · rfl
  · rw [add_sub_add_right_eq_sub]
    abel

lemma continuous_clampBall_uncurry {r : ℝ} (hr : 0 < r) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      clampBall q.1 r q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      clampBall q.1 r q.2) =
      fun q ↦ q.1 + (r / max ‖q.2 - q.1‖ r) • (q.2 - q.1) := by
    funext q; unfold clampBall; exact ite_eq_right (fun h ↦ (hr.not_ge h).elim)
  rw [heq]
  have hden : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      max ‖q.2 - q.1‖ r) :=
    ((continuous_snd.sub continuous_fst).norm).max continuous_const
  have hne : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      max ‖q.2 - q.1‖ r ≠ 0 :=
    fun q ↦ (lt_of_lt_of_le hr (le_max_right _ _)).ne'
  exact continuous_fst.add
    ((continuous_const.div hden hne).smul (continuous_snd.sub continuous_fst))

lemma continuous_clampBall (p : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    Continuous (clampBall p r) :=
  (continuous_clampBall_uncurry hr).comp (continuous_const.prodMk continuous_id)

end ClampBall

section SwapMap

variable {n : ℕ} {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A : Matrix (Fin n) (Fin n) ℤ}

/-- The clamped bracket-swap map `z ↦ [p, c(z)] - [c(z), p]` on `ℝ^n`, where
`c = clampBall p D.r₀`. -/
def ToralLocalBracket.swapMap (D : ToralLocalBracket f fLift A)
    (p : EuclideanSpace ℝ (Fin n)) :
    C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) where
  toFun z := D.br p (clampBall p D.r₀ z) - D.br (clampBall p D.r₀ z) p
  continuous_toFun := by
    have hc := continuous_clampBall p D.hr₀_pos
    have h1 : Continuous (fun z ↦ D.br p (clampBall p D.r₀ z)) :=
      D.continuousOn_br.comp_continuous (continuous_const.prodMk hc) fun z ↦ by
        change dist p (clampBall p D.r₀ z) < D.δ₀
        rw [dist_comm]
        exact (dist_clampBall_le p z D.hr₀_pos).trans_lt D.hr₀_lt_δ₀
    have h2 : Continuous (fun z ↦ D.br (clampBall p D.r₀ z) p) :=
      D.continuousOn_br.comp_continuous (hc.prodMk continuous_const) fun z ↦
        (dist_clampBall_le p z D.hr₀_pos).trans_lt D.hr₀_lt_δ₀
    exact h1.sub h2

@[simp]
lemma ToralLocalBracket.swapMap_apply_self (D : ToralLocalBracket f fLift A)
    (p : EuclideanSpace ℝ (Fin n)) : D.swapMap p p = 0 := by
  change D.br p (clampBall p D.r₀ p) - D.br (clampBall p D.r₀ p) p = 0
  rw [clampBall_self, sub_self]

lemma ToralLocalBracket.swapMap_apply_of_dist_le (D : ToralLocalBracket f fLift A)
    {p z : EuclideanSpace ℝ (Fin n)} (hz : dist z p ≤ D.r₀) :
    D.swapMap p z = D.br p z - D.br z p := by
  change D.br p (clampBall p D.r₀ z) - D.br (clampBall p D.r₀ z) p = D.br p z - D.br z p
  rw [clampBall_eq_self D.hr₀_pos hz]

/-- On `closedBall p D.r₀`, the swap map vanishes only at `p`. -/
lemma ToralLocalBracket.eq_of_swapMap_eq_zero (D : ToralLocalBracket f fLift A)
    {p z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ closedBall p D.r₀)
    (h0 : D.swapMap p z = 0) : z = p := by
  have hzp : dist z p ≤ D.r₀ := mem_closedBall.mp hz
  rw [D.swapMap_apply_of_dist_le hzp, sub_eq_zero] at h0
  have hzp_d : dist z p < D.δ₀ := hzp.trans_lt D.hr₀_lt_δ₀
  have hpz_d : dist p z < D.δ₀ := by rwa [dist_comm]
  have hbr_p : dist p (D.br z p) < D.δ₀ := by
    rw [dist_comm]
    have h1 := (D.hr₀_br z p (by linarith [D.hr₀_pos])).2
    linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
  calc z = D.br (D.br z p) (D.br p z) :=
        (D.br_reconstruct hzp_d (by rw [h0, dist_self]; exact D.hδ₀_pos)).symm
    _ = D.br (D.br p z) (D.br z p) := by rw [h0]
    _ = D.br p (D.br z p) :=
        D.br_left_absorb hpz_d hbr_p (by rw [h0, dist_self]; exact D.hδ₀_pos)
    _ = D.br p p := D.br_right_absorb hzp_d (by simpa using D.hδ₀_pos) hbr_p
    _ = p := D.br_self p

/-- **Global basepoint invariance of the swap index**: `localIndex (D.swapMap p) p` is independent
of `p : ℝ^n`, proved by a straight-line basepoint shift homotopy. -/
theorem ToralLocalBracket.localIndex_swapMap_eq (D : ToralLocalBracket f fLift A)
    (hn : 1 ≤ n) (p₀ p : EuclideanSpace ℝ (Fin n)) :
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) (D.swapMap p) p =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) (D.swapMap p₀) p₀ := by
  let v : EuclideanSpace ℝ (Fin n) := p - p₀
  let pt : unitInterval → EuclideanSpace ℝ (Fin n) := fun t ↦ p₀ + (t : ℝ) • v
  let zt : unitInterval × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ q.2 + (q.1 : ℝ) • v
  have hpt_cont : Continuous pt :=
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hzt_cont : Continuous zt :=
    continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hcl_cont : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin n) ↦
      clampBall (pt q.1) D.r₀ (zt q)) :=
    (continuous_clampBall_uncurry D.hr₀_pos).comp
      ((hpt_cont.comp continuous_fst).prodMk hzt_cont)
  let H : (D.swapMap p₀).Homotopy ((D.swapMap p).comp (ContinuousMap.addRight v)) :=
    { toFun := fun q ↦ D.swapMap (pt q.1) (zt q)
      continuous_toFun := by
        have h1 : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin n) ↦
            D.br (pt q.1) (clampBall (pt q.1) D.r₀ (zt q))) :=
          D.continuousOn_br.comp_continuous
            ((hpt_cont.comp continuous_fst).prodMk hcl_cont) fun q ↦ by
              change dist (pt q.1) (clampBall (pt q.1) D.r₀ (zt q)) < D.δ₀
              rw [dist_comm]
              exact (dist_clampBall_le (pt q.1) (zt q) D.hr₀_pos).trans_lt D.hr₀_lt_δ₀
        have h2 : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin n) ↦
            D.br (clampBall (pt q.1) D.r₀ (zt q)) (pt q.1)) :=
          D.continuousOn_br.comp_continuous
            (hcl_cont.prodMk (hpt_cont.comp continuous_fst)) fun q ↦
              (dist_clampBall_le (pt q.1) (zt q) D.hr₀_pos).trans_lt D.hr₀_lt_δ₀
        exact h1.sub h2
      map_zero_left := fun z ↦ by
        change D.swapMap (p₀ + (0 : ℝ) • v) (z + (0 : ℝ) • v) = D.swapMap p₀ z
        simp
      map_one_left := fun z ↦ by
        change D.swapMap (p₀ + (1 : ℝ) • v) (z + (1 : ℝ) • v) = D.swapMap p (z + v)
        simp [v] }
  have hbdry : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin n)),
      z ∈ sphere p₀ D.r₀ → H (t, z) ≠ 0 := by
    intro t z hz h0
    have hdist : dist (zt (t, z)) (pt t) = D.r₀ := by
      change dist (z + (t : ℝ) • v) (p₀ + (t : ℝ) • v) = D.r₀
      rw [dist_add_right]
      exact mem_sphere.mp hz
    have heq := D.eq_of_swapMap_eq_zero (mem_closedBall.mpr hdist.le) h0
    rw [heq, dist_self] at hdist
    linarith [D.hr₀_pos]
  have hcomp := localIndex_eq_of_boundary_homotopy hn H D.hr₀_pos hbdry
    (D.swapMap_apply_self p₀)
    (fun z hz h0 ↦ D.eq_of_swapMap_eq_zero hz h0)
    (by
      change D.swapMap p (p₀ + v) = 0
      rw [show p₀ + v = p by simp [v], D.swapMap_apply_self])
    (fun z hz h0 ↦ by
      have hz' : z + v ∈ closedBall p D.r₀ := by
        rw [mem_closedBall, show p = p₀ + v by simp [v], dist_add_right]
        exact mem_closedBall.mp hz
      have heq := D.eq_of_swapMap_eq_zero hz' h0
      have : z + v = p₀ + v := heq.trans (by simp [v])
      exact add_right_cancel this)
  rw [localIndex_comp_addRight hn (D.swapMap p) v p₀,
    show p₀ + v = p by simp [v]] at hcomp
  exact hcomp.symm

/-- The canonical swap index of a `ToralLocalBracket`: the local index at `0` (and hence at every
point `p : ℝ^n`) of the bracket-swap map `z ↦ [p, z] - [z, p]`. -/
def ToralLocalBracket.swapIndex (D : ToralLocalBracket f fLift A) (hn : 1 ≤ n) : ℤ :=
  (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) (D.swapMap 0) 0

lemma ToralLocalBracket.localIndex_swapMap_eq_swapIndex (D : ToralLocalBracket f fLift A)
    (hn : 1 ≤ n) (p : EuclideanSpace ℝ (Fin n)) :
    (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) (D.swapMap p) p =
      D.swapIndex hn :=
  D.localIndex_swapMap_eq hn 0 p

/-- Over a path-connected base `B`, projection onto the fiber `ℝ^n` induces an isomorphism on
degree-`n` rational relative homology of `(B × ℝ^n, B × (ℝ^n \ {0}))`. -/
private lemma isIso_singularHomologyMap_prodThomPairSnd
    (B : Type) [TopologicalSpace B] [PathConnectedSpace B] (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (prodThomPairSnd B (EuclideanSpace ℝ (Fin n))) (ModuleCat.of ℚ ℚ) n) := by
  let F := EuclideanSpace ℝ (Fin n)
  let R := ModuleCat.of ℚ ℚ
  let g : C(B, PUnit.{1}) := ContinuousMap.const B PUnit.unit
  have hfac : prodThomPairSnd B F = prodThomPairMap F g ≫ prodThomPairSnd PUnit.{1} F :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun p ↦ by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      let q : B × F := p
      have h1 : TopPair.Hom.fst (prodThomPairSnd B F) q = q.2 := prodThomPairSnd_fst_apply F q
      have h2 : TopPair.Hom.fst (prodThomPairMap F g) q = (g q.1, q.2) :=
        prodThomPairMap_fst_apply F g q
      have h3 : TopPair.Hom.fst (prodThomPairSnd PUnit.{1} F) (g q.1, q.2) = q.2 :=
        prodThomPairSnd_fst_apply F (g q.1, q.2)
      exact h1.trans (h3.symm.trans (congrArg _ h2.symm)))
  rw [hfac, TopPair.singularHomologyMap_comp]
  have hiso_pt : IsIso (TopPair.singularHomologyMap (prodThomPairSnd PUnit.{1} F) R n) :=
    ⟨⟨TopPair.singularHomologyMap (prodThomPairFiberMap F PUnit.unit) R n,
      by rw [← TopPair.singularHomologyMap_comp, prodThomPairSnd_comp_prodThomPairFiberMap,
          TopPair.singularHomologyMap_id],
      by rw [← TopPair.singularHomologyMap_comp, prodThomPairFiberMap_comp_prodThomPairSnd,
          TopPair.singularHomologyMap_id]⟩⟩
  have hdim : 0 + Module.finrank ℝ F = n := by simp [F]
  have hnat := prodThomPairSingularHomologyIso_hom_naturality R B F g 0 n hdim
  obtain ⟨b₀⟩ := (inferInstance : PathConnectedSpace B).nonempty
  let b₀T : TopCat.of B := b₀
  have hiso_εB : IsIso ((TopCat.of B).singularHomology₀ε R) :=
    ⟨⟨singularHomology₀Section R b₀T,
      singularHomology₀ε_singularHomology₀Section R b₀T,
      singularHomology₀Section_singularHomology₀ε R b₀T⟩⟩
  have : PathConnectedSpace PUnit.{1} := ⟨⟨PUnit.unit⟩, fun _ _ ↦ ⟨Path.refl _⟩⟩
  let ptT : TopCat.of PUnit.{1} := PUnit.unit
  have hiso_εP : IsIso ((TopCat.of PUnit.{1}).singularHomology₀ε R) :=
    ⟨⟨singularHomology₀Section R ptT,
      singularHomology₀ε_singularHomology₀Section R ptT,
      singularHomology₀Section_singularHomology₀ε R ptT⟩⟩
  have hiso_g0 :
      IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj R).map
        (TopCat.ofHom g)) := by
    have hcomp :
        IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj R).map
          (TopCat.ofHom g) ≫ (TopCat.of PUnit.{1}).singularHomology₀ε R) := by
      rw [singularHomologyMap_singularHomology₀ε]; exact hiso_εB
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hiso_εP hcomp
  have hiso_map : IsIso (TopPair.singularHomologyMap (prodThomPairMap F g) R n) := by
    have hcomp : IsIso (TopPair.singularHomologyMap (prodThomPairMap F g) R n ≫
        (prodThomPairSingularHomologyIso R PUnit.{1} F 0 n hdim).hom) := by
      rw [hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hiso_g0
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance hcomp
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_map hiso_pt

/-- Restriction of a continuous map `f : ℝ^n → ℝ^n` to an open neighborhood `U` of an isolated
fiber point `x` preserves its local index with respect to the pulled-back orientation. -/
theorem localIndex_restrict_opens_of_isolated (hn : 1 ≤ n)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (g : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U.1)
    (hiso : ∀ z ∈ U.1, g z = g x → z = x) :
    let hj : IsOpenEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin n)) :=
      U.isOpen.isOpenEmbedding_subtypeVal
    let gU : C(U, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun z ↦ g z.1, g.continuous.comp continuous_subtype_val⟩
    ((euclideanOrientation n hn).comap hj).localIndex (euclideanOrientation n hn) gU ⟨x, hx⟩ =
      (euclideanOrientation n hn).localIndex (euclideanOrientation n hn) g x := by
  intro hj gU
  let oE := euclideanOrientation n hn
  let oU := oE.comap hj
  let xU : U := ⟨x, hx⟩
  let jMap : C(U, EuclideanSpace ℝ (Fin n)) := ⟨Subtype.val, hj.continuous⟩
  have hcomp : gU = g.comp jMap := rfl
  have hj_iso : ∀ᶠ z in 𝓝[≠] xU, jMap z ≠ jMap xU :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun z hz h ↦ hz (Subtype.ext h))
  have hg_iso : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x :=
    eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (U.isOpen.mem_nhds hx)
      fun y hy hne hgy ↦ hne (hiso y hy hgy))
  have hj_idx : oU.localIndex oE jMap xU = 1 := by
    let Uuniv : Set U := Set.univ
    let xUU : Uuniv := ⟨xU, trivial⟩
    let hUniv : IsOpenEmbedding (Subtype.val : Uuniv → U) :=
      (isOpen_univ : IsOpen Uuniv).isOpenEmbedding_subtypeVal
    rw [oU.localIndex_eq_iff oE (finrank_euclidean n) jMap rfl
      (isOpen_univ : IsOpen Uuniv) trivial (fun z _ h ↦ Subtype.ext h), one_smul]
    let iUniv : C(Uuniv, U) := ⟨Subtype.val, hUniv.continuous⟩
    have hfac : jMap.restrict Uuniv = jMap.comp iUniv := rfl
    have hi_pre : iUniv ⁻¹' {xU} ⊆ {xUU} :=
      fun _ hz ↦ Subtype.ext (Set.mem_singleton_iff.mp hz)
    have hj_pre : jMap ⁻¹' {x} ⊆ {xU} :=
      fun _ hz ↦ Subtype.ext (Set.mem_singleton_iff.mp hz)
    have hpre : (jMap.restrict Uuniv) ⁻¹' {x} ⊆ {xUU} :=
      fun _ hz ↦ Subtype.ext (Subtype.ext (Set.mem_singleton_iff.mp hz))
    let gen : (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {xUU} n :
        ModuleCat.{0} ℤ) :=
      ((hUniv.localOrientationEquiv xUU n).symm (oU xU)).val
    have h1 := ConcreteCategory.congr_hom
      (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hfac hpre n) gen
    have h2 := ConcreteCategory.congr_hom
      (localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) iUniv jMap hi_pre hj_pre n) gen
    simp only [ConcreteCategory.comp_apply] at h2
    have h3 : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) iUniv hi_pre n gen =
        (oU xU).val :=
      hUniv.localHomologyMap_localOrientationEquiv_symm xUU (oU xU) hi_pre
    have h4 : (oU xU).val = ((hj.localOrientationEquiv xU n).symm (oE x)).val :=
      congrArg Subtype.val (HomologicalOrientation.comap_apply oE hj xU)
    have h5 := hj.localHomologyMap_localOrientationEquiv_symm xU (oE x) hj_pre
    rw [h3, h4, h5] at h2
    exact h1.trans h2.symm
  rw [hcomp, localIndex_comp_of_isolated oU oE oE (finrank_euclidean n) hj_iso hg_iso, hj_idx,
    one_mul]
  rfl

private lemma localHomologyMap_invol_sq {X : Type} [TopologicalSpace X] {S : Set X}
    (f : C(X, X)) (hf : f ⁻¹' S ⊆ S) (hsq : f.comp f = ContinuousMap.id X) (k : ℕ) :
    localHomologyMap (ModuleCat.of ℚ ℚ) f hf k ≫
        localHomologyMap (ModuleCat.of ℚ ℚ) f hf k =
      𝟙 _ := by
  have h1 := localHomologyMap_comp (ModuleCat.of ℚ ℚ) f f hf hf k
  have h2 := localHomologyMap_congr (ModuleCat.of ℚ ℚ) hsq (fun _ hx ↦ hf (hf hx)) k
  have h3 := localHomologyMap_id (ModuleCat.of ℚ ℚ) (S := S) (T := S) subset_rfl k
  have h4 := localHomologyRestriction_refl (ModuleCat.of ℚ ℚ) S k
  exact h1.trans (h2.trans (h3.trans h4))

/-- **The swap index is a unit (`±1`)**: `(D.swapIndex hn) ^ 2 = 1`.

We restrict to a path-connected open product neighborhood `W = e(U₀ × S₀) ⊆ ball 0 D.r₀`
around `0`, where the involutive coordinate-swap homeomorphism
`(e(u₁, s₁), e(u₂, s₂)) ↦ (e(u₂, s₁), e(u₁, s₂))` preserves the diagonal `diagW`.
Via `(z₁, z₂) ↦ (z₁, z₂ - z₁)` and the product Thom pair isomorphism,
`sub : (W × W, W × W \ diagW) → (ℝ^n, ℝ^n \ {0})` induces an isomorphism on degree-`n`
rational homology, so the swap acts as a rational scalar `c` with `c ^ 2 = 1`. Pulling back
along `z ↦ (0, z)` identifies `sub ∘ swap ∘ i₀` with `D.swapMap 0` on `W`, yielding
`(D.swapIndex hn : ℚ) = c`, hence `(D.swapIndex hn) ^ 2 = 1`. -/
theorem ToralLocalBracket.swapIndex_sq (D : ToralLocalBracket f fLift A) (hn : 1 ≤ n) :
    (D.swapIndex hn) ^ 2 = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let R := ModuleCat.of ℚ ℚ
  -- Step 1: Choose `0 < r ≤ D.rMax` so that `D.prodNbhd 0 r ⊆ ball 0 D.r₀`.
  obtain ⟨d, hd_pos, hd⟩ := D.hbr_unif D.r₀ D.hr₀_pos
  let r : ℝ := min (min D.rMax D.r₀) d
  have hr_pos : 0 < r := lt_min (lt_min D.hrMax_pos D.hr₀_pos) hd_pos
  have hr_le : r ≤ D.rMax := (min_le_left _ _).trans (min_le_left _ _)
  have hr_d : r ≤ d := min_le_right _ _
  have hprod_ball : ∀ u : D.plaqueU 0 r, ∀ s : D.plaqueS 0 r,
      dist (D.prodEmbed 0 hr_le (u, s)) 0 < D.r₀ := fun u s ↦ by
    have hus : dist u.1 s.1 < D.δ₀ := by
      have htri := dist_triangle u.1 0 s.1
      rw [dist_comm 0 s.1] at htri
      linarith [u.2.1, s.2.1, hr_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    have h00 : dist (0 : E) 0 < D.δ₀ := by simpa using D.hδ₀_pos
    have h := hd u.1 0 s.1 0 hus h00 (u.2.1.trans_le hr_d) (s.2.1.trans_le hr_d)
    rwa [D.br_self] at h
  -- Step 2: Path components `U₀` and `S₀` of `0` in `plaqueU 0 r` and `plaqueS 0 r` are open.
  let u₀ : D.plaqueU 0 r := ⟨0, D.mem_plaqueU_self 0 hr_pos⟩
  let s₀ : D.plaqueS 0 r := ⟨0, D.mem_plaqueS_self 0 hr_pos⟩
  let U₀ : Set (D.plaqueU 0 r) := pathComponent u₀
  let S₀ : Set (D.plaqueS 0 r) := pathComponent s₀
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    have hp_mem : D.prodEmbed 0 hr_le (u, s₀) ∈ D.prodNbhd 0 r :=
      (D.prodChart 0 hr_le (u, s₀)).2
    obtain ⟨ε, hε_pos, hε_sub⟩ :=
      Metric.isOpen_iff.mp (D.isOpen_prodNbhd 0 r) _ hp_mem
    let B : Set (D.prodNbhd 0 r) := Subtype.val ⁻¹' ball (D.prodEmbed 0 hr_le (u, s₀)) ε
    have hB_open : IsOpen B := Metric.isOpen_ball.preimage continuous_subtype_val
    let V : Set (D.plaqueU 0 r) := Prod.fst '' ((D.prodChart 0 hr_le).symm '' B)
    refine ⟨V, ?_, isOpenMap_fst _ ((D.prodChart 0 hr_le).symm.isOpenMap _ hB_open), ?_⟩
    · rintro v ⟨⟨v', s'⟩, ⟨q, hqB, hqeq⟩, rfl⟩
      have hconv : IsPathConnected (ball (D.prodEmbed 0 hr_le (u, s₀)) ε) :=
        (convex_ball _ _).isPathConnected (Metric.nonempty_ball.mpr hε_pos)
      obtain ⟨γ, hγ⟩ := hconv.joinedIn _ (Metric.mem_ball_self hε_pos) q.1 hqB
      let γN : Path (D.prodChart 0 hr_le (u, s₀)) q :=
        { toFun := fun t ↦ ⟨γ t, hε_sub (hγ t)⟩
          continuous_toFun := γ.continuous.subtype_mk _
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target }
      have hju : Joined u v' := ⟨{
        toFun := fun t ↦ ((D.prodChart 0 hr_le).symm (γN t)).1
        continuous_toFun := continuous_fst.comp ((D.prodChart 0 hr_le).symm.continuous.comp
          γN.continuous)
        source' := by simp [γN]
        target' := by simp [γN, hqeq] }⟩
      exact hu.trans hju
    · exact ⟨(u, s₀), ⟨D.prodChart 0 hr_le (u, s₀), Metric.mem_ball_self hε_pos,
        (D.prodChart 0 hr_le).left_inv (u, s₀)⟩, rfl⟩
  have hS₀_open : IsOpen S₀ := by
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    have hp_mem : D.prodEmbed 0 hr_le (u₀, s) ∈ D.prodNbhd 0 r :=
      (D.prodChart 0 hr_le (u₀, s)).2
    obtain ⟨ε, hε_pos, hε_sub⟩ :=
      Metric.isOpen_iff.mp (D.isOpen_prodNbhd 0 r) _ hp_mem
    let B : Set (D.prodNbhd 0 r) := Subtype.val ⁻¹' ball (D.prodEmbed 0 hr_le (u₀, s)) ε
    have hB_open : IsOpen B := Metric.isOpen_ball.preimage continuous_subtype_val
    let V : Set (D.plaqueS 0 r) := Prod.snd '' ((D.prodChart 0 hr_le).symm '' B)
    refine ⟨V, ?_, isOpenMap_snd _ ((D.prodChart 0 hr_le).symm.isOpenMap _ hB_open), ?_⟩
    · rintro t ⟨⟨u', t'⟩, ⟨q, hqB, hqeq⟩, rfl⟩
      have hconv : IsPathConnected (ball (D.prodEmbed 0 hr_le (u₀, s)) ε) :=
        (convex_ball _ _).isPathConnected (Metric.nonempty_ball.mpr hε_pos)
      obtain ⟨γ, hγ⟩ := hconv.joinedIn _ (Metric.mem_ball_self hε_pos) q.1 hqB
      let γN : Path (D.prodChart 0 hr_le (u₀, s)) q :=
        { toFun := fun t ↦ ⟨γ t, hε_sub (hγ t)⟩
          continuous_toFun := γ.continuous.subtype_mk _
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target }
      have hjs : Joined s t' := ⟨{
        toFun := fun t ↦ ((D.prodChart 0 hr_le).symm (γN t)).2
        continuous_toFun := continuous_snd.comp ((D.prodChart 0 hr_le).symm.continuous.comp
          γN.continuous)
        source' := by simp [γN]
        target' := by simp [γN, hqeq] }⟩
      exact hs.trans hjs
    · exact ⟨(u₀, s), ⟨D.prodChart 0 hr_le (u₀, s), Metric.mem_ball_self hε_pos,
        (D.prodChart 0 hr_le).left_inv (u₀, s)⟩, rfl⟩
  -- Step 3: Form the path-connected open product neighborhood `W ⊆ ball 0 D.r₀`.
  let W_set : Set E := D.prodEmbed 0 hr_le '' (U₀ ×ˢ S₀)
  have hW_open : IsOpen W_set :=
    (D.isOpenEmbedding_prodEmbed 0 hr_le).isOpenMap _ (hU₀_open.prod hS₀_open)
  let W : TopologicalSpace.Opens E := ⟨W_set, hW_open⟩
  have hW_nbhd : ∀ z : W, z.1 ∈ D.prodNbhd 0 r := fun z ↦ by
    rcases z.2 with ⟨p, _, hpz⟩
    rw [← hpz]
    exact (D.prodChart 0 hr_le p).2
  have hW_ball : ∀ z : W, dist z.1 0 < D.r₀ := fun z ↦ by
    rcases z.2 with ⟨⟨u, s⟩, _, hpz⟩
    rw [← hpz]
    exact hprod_ball u s
  have h0W : (0 : E) ∈ W.1 :=
    ⟨(u₀, s₀), ⟨mem_pathComponent_self u₀, mem_pathComponent_self s₀⟩, by
      change D.br 0 0 = 0; exact D.br_self 0⟩
  let w₀ : W := ⟨0, h0W⟩
  have hW_pc : PathConnectedSpace W := by
    have hprod_pc : IsPathConnected (U₀ ×ˢ S₀) :=
      (isPathConnected_pathComponent (x := u₀)).prod (isPathConnected_pathComponent (x := s₀))
    have hW_ipc : IsPathConnected W_set :=
      hprod_pc.image (D.isOpenEmbedding_prodEmbed 0 hr_le).continuous
    exact isPathConnected_iff_pathConnectedSpace.mp hW_ipc
  have heW_to_mem : ∀ p : U₀ × S₀, D.prodEmbed 0 hr_le (p.1.1, p.2.1) ∈ W_set :=
    fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩
  have heW_inv_u : ∀ z : W,
      ((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩).1 ∈ U₀ := fun z ↦ by
    rcases z.2 with ⟨⟨u, s⟩, ⟨hu, _⟩, hpz⟩
    have hch : (D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩ = (u, s) := by
      apply (D.prodChart 0 hr_le).injective
      rw [(D.prodChart 0 hr_le).apply_symm_apply]
      exact Subtype.ext hpz.symm
    rw [hch]; exact hu
  have heW_inv_s : ∀ z : W,
      ((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩).2 ∈ S₀ := fun z ↦ by
    rcases z.2 with ⟨⟨u, s⟩, ⟨_, hs⟩, hpz⟩
    have hch : (D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩ = (u, s) := by
      apply (D.prodChart 0 hr_le).injective
      rw [(D.prodChart 0 hr_le).apply_symm_apply]
      exact Subtype.ext hpz.symm
    rw [hch]; exact hs
  let eW : U₀ × S₀ ≃ₜ W :=
    { toFun := fun p ↦ ⟨D.prodEmbed 0 hr_le (p.1.1, p.2.1), heW_to_mem p⟩
      invFun := fun z ↦
        (⟨((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩).1, heW_inv_u z⟩,
         ⟨((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩).2, heW_inv_s z⟩)
      left_inv := fun p ↦ by
        have hch : (D.prodChart 0 hr_le).symm
            ⟨D.prodEmbed 0 hr_le (p.1.1, p.2.1), (D.prodChart 0 hr_le (p.1.1, p.2.1)).2⟩ =
            (p.1.1, p.2.1) := (D.prodChart 0 hr_le).left_inv (p.1.1, p.2.1)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hch)) (Subtype.ext (congrArg Prod.snd hch))
      right_inv := fun z ↦ by
        apply Subtype.ext
        change (D.prodChart 0 hr_le ((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩)).1 = z.1
        rw [(D.prodChart 0 hr_le).apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk
        ((D.isOpenEmbedding_prodEmbed 0 hr_le).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))) heW_to_mem
      continuous_invFun := Continuous.prodMk
        (Continuous.subtype_mk (continuous_fst.comp ((D.prodChart 0 hr_le).symm.continuous.comp
          (continuous_subtype_val.subtype_mk hW_nbhd))) heW_inv_u)
        (Continuous.subtype_mk (continuous_snd.comp ((D.prodChart 0 hr_le).symm.continuous.comp
          (continuous_subtype_val.subtype_mk hW_nbhd))) heW_inv_s) }
  -- Step 4: Involutive coordinate-swap homeomorphism `swapPairMap : W × W → W × W`.
  let swapFn : W × W → W × W := fun q ↦
    (eW ((eW.symm q.2).1, (eW.symm q.1).2), eW ((eW.symm q.1).1, (eW.symm q.2).2))
  have hswap_invol : ∀ q : W × W, swapFn (swapFn q) = q := fun q ↦ by
    ext <;> simp [swapFn]
  have hswap_cont : Continuous swapFn :=
    (eW.continuous.comp ((continuous_fst.comp (eW.symm.continuous.comp continuous_snd)).prodMk
      (continuous_snd.comp (eW.symm.continuous.comp continuous_fst)))).prodMk
    (eW.continuous.comp ((continuous_fst.comp (eW.symm.continuous.comp continuous_fst)).prodMk
      (continuous_snd.comp (eW.symm.continuous.comp continuous_snd))))
  let swapPairMap : C(W × W, W × W) := ⟨swapFn, hswap_cont⟩
  let diagW : Set (W × W) := {q | q.1 = q.2}
  have hswap_pre : swapPairMap ⁻¹' diagW ⊆ diagW := by
    intro q hq
    change (swapFn q).1 = (swapFn q).2 at hq
    have hinj := eW.injective hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hinj
    have heq : eW.symm q.1 = eW.symm q.2 := Prod.ext h1.symm h2
    exact eW.symm.injective heq
  -- Step 5: Open embedding `τ : W × W → W × E`, `(z₁, z₂) ↦ (z₁, z₂ - z₁)`.
  let τ : C(W × W, W × E) :=
    ⟨fun q ↦ (q.1, q.2.1 - q.1.1),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst))⟩
  have hτ_emb : IsOpenEmbedding τ := by
    let Vτ : Set (W × E) := {p | p.1.1 + p.2 ∈ W_set}
    have hVτ_open : IsOpen Vτ :=
      hW_open.preimage ((continuous_subtype_val.comp continuous_fst).add continuous_snd)
    have hτ_mem : ∀ q : W × W, τ q ∈ Vτ := fun q ↦ by
      change q.1.1 + (q.2.1 - q.1.1) ∈ W_set; simp
    let eτ : W × W ≃ₜ Vτ :=
      { toFun := fun q ↦ ⟨τ q, hτ_mem q⟩
        invFun := fun p ↦ (p.1.1, ⟨p.1.1.1 + p.1.2, p.2⟩)
        left_inv := fun q ↦ Prod.ext rfl (Subtype.ext (by simp [τ]))
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by simp [τ]))
        continuous_toFun := τ.continuous.subtype_mk hτ_mem
        continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk
            (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).add
              (continuous_snd.comp continuous_subtype_val)) (fun p ↦ p.2)) }
    exact hVτ_open.isOpenEmbedding_subtypeVal.comp eτ.isOpenEmbedding
  let T₀ : Set (W × E) := {p | p.2 = 0}
  have hT₀_closed : IsClosed T₀ := isClosed_eq continuous_snd continuous_const
  have hτ_pre : τ ⁻¹' T₀ = diagW := by
    ext q
    simp only [mem_preimage, T₀, diagW, mem_ofPred_eq, τ, ContinuousMap.coe_mk, sub_eq_zero]
    exact ⟨fun h ↦ (Subtype.ext h).symm, fun h ↦ congrArg Subtype.val h.symm⟩
  have hT₀_range : T₀ ⊆ range τ := by
    rintro ⟨z, v⟩ hv
    change v = 0 at hv
    refine ⟨(z, z), ?_⟩
    exact Prod.ext rfl (by simp [τ, hv])
  have hiso_τ : IsIso (localHomologyMap R τ hτ_pre.subset n) :=
    isIso_localHomologyMap R τ hτ_emb hτ_pre hT₀_closed hT₀_range n
  let sndMap : C(W × E, E) := ⟨Prod.snd, continuous_snd⟩
  have hsnd_pre : sndMap ⁻¹' ({0} : Set E) ⊆ T₀ := fun _ hp ↦ hp
  have hiso_snd : IsIso (localHomologyMap R sndMap hsnd_pre n) := by
    rw [localHomologyMap_def]
    have hmap_eq : TopPair.ofSubsetMap (X := TopCat.of (W × E)) (Y := TopCat.of E)
        (B := T₀ᶜ) (B' := ({0}ᶜ : Set E)) (TopCat.ofHom sndMap)
        (fun _ hx h ↦ hx (hsnd_pre h)) = prodThomPairSnd W E :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun p ↦
        (TopPair.ofSubsetMap_fst_apply _ _ p).trans (prodThomPairSnd_fst_apply E p).symm)
    rw [hmap_eq]
    exact isIso_singularHomologyMap_prodThomPairSnd W n
  let subMap : C(W × W, E) := sndMap.comp τ
  have hsub_pre : subMap ⁻¹' ({0} : Set E) ⊆ diagW := by
    intro q hq
    exact hτ_pre.subset (hsnd_pre hq)
  have hiso_sub : IsIso (localHomologyMap R subMap hsub_pre n) := by
    have hcomp := localHomologyMap_comp R τ sndMap hτ_pre.subset hsnd_pre n
    rw [← hcomp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_τ hiso_snd
  -- Step 6: `swapPairMap` acts on `H_n(ℝ^n | 0; ℚ)` as a rational scalar `c` with `c^2 = 1`.
  let subIso := @asIso (ModuleCat.{0} ℚ) _ _ _ (localHomologyMap R subMap hsub_pre n) hiso_sub
  let σMap := localHomologyMap R swapPairMap hswap_pre n
  have hσ_sq : σMap ≫ σMap = 𝟙 _ :=
    localHomologyMap_invol_sq swapPairMap hswap_pre (ContinuousMap.ext hswap_invol) n
  let φ := subIso.inv ≫ σMap ≫ subIso.hom
  have hφ_sq : φ ≫ φ = 𝟙 _ := by
    calc φ ≫ φ
        = subIso.inv ≫ σMap ≫ (subIso.hom ≫ subIso.inv) ≫ σMap ≫ subIso.hom := by
            simp only [φ, Category.assoc]
      _ = subIso.inv ≫ (σMap ≫ σMap) ≫ subIso.hom := by simp [Category.assoc]
      _ = 𝟙 _ := by rw [hσ_sq]; simp
  have hfin0 : Module.finrank ℚ
      (localHomology R ({0} : Set E) n : ModuleCat.{0} ℚ) = 1 :=
    finrank_localHomology_euclidean 0
  obtain ⟨c, hc, _⟩ := existsUnique_scalar_of_finrank_one hfin0 φ
  have hc_sq : c ^ 2 = 1 := by
    have h1 : 𝟙 (localHomology R ({0} : Set E) n) =
        (c * c) • 𝟙 (localHomology R ({0} : Set E) n) := by
      calc 𝟙 (localHomology R ({0} : Set E) n)
          = φ ≫ φ := hφ_sq.symm
        _ = (c • 𝟙 _) ≫ (c • 𝟙 _) := by rw [hc]
        _ = (c * c) • 𝟙 _ := by simp [Linear.comp_smul, smul_smul]
    have huniq := (existsUnique_scalar_of_finrank_one hfin0
      (𝟙 (localHomology R ({0} : Set E) n))).unique h1 (one_smul ℚ _).symm
    simpa [sq] using huniq
  have hσ_sub : σMap ≫ subIso.hom = c • subIso.hom := by
    calc σMap ≫ subIso.hom
        = subIso.hom ≫ φ := by simp [φ]
      _ = subIso.hom ≫ (c • 𝟙 _) := by rw [hc]
      _ = c • subIso.hom := by simp
  -- Step 7: Pull back along `i₀ : z ↦ (w₀, z)` to identify `c = (D.swapIndex hn : ℚ)`.
  let i₀ : C(W, W × W) := ⟨fun z ↦ (w₀, z), continuous_const.prodMk continuous_id⟩
  have hi₀_pre : i₀ ⁻¹' diagW ⊆ {w₀} := fun z hz ↦ (hz : w₀ = z).symm
  let i₀Map := localHomologyMap R i₀ hi₀_pre n
  let hj : IsOpenEmbedding (Subtype.val : W → E) := W.isOpen.isOpenEmbedding_subtypeVal
  have hsub_i0 : subMap.comp i₀ = ⟨Subtype.val, hj.continuous⟩ :=
    ContinuousMap.ext fun z ↦ by change z.1 - 0 = z.1; exact sub_zero z.1
  have hway1 : i₀Map ≫ σMap ≫ subIso.hom =
      c • (localHomologyIsoOfIsOpenEmbedding R hj w₀ n).hom := by
    rw [hσ_sub, Linear.comp_smul]
    congr 1
    change localHomologyMap R i₀ hi₀_pre n ≫ localHomologyMap R subMap hsub_pre n = _
    rw [localHomologyMap_comp, localHomologyIsoOfIsOpenEmbedding_hom]
    exact localHomologyMap_congr R hsub_i0 (fun _ hz ↦ hi₀_pre (hsub_pre hz)) n
  let swW : C(W, E) := ⟨fun z ↦ D.swapMap 0 z.1, (D.swapMap 0).continuous.comp hj.continuous⟩
  have hswW_eq : subMap.comp (swapPairMap.comp i₀) = swW := by
    refine ContinuousMap.ext fun z ↦ ?_
    change (swapFn (w₀, z)).2.1 - (swapFn (w₀, z)).1.1 = D.swapMap 0 z.1
    have hw₀_symm : eW.symm w₀ = (⟨u₀, mem_pathComponent_self u₀⟩,
        ⟨s₀, mem_pathComponent_self s₀⟩) := by
      apply eW.injective
      rw [eW.apply_symm_apply]
      apply Subtype.ext
      change (0 : E) = D.br 0 0
      exact (D.br_self 0).symm
    have h1 : (swapFn (w₀, z)).1.1 = D.br z.1 0 := by
      change D.br ((eW.symm z).1.1.1) ((eW.symm w₀).2.1.1) = D.br z.1 0
      rw [hw₀_symm]
      change D.br (D.br z.1 0) 0 = D.br z.1 0
      exact ((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩).1.2.2
    have h2 : (swapFn (w₀, z)).2.1 = D.br 0 z.1 := by
      change D.br ((eW.symm w₀).1.1.1) ((eW.symm z).2.1.1) = D.br 0 z.1
      rw [hw₀_symm]
      change D.br 0 (D.br 0 z.1) = D.br 0 z.1
      exact ((D.prodChart 0 hr_le).symm ⟨z.1, hW_nbhd z⟩).2.2.2
    rw [h1, h2, D.swapMap_apply_of_dist_le (hW_ball z).le]
  have hswW_pre : swW ⁻¹' ({0} : Set E) ⊆ {w₀} := fun z hz ↦
    Subtype.ext (D.eq_of_swapMap_eq_zero (mem_closedBall.mpr (hW_ball z).le) hz)
  have hswW_idx :
      ((euclideanOrientation n hn).comap hj).localIndex (euclideanOrientation n hn) swW w₀ =
        D.swapIndex hn :=
    localIndex_restrict_opens_of_isolated hn W (D.swapMap 0) h0W
      (fun z hz h0 ↦ D.eq_of_swapMap_eq_zero (mem_closedBall.mpr (hW_ball ⟨z, hz⟩).le)
        (by simpa using h0))
  have hway2 : i₀Map ≫ σMap ≫ subIso.hom =
      (D.swapIndex hn : ℚ) • (localHomologyIsoOfIsOpenEmbedding R hj w₀ n).hom := by
    have hcomp_eq : i₀Map ≫ σMap ≫ subIso.hom = localHomologyMap R swW hswW_pre n := by
      change localHomologyMap R i₀ hi₀_pre n ≫
        localHomologyMap R swapPairMap hswap_pre n ≫ localHomologyMap R subMap hsub_pre n = _
      rw [← Category.assoc, localHomologyMap_comp, localHomologyMap_comp]
      exact localHomologyMap_congr R hswW_eq
        (fun _ hz ↦ hi₀_pre (hswap_pre (hsub_pre hz))) n
    rw [hcomp_eq, localHomologyMap_rat_eq_localIndex_smul hn W swW w₀ (D.swapMap_apply_self 0)
      hswW_pre, hswW_idx]
  have heq_smul : (D.swapIndex hn : ℚ) • 𝟙 (localHomology R ({0} : Set E) n) =
      c • 𝟙 (localHomology R ({0} : Set E) n) := by
    have h := hway2.symm.trans hway1
    have h' := congrArg ((localHomologyIsoOfIsOpenEmbedding R hj w₀ n).inv ≫ ·) h
    simpa [Linear.comp_smul] using h'
  have hc_eq : (D.swapIndex hn : ℚ) = c :=
    (existsUnique_scalar_of_finrank_one hfin0 (c • 𝟙 _)).unique heq_smul.symm rfl
  have hq : ((D.swapIndex hn : ℚ) ^ 2) = 1 := by
    rw [hc_eq, hc_sq]
  exact_mod_cast hq

end SwapMap

end Dynamics
