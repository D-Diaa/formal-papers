module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeFlipPath
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.BilleraLeeRealization
public import PaperLib.Combinatorics.SimplePolytope.GTheorem
import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic

/-!
# Unconditional Necessity and Full Proof of the Polytope $g$-Theorem

This module completes the unconditional McMullen (1993) / Timorin (1999) necessity proof of the
polytope $g$-theorem strictly under standard Lean axioms (`0` `sorry`, `0` custom axioms, `0`
megatheorems):

1. Strong induction on dimension $n \ge 1$ combining normal homotopy to general position
   (`PolytopeHomotopy`), generic-line flip-connectivity across simple active walls to an
   $n$-simplex (`PolytopeFlipPath`), and the low-dimensional base cases (`PolytopeLefschetz`)
   proves the Hodge--Riemann bilinear relations and Hard Lefschetz theorem for every compact
   simple $n$-polytope type in its chamber cone.
2. Hard Lefschetz on the polytope algebra implies injectivity of multiplication by the support
   linear form in degrees $k < \lfloor d / 2 \rfloor$, yielding lower-half monotonicity of the
   $h$-vector and Macaulay's upper bound on first differences via
   `MvPolynomial.hilbertFun_add_one_le_macaulayUpper`.
3. Combining unconditional necessity with the unconditional Billera--Lee sufficiency construction
   (`BilleraLeeRealization`) proves the full biconditional Billera--Lee--Stanley $g$-theorem
   strictly under standard Lean axioms.

## Main results

- `Convex.SimplePolytopeType.satisfiesHodgeRiemann_all`
- `Convex.SimplePolytopeType.satisfiesHardLefschetz_all`
- `GeomHPolytope.IsCompactSimpleHPolytope.isMcMullenFVector_unconditional`
- `GeomHPolytope.billera_lee_stanley_g_theorem_unconditional`
-/

public section

open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace PaperLib.Convex
open PaperLib _root_.Convex

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Section 1: Generic-Line Flip Connectivity and Strong Induction on Dimension -/

private lemma iff_of_locally_constant_finite_walls {P : ℝ → Prop} {W : Finset ℝ}
    (hW_sub : ∀ w ∈ W, w ∈ Set.Ioo (0 : ℝ) 1)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ W →
      ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → (P s ↔ P t))
    (hwall : ∀ w ∈ W, ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → (P (w - ε) ↔ P (w + ε))) :
    P 0 ↔ P 1 := by
  classical
  have hno_walls : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ w ∈ W, w ∉ Set.Icc a b) →
      (P a ↔ P b) := fun a b ha hab hb hdisj ↦ by
    let U₁ : Set ℝ := ⋃ (t ∈ Set.Icc a b) (_ : P t ↔ P a)
      (δ : ℝ) (_ : 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → (P s ↔ P t)),
      Metric.ball t δ
    let U₂ : Set ℝ := ⋃ (t ∈ Set.Icc a b) (_ : ¬ (P t ↔ P a))
      (δ : ℝ) (_ : 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → (P s ↔ P t)),
      Metric.ball t δ
    have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hU₁_iff : ∀ x ∈ Set.Icc a b, x ∈ U₁ → (P x ↔ P a) := fun x hx hxU ↦ by
      simp only [U₁, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hxU
      obtain ⟨t, _, htP, δ, ⟨_, hδP⟩, hxt⟩ := hxU
      exact (hδP x ⟨ha.trans hx.1, hx.2.trans hb⟩ hxt).trans htP
    have hU₂_iff : ∀ x ∈ Set.Icc a b, x ∈ U₂ → ¬ (P x ↔ P a) := fun x hx hxU ↦ by
      simp only [U₂, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hxU
      obtain ⟨t, _, htP, δ, ⟨_, hδP⟩, hxt⟩ := hxU
      exact fun hPa ↦ htP ((hδP x ⟨ha.trans hx.1, hx.2.trans hb⟩ hxt).symm.trans hPa)
    have hcov : Set.Icc a b ⊆ U₁ ∪ U₂ := fun x hx ↦ by
      obtain ⟨δ, hδ, hδP⟩ := hloc x ⟨ha.trans hx.1, hx.2.trans hb⟩ (fun hm ↦ hdisj x hm hx)
      by_cases hxP : P x ↔ P a
      · exact Or.inl (by simp only [U₁, Set.mem_iUnion]; exact ⟨x, hx, hxP, δ, ⟨hδ, hδP⟩,
          Metric.mem_ball_self hδ⟩)
      · exact Or.inr (by simp only [U₂, Set.mem_iUnion]; exact ⟨x, hx, hxP, δ, ⟨hδ, hδP⟩,
          Metric.mem_ball_self hδ⟩)
    have hdisj_U : Set.Icc a b ∩ (U₁ ∩ U₂) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x ⟨hx, h1, h2⟩ ↦ hU₂_iff x hx h2 (hU₁_iff x hx h1)
    have ha_in : a ∈ Set.Icc a b ∩ U₁ := by
      refine ⟨Set.left_mem_Icc.mpr hab, ?_⟩
      obtain ⟨δ, hδ, hδP⟩ :=
        hloc a ⟨ha, hab.trans hb⟩ (fun hm ↦ hdisj a hm (Set.left_mem_Icc.mpr hab))
      simp only [U₁, Set.mem_iUnion]
      exact ⟨a, Set.left_mem_Icc.mpr hab, Iff.rfl, δ, ⟨hδ, hδP⟩, Metric.mem_ball_self hδ⟩
    have hb_in : b ∈ U₁ := by
      by_contra hbnot
      have hbU₂ : b ∈ U₂ := (hcov (Set.right_mem_Icc.mpr hab)).resolve_left hbnot
      obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc (a := a) (b := b) U₁ U₂ hU₁_open hU₂_open hcov
        ⟨a, ha_in⟩ ⟨b, Set.right_mem_Icc.mpr hab, hbU₂⟩
      exact Set.notMem_empty x (hdisj_U ▸ ⟨hx, hx1, hx2⟩)
    exact (hU₁_iff b (Set.right_mem_Icc.mpr hab) hb_in).symm
  have hind : ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → a ∉ W → b ∉ W →
      (W.filter fun w ↦ w ∈ Set.Ioo a b).card = k → (P a ↔ P b) := by
    intro k; induction k with
    | zero =>
      intro a b ha hab hb haW hbW hcard
      refine hno_walls a b ha hab hb fun w hw hmem ↦ ?_
      have hmem' : w ∈ W.filter fun w ↦ w ∈ Set.Ioo a b := Finset.mem_filter.mpr
        ⟨hw, lt_of_le_of_ne hmem.1 (fun h ↦ haW (h ▸ hw)),
          lt_of_le_of_ne hmem.2 (fun h ↦ hbW (h ▸ hw))⟩
      have hpos : 0 < (W.filter fun w ↦ w ∈ Set.Ioo a b).card := Finset.card_pos.mpr ⟨w, hmem'⟩
      omega
    | succ k ih =>
      intro a b ha hab hb haW hbW hcard
      let Wab := W.filter fun w ↦ w ∈ Set.Ioo a b
      have hWab_card : Wab.card = k + 1 := hcard
      have hne : Wab.Nonempty := Finset.card_pos.mp (by omega)
      let w₀ := Wab.min' hne
      have hw₀_mem : w₀ ∈ Wab := Finset.min'_mem Wab hne
      obtain ⟨hw₀W, hw₀_gt, hw₀_lt⟩ := Finset.mem_filter.mp hw₀_mem
      obtain ⟨δ₁, hδ₁, hδ₁P⟩ := hwall w₀ hw₀W
      let Wrest := Wab.erase w₀
      have hgap : ∃ δ₂ > 0, ∀ w ∈ Wrest, w₀ + δ₂ < w := by
        by_cases hre : Wrest.Nonempty
        · let w₁ := Wrest.min' hre
          have hw₁_mem : w₁ ∈ Wrest := Finset.min'_mem Wrest hre
          have hw₁_gt : w₀ < w₁ := lt_of_le_of_ne
            (Finset.min'_le Wab w₁ (Finset.mem_erase.mp hw₁_mem).2)
            (Finset.mem_erase.mp hw₁_mem).1.symm
          exact ⟨(w₁ - w₀) / 2, by linarith, fun w hw ↦ by linarith [Finset.min'_le Wrest w hw]⟩
        · exact ⟨1, zero_lt_one, fun w hw ↦ (hre ⟨w, hw⟩).elim⟩
      obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := hgap
      let ε : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min ((w₀ - a) / 2) ((b - w₀) / 2))
      have hε_pos : 0 < ε :=
        lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      have hε_lt1 : ε < δ₁ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      have hε_lt2 : ε < δ₂ :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
      have ha_lt : a < w₀ - ε := by
        have : ε ≤ (w₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hb_gt : w₀ + ε < b := by
        have : ε ≤ (b - w₀) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
      have hleft : P a ↔ P (w₀ - ε) := hno_walls a (w₀ - ε) ha ha_lt.le (by linarith)
        fun w hw hIcc ↦ by
          have hw_in : w ∈ Wab := Finset.mem_filter.mpr
            ⟨hw, lt_of_le_of_ne hIcc.1 (fun h ↦ haW (h ▸ hw)), by linarith [hIcc.2]⟩
          linarith [Finset.min'_le Wab w hw_in, hIcc.2]
      have hmid : P (w₀ - ε) ↔ P (w₀ + ε) := hδ₁P ε hε_pos hε_lt1
      have hwplus_not : w₀ + ε ∉ W := fun hw ↦ by
        have hmem : w₀ + ε ∈ Wrest := Finset.mem_erase.mpr
          ⟨by linarith, Finset.mem_filter.mpr ⟨hw, by linarith, hb_gt⟩⟩
        linarith [hδ₂_lt _ hmem]
      have hfilt_eq : (W.filter fun w ↦ w ∈ Set.Ioo (w₀ + ε) b) = Wrest := by
        ext w; simp only [Wrest, Wab, Finset.mem_filter, Finset.mem_erase, Set.mem_Ioo]
        exact ⟨fun ⟨hw, h1, h2⟩ ↦ ⟨by linarith, hw, by linarith, h2⟩,
          fun ⟨hne, hw, h1, h2⟩ ↦ ⟨hw, by
            have hmem : w ∈ Wrest := Finset.mem_erase.mpr
              ⟨hne, Finset.mem_filter.mpr ⟨hw, h1, h2⟩⟩
            linarith [hδ₂_lt w hmem], h2⟩⟩
      have hright : P (w₀ + ε) ↔ P b := ih (w₀ + ε) b (by linarith) hb_gt.le hb hwplus_not hbW
        (by rw [hfilt_eq, Finset.card_erase_of_mem hw₀_mem]; omega)
      exact hleft.trans (hmid.trans hright)
  exact hind _ 0 1 le_rfl zero_le_one le_rfl
    (fun h ↦ (lt_irrefl 0 (hW_sub 0 h).1)) (fun h ↦ (lt_irrefl 1 (hW_sub 1 h).2)) rfl

private lemma satisfiesHodgeRiemann_of_genPos_of_facets {n N : ℕ}
    (T : SimplePolytopeType n N) (hn : 3 ≤ n)
    {h₀ : Fin N → ℝ} (hh₀ : h₀ ∈ T.cone) (hh₀_pos : ∀ i : Fin N, 0 < h₀ i)
    (hgp : GenPosNormals T.normals)
    (hIH : ∀ (M : ℕ) (S : SimplePolytopeType (n - 1) M) {g : Fin M → ℝ},
      g ∈ S.cone → (SatisfiesHodgeRiemann S) g) :
    (SatisfiesHodgeRiemann T) h₀ := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let u := T.normals
  have hu_norm : ∀ i, ‖u i‖ = 1 := T.norm_normals
  have hHL_all : ∀ (M : ℕ) (T' : SimplePolytopeType n M) {h : Fin M → ℝ},
      h ∈ T'.cone → (SatisfiesHardLefschetz T') h := fun M T' h hh ↦
    (satisfiesHardLefschetz_of_facets_hodgeRiemann T') hn2 hh fun r ↦
      hIH _ (T'.facetType hn2 r) (T'.facetHeightMap_mem_cone hn2 r hh)
  have hcomp_all : ∀ h : Fin N → ℝ, IsCompact (halfspacePolytope u h) :=
    isCompact_halfspacePolytope_of_pos_compact hh₀_pos (T.isCompact_halfspacePolytope hh₀)
  obtain ⟨T_s, ι_s, hι_s_inj, hT_s_norm, h_s, hh_s_pos, hh_s_cone, hh_s_slack, hT_s_HR⟩ :=
    exists_simplex_hodgeRiemann_of_genPos T hn2 hh₀ hh₀_pos hgp
  let Circuits : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun C : Finset (Fin N) ↦ C.card = n + 1
  let αC : Circuits → (Fin N → ℝ) := fun C ↦
    (exists_circuit_coeffs hgp (Finset.mem_filter.mp C.2).2).choose
  have hαC_spec : ∀ C : Circuits,
      (∀ i ∈ C.1, αC C i ≠ 0) ∧ (∀ j ∉ C.1, αC C j = 0) ∧ ∑ i ∈ C.1, αC C i • u i = 0 :=
    fun C ↦ (exists_circuit_coeffs hgp (Finset.mem_filter.mp C.2).2).choose_spec
  have hLC_ne : ∀ C : Circuits, circuitLM (αC C) ≠ 0 := fun C ↦
    circuitLM_ne_zero (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp C.2).2]; omega))
      (hαC_spec C).1
  have hpos_open : IsOpen {h : Fin N → ℝ | ∀ i : Fin N, 0 < h i} := by
    have heq : {h : Fin N → ℝ | ∀ i : Fin N, 0 < h i} =
        ⋂ i : Fin N, (fun h : Fin N → ℝ ↦ h i) ⁻¹' Set.Ioi 0 := by ext h; simp
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  obtain ⟨h₀', ⟨hh₀'_cone, hh₀'_pos⟩, hh₀'_off⟩ :=
    exists_mem_open_forall_ne_zero (T.isOpen_cone.inter hpos_open) ⟨h₀, hh₀, hh₀_pos⟩
      (fun C : Circuits ↦ circuitLM (αC C)) hLC_ne
  let U₁ : Set (Fin N → ℝ) :=
    {h | ∀ i, 0 < h i} ∩ {h | (h ∘ ι_s) ∈ T_s.cone} ∩
      ⋂ I : T_s.vertices, ⋂ j : Fin N,
        if j ∈ I.1.image ι_s then Set.univ
        else {h | ⟪T_s.vertexPoint I.1 (h ∘ ι_s), u j⟫ < h j}
  have hU₁_open : IsOpen U₁ := by
    refine (hpos_open.inter (T_s.isOpen_cone.preimage
      (continuous_pi fun r ↦ continuous_apply (ι_s r)))).inter
      (isOpen_iInter_of_finite fun I ↦ isOpen_iInter_of_finite fun j ↦ ?_)
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt (((T_s.continuous_vertexPoint I.1).comp
        (continuous_pi fun r ↦ continuous_apply (ι_s r))).inner continuous_const)
          (continuous_apply j)
  have hh_s_U₁ : h_s ∈ U₁ := by
    refine ⟨⟨hh_s_pos, hh_s_cone⟩, Set.mem_iInter.mpr fun I ↦ Set.mem_iInter.mpr fun j ↦ ?_⟩
    split_ifs with hj
    · trivial
    · exact hh_s_slack I.1 I.2 j hj
  let Pair := {p : Circuits × Circuits // p.1 ≠ p.2}
  let fam : Sum Circuits Pair → ((Fin N → ℝ) →ₗ[ℝ] ℝ) := Sum.elim
    (fun C ↦ circuitLM (αC C))
    (fun p ↦ (circuitLM (αC p.1.1) h₀') • circuitLM (αC p.1.2) -
      (circuitLM (αC p.1.2) h₀') • circuitLM (αC p.1.1))
  have hfam_ne : ∀ idx, fam idx ≠ 0 := fun idx ↦ by
    cases idx with
    | inl C => exact hLC_ne C
    | inr p =>
      exact circuitLM_pair_ne_zero
        (by rw [(Finset.mem_filter.mp p.1.1.2).2, (Finset.mem_filter.mp p.1.2.2).2])
        (fun heq ↦ p.2 (Subtype.ext heq))
        (hαC_spec p.1.1).2.1 (hαC_spec p.1.2).1 (hαC_spec p.1.2).2.1 (hh₀'_off p.1.1)
  obtain ⟨h₁', ⟨⟨hh₁'_pos, hh₁'_cone⟩, hh₁'_slack_iInter⟩, hh₁'_off⟩ :=
    exists_mem_open_forall_ne_zero hU₁_open ⟨h_s, hh_s_U₁⟩ fam hfam_ne
  have hh₁'_slack : ∀ I ∈ T_s.vertices, ∀ j : Fin N, j ∉ I.image ι_s →
      ⟪T_s.vertexPoint I (h₁' ∘ ι_s), u j⟫ < h₁' j := fun I hI j hj ↦ by
    simpa [hj] using Set.mem_iInter.mp (Set.mem_iInter.mp hh₁'_slack_iInter ⟨I, hI⟩) j
  let γ : ℝ → Fin N → ℝ := fun t ↦ (1 - t) • h₀' + t • h₁'
  have hγ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin N, 0 < γ t i := fun t ht i ↦ by
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simp [hh₀'_pos i]
    · nlinarith [ht.2, hh₀'_pos i, hh₁'_pos i]
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_off_ends : ∀ C : Circuits, circuitLM (αC C) (γ 0) ≠ 0 ∧ circuitLM (αC C) (γ 1) ≠ 0 :=
    fun C ↦ ⟨by simpa [γ] using hh₀'_off C, by simpa [γ, fam] using hh₁'_off (Sum.inl C)⟩
  have hγ_no_pair : ∀ (C₁ C₂ : Circuits), C₁ ≠ C₂ → ∀ t : ℝ,
      ¬ (circuitLM (αC C₁) (γ t) = 0 ∧ circuitLM (αC C₂) (γ t) = 0) :=
    fun C₁ C₂ hne t ⟨h1, h2⟩ ↦ by
      have hdet := hh₁'_off (Sum.inr ⟨(C₁, C₂), hne⟩)
      simp only [fam, Sum.elim_inr, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hdet
      simp only [γ, map_add, map_smul, smul_eq_mul] at h1 h2
      have hA : (1 - t) * (circuitLM (αC C₁) h₀' * circuitLM (αC C₂) h₁' -
          circuitLM (αC C₂) h₀' * circuitLM (αC C₁) h₁') = 0 := by
        calc _ = ((1 - t) * circuitLM (αC C₁) h₀' + t * circuitLM (αC C₁) h₁') *
              circuitLM (αC C₂) h₁' - ((1 - t) * circuitLM (αC C₂) h₀' +
              t * circuitLM (αC C₂) h₁') * circuitLM (αC C₁) h₁' := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hB : t * (circuitLM (αC C₁) h₀' * circuitLM (αC C₂) h₁' -
          circuitLM (αC C₂) h₀' * circuitLM (αC C₁) h₁') = 0 := by
        calc _ = ((1 - t) * circuitLM (αC C₂) h₀' + t * circuitLM (αC C₂) h₁') *
              circuitLM (αC C₁) h₀' - ((1 - t) * circuitLM (αC C₁) h₀' +
              t * circuitLM (αC C₁) h₁') * circuitLM (αC C₂) h₀' := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact hdet (by linarith)
  let wallTime : Circuits → ℝ := fun C ↦
    circuitLM (αC C) h₀' / (circuitLM (αC C) h₀' - circuitLM (αC C) h₁')
  let W : Finset ℝ := (Finset.univ.filter fun C : Circuits ↦
    circuitLM (αC C) h₀' ≠ circuitLM (αC C) h₁' ∧ wallTime C ∈ Set.Ioo (0 : ℝ) 1).image wallTime
  have hmem_W_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ W ↔ ∃ C : Circuits, circuitLM (αC C) (γ t) = 0 := fun t ht ↦ by
    constructor
    · intro htW
      obtain ⟨C, hCf, rfl⟩ := Finset.mem_image.mp htW
      obtain ⟨_, hne, _⟩ := Finset.mem_filter.mp hCf
      refine ⟨C, ?_⟩
      simp only [γ, map_add, map_smul, smul_eq_mul, wallTime]
      have hsub : circuitLM (αC C) h₀' - circuitLM (αC C) h₁' ≠ 0 := sub_ne_zero.mpr hne
      field_simp; ring
    · rintro ⟨C, hC0⟩
      have hne_slope : circuitLM (αC C) h₀' ≠ circuitLM (αC C) h₁' := fun heq ↦ by
        simp only [γ, map_add, map_smul, smul_eq_mul, heq] at hC0
        exact (hγ_off_ends C).2 (by simp only [γ, map_add, map_smul, smul_eq_mul]; linarith)
      have ht_eq : t = wallTime C := by
        simp only [γ, map_add, map_smul, smul_eq_mul] at hC0
        rw [eq_div_iff (sub_ne_zero.mpr hne_slope)]; linarith
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 fun h0 ↦ (hγ_off_ends C).1 (h0 ▸ hC0),
         lt_of_le_of_ne ht.2 fun h1 ↦ (hγ_off_ends C).2 (h1 ▸ hC0)⟩
      exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr
        ⟨Finset.mem_univ C, hne_slope, ht_eq ▸ ht_Ioo⟩, ht_eq.symm⟩
  have hW_sub : ∀ w ∈ W, w ∈ Set.Ioo (0 : ℝ) 1 := fun w hw ↦ by
    obtain ⟨C, hCf, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hCf).2.2
  let P : ℝ → Prop := fun t ↦
    ∃ (M : ℕ) (Tt : SimplePolytopeType n M) (ιt : Fin M → Fin N),
      Function.Injective ιt ∧ (∀ r, Tt.normals r = u (ιt r)) ∧
      Tt.vertices.image (fun I ↦ I.image ιt) = feasibleVerts u (γ t) ∧
      (γ t ∘ ιt) ∈ Tt.cone ∧ (SatisfiesHodgeRiemann Tt) (γ t ∘ ιt)
  have hP_iff_of_type : ∀ {t : ℝ} {M : ℕ} (Tt : SimplePolytopeType n M) (ιt : Fin M → Fin N),
      Function.Injective ιt → (∀ r, Tt.normals r = u (ιt r)) →
      Tt.vertices.image (fun I ↦ I.image ιt) = feasibleVerts u (γ t) →
      (γ t ∘ ιt) ∈ Tt.cone → (P t ↔ (SatisfiesHodgeRiemann Tt) (γ t ∘ ιt)) :=
    fun Tt ιt hιt hut hvt hct ↦
      ⟨fun ⟨_, T', ι', hι', hu', hv', hc', hHR'⟩ ↦
        (satisfiesHodgeRiemann_iff_of_same_image_vertices hn2 T' Tt hι' hιt hu' hut
          (hv'.trans hvt.symm) hc').mp hHR',
       fun hHR ↦ ⟨_, Tt, ιt, hιt, hut, hvt, hct, hHR⟩⟩
  have hndeg_of_notW : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ W →
      ∀ w ∈ halfspacePolytope u (γ t),
        (Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = γ t i).card ≤ n := fun t ht htW w _ ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hgt
    let C' : Circuits := ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hCcard⟩⟩
    exact htW ((hmem_W_iff t ht).mpr ⟨C', (circuitLM_eq_zero_iff hn1 hgp hCcard (hαC_spec C').1
      (hαC_spec C').2.1 (hαC_spec C').2.2 (γ t)).mpr
      ⟨w, fun i hi ↦ (Finset.mem_filter.mp (hCsub hi)).2⟩⟩)
  have hfeasible_eq_of_cone : ∀ {t : ℝ} {M : ℕ} (Tt : SimplePolytopeType n M) (ιt : Fin M → Fin N),
      Function.Injective ιt → (∀ r, Tt.normals r = u (ιt r)) → (γ t ∘ ιt) ∈ Tt.cone →
      (∀ I ∈ Tt.vertices, ∀ j : Fin N, j ∉ I.image ιt →
        ⟪Tt.vertexPoint I (γ t ∘ ιt), u j⟫ < γ t j) →
      Tt.vertices.image (fun I ↦ I.image ιt) = feasibleVerts u (γ t) :=
    fun {t} {M} Tt ιt hιt hut hcone hslack ↦ by
      have hnorm_eq : Tt.normals = u ∘ ιt := funext hut
      have hhp_eq : halfspacePolytope (u ∘ ιt) (γ t ∘ ιt) = halfspacePolytope u (γ t) := by
        refine Set.Subset.antisymm ?_ (fun x hx r ↦ hx (ιt r))
        rw [← hnorm_eq, ((isInCone_iff Tt).mp ((mem_cone_iff Tt).mp hcone)).2.1]
        refine convexHull_min ?_ (convex_halfspacePolytope u (γ t))
        rintro _ ⟨I, hI, rfl⟩ j
        by_cases hj : j ∈ I.image ιt
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
          exact (hut r ▸ Tt.inner_vertexPoint_eq hI (γ t ∘ ιt) hr).le
        · exact (hslack I hI j hj).le
      ext J; simp only [Finset.mem_image, mem_feasibleVerts_iff]
      constructor
      · rintro ⟨I, hI, rfl⟩
        refine ⟨by rw [Finset.card_image_of_injective _ hιt, Tt.card_vertex I hI],
          Tt.vertexPoint I (γ t ∘ ιt), by rw [← hhp_eq, ← hnorm_eq]
                                          exact Tt.vertexPoint_mem_halfspacePolytope hcone hI,
          fun i hi ↦ by obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
                        exact hut r ▸ Tt.inner_vertexPoint_eq hI (γ t ∘ ιt) hr, hslack I hI⟩
      · rintro ⟨hJc, x, hxP, hxJ, _⟩
        have hx_hull : x ∈ convexHull ℝ ((Tt.vertices.image fun I ↦ Tt.vertexPoint I (γ t ∘ ιt) :
            Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [Finset.coe_image, ← ((isInCone_iff Tt).mp ((mem_cone_iff Tt).mp hcone)).2.1,
            hnorm_eq, hhp_eq]; exact hxP
        rw [Finset.convexHull_eq] at hx_hull
        obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
        set Sv := Tt.vertices.image fun I ↦ Tt.vertexPoint I (γ t ∘ ιt)
        obtain ⟨z₀, hz₀, hwz₀⟩ : ∃ z ∈ Sv, 0 < w z := by
          by_contra hno; push Not at hno
          linarith [Finset.sum_eq_zero fun z hz ↦ le_antisymm (hno z hz) (hw0 z hz)]
        obtain ⟨I₀, hI₀, rfl⟩ := Finset.mem_image.mp hz₀
        have hsub : J ⊆ I₀.image ιt := fun j hj ↦ by
          by_contra hjI₀
          have hsum_lt : ∑ z ∈ Sv, w z * ⟪z, u j⟫ < ∑ z ∈ Sv, w z * γ t j :=
            Finset.sum_lt_sum (fun z hz ↦ by
              obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz
              have hmem : Tt.vertexPoint I (γ t ∘ ιt) ∈ halfspacePolytope u (γ t) := by
                rw [← hhp_eq, ← hnorm_eq]; exact Tt.vertexPoint_mem_halfspacePolytope hcone hI
              exact mul_le_mul_of_nonneg_left (hmem j) (hw0 _ hz))
              ⟨Tt.vertexPoint I₀ (γ t ∘ ιt), hz₀,
                mul_lt_mul_of_pos_left (hslack I₀ hI₀ j hjI₀) hwz₀⟩
          have hL : ⟪x, u j⟫ = ∑ z ∈ Sv, w z * ⟪z, u j⟫ := by
            rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner]
            exact Finset.sum_congr rfl fun z _ ↦ real_inner_smul_left _ _ _
          rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt; linarith [hxJ j hj]
        exact ⟨I₀, hI₀, (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ hιt, Tt.card_vertex I₀ hI₀, hJc])).symm⟩
  have hstable_of_ndeg : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      (∀ w ∈ halfspacePolytope u (γ t₀),
        (Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = γ t₀ i).card ≤ n) →
      ∃ δ > 0, ∀ s₁ s₂, |s₁ - t₀| < δ → |s₂ - t₀| < δ → (P s₁ ↔ P s₂) := fun t₀ ht₀ hndeg ↦ by
    obtain ⟨M, Tt, ιt, hιt, hut, _, hcone_t, _, hslack_t⟩ :=
      exists_activeType_of_no_degenerate_pt hn2 hu_norm hgp (hγ_pos t₀ ht₀)
        (hcomp_all (γ t₀)) hndeg
    have hev_cone : ∀ᶠ s in nhds t₀, (γ s ∘ ιt) ∈ Tt.cone :=
      (Tt.isOpen_cone.preimage
        ((continuous_pi fun r ↦ continuous_apply (ιt r)).comp hγ_cont)).mem_nhds hcone_t
    have hev_slack : ∀ᶠ s in nhds t₀,
        ∀ I ∈ Tt.vertices, ∀ j : Fin N, j ∉ I.image ιt →
          ⟪Tt.vertexPoint I (γ s ∘ ιt), u j⟫ < γ s j := by
      rw [Filter.eventually_all]; intro I
      by_cases hI : I ∈ Tt.vertices
      · refine Filter.Eventually.mono (Filter.eventually_all.mpr fun j ↦ ?_) fun s hs _ ↦ hs
        by_cases hj : j ∈ I.image ιt
        · exact Filter.Eventually.of_forall fun _ h ↦ (h hj).elim
        · have hc : Continuous (fun s ↦ ⟪Tt.vertexPoint I (γ s ∘ ιt), u j⟫ - γ s j) :=
            (((Tt.continuous_vertexPoint I).comp
              ((continuous_pi fun r ↦ continuous_apply (ιt r)).comp hγ_cont)).inner
                continuous_const).sub ((continuous_apply j).comp hγ_cont)
          filter_upwards [(hc.continuousAt).eventually
            (gt_mem_nhds (sub_neg.mpr (hslack_t I hI j hj)))] with s hs _ using sub_neg.mp hs
      · exact Filter.Eventually.of_forall fun _ hI' _ _ ↦ (hI hI').elim
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_cone.and hev_slack)
    refine ⟨δ, hδpos, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    obtain ⟨hc1, hsl1⟩ := hδ (by simpa [Real.dist_eq] using hs₁)
    obtain ⟨hc2, hsl2⟩ := hδ (by simpa [Real.dist_eq] using hs₂)
    rw [hP_iff_of_type Tt ιt hιt hut (hfeasible_eq_of_cone Tt ιt hιt hut hc1 hsl1) hc1,
      hP_iff_of_type Tt ιt hιt hut (hfeasible_eq_of_cone Tt ιt hιt hut hc2 hsl2) hc2]
    exact ⟨fun h1 ↦ (satisfiesHodgeRiemann_of_cone_connected Tt) (fun h hh ↦ hHL_all _ Tt hh)
        hc1 h1 hc2,
      fun h2 ↦ (satisfiesHodgeRiemann_of_cone_connected Tt) (fun h hh ↦ hHL_all _ Tt hh)
        hc2 h2 hc1⟩
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ W →
      ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → (P s ↔ P t) := fun t ht htW ↦ by
    obtain ⟨δ, hδ, hstab⟩ := hstable_of_ndeg t ht (hndeg_of_notW t ht htW)
    exact ⟨δ, hδ, fun s _ hs ↦ hstab s t hs (by simp [hδ])⟩
  have hwall : ∀ w ∈ W, ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → (P (w - ε) ↔ P (w + ε)) := fun w hwW ↦ by
    have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := hW_sub w hwW
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
    obtain ⟨C, hCw0⟩ := (hmem_W_iff w hw_Icc).mp hwW
    have hCcard : C.1.card = n + 1 := (Finset.mem_filter.mp C.2).2
    have hC_uniq : ∀ C' : Circuits, circuitLM (αC C') (γ w) = 0 → C' = C := fun C' hC'0 ↦ by
      by_contra hne; exact hγ_no_pair C' C hne w ⟨hC'0, hCw0⟩
    have hslope_ne : circuitLM (αC C) h₁' - circuitLM (αC C) h₀' ≠ 0 := fun h0 ↦ by
      have h1 : circuitLM (αC C) h₀' = circuitLM (αC C) h₁' := by linarith
      simp only [γ, map_add, map_smul, smul_eq_mul, ← h1] at hCw0
      exact hh₀'_off C (by linarith)
    let α : Fin N → ℝ :=
      if circuitLM (αC C) h₁' - circuitLM (αC C) h₀' < 0 then αC C else -αC C
    have hα_ne : ∀ i ∈ C.1, α i ≠ 0 := fun i hi ↦ by
      dsimp only [α]; split_ifs <;> simp [(hαC_spec C).1 i hi]
    have hα_out : ∀ j ∉ C.1, α j = 0 := fun j hj ↦ by
      dsimp only [α]; split_ifs <;> simp [(hαC_spec C).2.1 j hj]
    have hα_dep : ∑ i ∈ C.1, α i • u i = 0 := by
      dsimp only [α]; split_ifs
      · exact (hαC_spec C).2.2
      · simp [(hαC_spec C).2.2]
    have hα_w : circuitLM α (γ w) = 0 := by
      dsimp only [α]; split_ifs
      · exact hCw0
      · change ∑ i, (-αC C i) * γ w i = 0
        simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact hCw0
    have hα_slope_neg : circuitLM α h₁' - circuitLM α h₀' < 0 := by
      dsimp only [α]; split_ifs with h
      · exact h
      · have hgt : 0 < circuitLM (αC C) h₁' - circuitLM (αC C) h₀' :=
          lt_of_le_of_ne (not_lt.mp h) hslope_ne.symm
        have hneg : ∀ h', circuitLM (-αC C) h' = -circuitLM (αC C) h' := fun h' ↦ by
          change ∑ i, (-αC C i) * h' i =
            -(∑ i, αC C i * h' i); simp [neg_mul, Finset.sum_neg_distrib]
        rw [hneg, hneg]; linarith
    have hα_t : ∀ t : ℝ, circuitLM α (γ t) = (t - w) * (circuitLM α h₁' - circuitLM α h₀') :=
      fun t ↦ by
        have hw' := hα_w; simp only [γ, map_add, map_smul, smul_eq_mul] at hw' ⊢; linarith
    obtain ⟨x_star, hx_star⟩ :=
      (circuitLM_eq_zero_iff hn1 hgp hCcard hα_ne hα_out hα_dep (γ w)).mp hα_w
    by_cases hx_mem : x_star ∈ halfspacePolytope u (γ w)
    · have hx_out : ∀ j ∉ C.1, ⟪x_star, u j⟫ < γ w j := fun j hj ↦
        lt_of_le_of_ne (hx_mem j) fun heq ↦ by
          obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < C.1.card)
          let C' : Finset (Fin N) := insert j (C.1.erase k)
          have hC'card : C'.card = n + 1 := by
            rw [Finset.card_insert_of_notMem (fun h ↦ hj (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hk, hCcard]; omega
          let C'sub : Circuits := ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'card⟩⟩
          have h0 : circuitLM (αC C'sub) (γ w) = 0 :=
            (circuitLM_eq_zero_iff hn1 hgp hC'card (hαC_spec C'sub).1 (hαC_spec C'sub).2.1
              (hαC_spec C'sub).2.2 (γ w)).mpr ⟨x_star, fun i hi ↦ by
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · exact heq
                · exact hx_star i (Finset.mem_of_mem_erase hi')⟩
          have hCeq : C' = C.1 := congrArg Subtype.val (hC_uniq C'sub h0)
          exact hj (hCeq ▸ Finset.mem_insert_self j _)
      let Vext : Finset (Finset (Fin N)) := (feasibleVerts u (γ w)).filter fun I ↦ ¬ I ⊆ C.1
      have hW_other : ∀ᶠ t in nhds w, ∀ w' ∈ W, w' ≠ w → t ≠ w' := by
        have hall : ∀ᶠ t in nhds w, ∀ w' : W, w'.1 ≠ w → t ≠ w'.1 :=
          Filter.eventually_all.mpr fun w' ↦ by
            by_cases hne : w'.1 ≠ w
            · exact (continuousAt_id.eventually_ne hne.symm).mono fun _ ht _ ↦ ht
            · exact Filter.Eventually.of_forall fun _ h ↦ (hne h).elim
        exact hall.mono fun t ht w' hw' hne ↦ ht ⟨w', hw'⟩ hne
      have hI_ev : ∀ᶠ t in nhds w, ∀ I : Finset (Fin N), (hI : I.card = n) →
          (¬ I ⊆ C.1 → (I ∈ feasibleVerts u (γ t) ↔ I ∈ Vext)) ∧
          (I ⊆ C.1 → ∀ j ∉ C.1, ⟪framePointLM hn1 u hI (hgp I hI) (γ t), u j⟫ < γ t j) := by
        rw [Filter.eventually_all]; intro I
        by_cases hIc : I.card = n
        · by_cases hIC : I ⊆ C.1
          · have hall_j : ∀ᶠ t in nhds w, ∀ j ∉ C.1,
                ⟪framePointLM hn1 u hIc (hgp I hIc) (γ t), u j⟫ < γ t j := by
              rw [Filter.eventually_all]; intro j
              by_cases hj : j ∈ C.1
              · exact Filter.Eventually.of_forall fun _ h ↦ (h hj).elim
              · have hxI : framePointLM hn1 u hIc (hgp I hIc) (γ w) = x_star :=
                  (eq_framePointLM_of_inner_eq hn1 u hIc (hgp I hIc)
                    fun i hi ↦ hx_star i (hIC hi)).symm
                have hc : Continuous (fun t ↦
                    ⟪framePointLM hn1 u hIc (hgp I hIc) (γ t), u j⟫ - γ t j) :=
                  (((framePointLM hn1 u hIc (hgp I hIc)).continuous_of_finiteDimensional.comp
                    hγ_cont).inner continuous_const).sub ((continuous_apply j).comp hγ_cont)
                filter_upwards [(hc.continuousAt).eventually
                  (gt_mem_nhds (sub_neg.mpr (by rw [hxI]; exact hx_out j hj)))] with t ht _
                  using sub_neg.mp ht
            exact hall_j.mono fun t ht _ ↦ ⟨fun h ↦ (h hIC).elim, fun _ ↦ ht⟩
          · let xI := framePointLM hn1 u hIc (hgp I hIc) (γ w)
            have hne_out : ∀ j ∉ I, ⟪xI, u j⟫ ≠ γ w j := fun j hj heq ↦ by
              let C' : Finset (Fin N) := insert j I
              have hC'c : C'.card = n + 1 := by rw [Finset.card_insert_of_notMem hj, hIc]
              let C's : Circuits := ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'c⟩⟩
              have h0 : circuitLM (αC C's) (γ w) = 0 :=
                (circuitLM_eq_zero_iff hn1 hgp hC'c (hαC_spec C's).1 (hαC_spec C's).2.1
                  (hαC_spec C's).2.2 (γ w)).mpr ⟨xI, fun i hi ↦ by
                    rcases Finset.mem_insert.mp hi with rfl | hi'
                    · exact heq
                    · exact inner_framePointLM_eq hn1 u hIc (hgp I hIc) (γ w) hi'⟩
              have hCeq : C' = C.1 := congrArg Subtype.val (hC_uniq C's h0)
              exact hIC (hCeq ▸ Finset.subset_insert j I)
            by_cases hI_in : I ∈ Vext
            · have hsl : ∀ j ∉ I, ⟪xI, u j⟫ < γ w j := fun j hj ↦ by
                obtain ⟨_, y, _, hyI, hy_out⟩ :=
                  mem_feasibleVerts_iff.mp (Finset.mem_filter.mp hI_in).1
                dsimp only [xI]
                rw [← eq_framePointLM_of_inner_eq hn1 u hIc (hgp I hIc) hyI]; exact hy_out j hj
              have hall_j : ∀ᶠ t in nhds w, ∀ j ∉ I,
                  ⟪framePointLM hn1 u hIc (hgp I hIc) (γ t), u j⟫ < γ t j := by
                rw [Filter.eventually_all]; intro j
                by_cases hj : j ∈ I
                · exact Filter.Eventually.of_forall fun _ h ↦ (h hj).elim
                · have hc : Continuous (fun t ↦
                      ⟪framePointLM hn1 u hIc (hgp I hIc) (γ t), u j⟫ - γ t j) :=
                    (((framePointLM hn1 u hIc (hgp I hIc)).continuous_of_finiteDimensional.comp
                      hγ_cont).inner continuous_const).sub ((continuous_apply j).comp hγ_cont)
                  filter_upwards [(hc.continuousAt).eventually
                    (gt_mem_nhds (sub_neg.mpr (hsl j hj)))] with t ht _ using sub_neg.mp ht
              filter_upwards [hall_j] with t ht _
              refine ⟨fun _ ↦ ⟨fun _ ↦ hI_in, fun _ ↦ mem_feasibleVerts_iff.mpr
                ⟨hIc, framePointLM hn1 u hIc (hgp I hIc) (γ t), fun j ↦ by
                  by_cases hj : j ∈ I
                  · exact (inner_framePointLM_eq hn1 u hIc (hgp I hIc) (γ t) hj).le
                  · exact (ht j hj).le,
                fun i hi ↦ inner_framePointLM_eq hn1 u hIc (hgp I hIc) (γ t) hi, ht⟩⟩,
                fun h ↦ (hIC h).elim⟩
            · have hex_gt : ∃ j ∉ I, γ w j < ⟪xI, u j⟫ := by
                by_contra hno; push Not at hno
                have hsl : ∀ j ∉ I, ⟪xI, u j⟫ < γ w j := fun j hj ↦
                  lt_of_le_of_ne (hno j hj) (hne_out j hj)
                exact hI_in (Finset.mem_filter.mpr ⟨mem_feasibleVerts_iff.mpr
                  ⟨hIc, xI, fun j ↦ by
                    by_cases hj : j ∈ I
                    · exact (inner_framePointLM_eq hn1 u hIc (hgp I hIc) (γ w) hj).le
                    · exact (hsl j hj).le,
                  fun i hi ↦ inner_framePointLM_eq hn1 u hIc (hgp I hIc) (γ w) hi, hsl⟩, hIC⟩)
              obtain ⟨j₀, hj₀I, hj₀_gt⟩ := hex_gt
              have hc : Continuous (fun t ↦
                  ⟪framePointLM hn1 u hIc (hgp I hIc) (γ t), u j₀⟫ - γ t j₀) :=
                (((framePointLM hn1 u hIc (hgp I hIc)).continuous_of_finiteDimensional.comp
                  hγ_cont).inner continuous_const).sub ((continuous_apply j₀).comp hγ_cont)
              filter_upwards [(hc.continuousAt).eventually
                (lt_mem_nhds (sub_pos.mpr hj₀_gt))] with t ht _
              refine ⟨fun _ ↦ ⟨fun htI ↦ ?_, fun h ↦ (hI_in h).elim⟩, fun h ↦ (hIC h).elim⟩
              obtain ⟨_, y, hyP, hyI, _⟩ := mem_feasibleVerts_iff.mp htI
              have hy_eq := eq_framePointLM_of_inner_eq hn1 u hIc (hgp I hIc) hyI
              linarith [hy_eq ▸ hyP j₀, sub_pos.mp ht]
        · exact Filter.Eventually.of_forall fun _ hI ↦ (hIc hI).elim
      obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hW_other.and hI_ev)
      let δ := min δ₀ (min w (1 - w))
      have hδpos : 0 < δ := lt_min hδ₀pos (lt_min hw_Ioo.1 (sub_pos.mpr hw_Ioo.2))
      have hside_verts : ∀ (t : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
          dist t w < δ₀ → 0 < sgn * circuitLM α (γ t) →
          feasibleVerts u (γ t) = Vext ∪ (C.1.filter fun i ↦ 0 < sgn * α i).image (C.1.erase ·) :=
        fun t sgn hsgn hdt hsgn_pos ↦ by
          obtain ⟨_, hI_t⟩ := hδ₀ hdt
          ext I; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          by_cases hIC : I ⊆ C.1
          · have hnotV : I ∉ Vext := fun h ↦ (Finset.mem_filter.mp h).2 hIC
            simp only [hnotV, false_or]
            constructor
            · intro hI_f
              obtain ⟨hIc, y, _, hyI, hy_out⟩ := mem_feasibleVerts_iff.mp hI_f
              have hdiff_c : (C.1 \ I).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIC, hCcard, hIc]; omega
              obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hdiff_c
              have hkC : k ∈ C.1 := (Finset.mem_sdiff.mp (hk_eq ▸ Finset.mem_singleton_self k)).1
              have hkI : k ∉ I := (Finset.mem_sdiff.mp (hk_eq ▸ Finset.mem_singleton_self k)).2
              have hIeq : I = C.1.erase k := by
                ext i; constructor
                · intro hi; exact Finset.mem_erase.mpr ⟨fun h ↦ hkI (h ▸ hi), hIC hi⟩
                · intro hi; obtain ⟨hne, hiC⟩ := Finset.mem_erase.mp hi
                  by_contra hiI
                  have : i ∈ C.1 \ I := Finset.mem_sdiff.mpr ⟨hiC, hiI⟩
                  rw [hk_eq, Finset.mem_singleton] at this; exact hne this
              have hident : α k * (γ t k - ⟪y, u k⟫) = circuitLM α (γ t) := by
                rw [circuitLM_eq_sum_on_support hα_out, ← Finset.add_sum_erase C.1 _ hkC]
                have h0 : ⟪y, ∑ i ∈ C.1, α i • u i⟫ = 0 := by rw [hα_dep, inner_zero_right]
                rw [inner_sum, ← Finset.add_sum_erase C.1 _ hkC, real_inner_smul_right] at h0
                have her : ∑ i ∈ C.1.erase k, ⟪y, α i • u i⟫ = ∑ i ∈ C.1.erase k, α i * γ t i :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    rw [real_inner_smul_right, hyI i (hIeq ▸ hi)]
                rw [her] at h0; linarith
              have hmul : (sgn * α k) * (γ t k - ⟪y, u k⟫) = sgn * circuitLM α (γ t) := by
                rw [← hident]; ring
              exact ⟨k, ⟨hkC, by nlinarith [hy_out k hkI]⟩, hIeq.symm⟩
            · rintro ⟨k, ⟨hkC, hαk⟩, rfl⟩
              have hIc : (C.1.erase k).card = n := by
                rw [Finset.card_erase_of_mem hkC, hCcard]; omega
              let y := framePointLM hn1 u hIc (hgp _ hIc) (γ t)
              have hident : α k * (γ t k - ⟪y, u k⟫) = circuitLM α (γ t) := by
                rw [circuitLM_eq_sum_on_support hα_out, ← Finset.add_sum_erase C.1 _ hkC]
                have h0 : ⟪y, ∑ i ∈ C.1, α i • u i⟫ = 0 := by rw [hα_dep, inner_zero_right]
                rw [inner_sum, ← Finset.add_sum_erase C.1 _ hkC, real_inner_smul_right] at h0
                have her : ∑ i ∈ C.1.erase k, ⟪y, α i • u i⟫ = ∑ i ∈ C.1.erase k, α i * γ t i :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    rw [real_inner_smul_right, inner_framePointLM_eq hn1 u hIc (hgp _ hIc) (γ t) hi]
                rw [her] at h0; linarith
              have hmul : (sgn * α k) * (γ t k - ⟪y, u k⟫) = sgn * circuitLM α (γ t) := by
                rw [← hident]; ring
              have hy_k : ⟪y, u k⟫ < γ t k := by nlinarith
              have hy_out : ∀ j ∉ C.1.erase k, ⟪y, u j⟫ < γ t j := fun j hj ↦ by
                by_cases hjk : j = k
                · exact hjk ▸ hy_k
                · exact (hI_t (C.1.erase k) hIc).2 (Finset.erase_subset k C.1) j
                    fun hjC ↦ hj (Finset.mem_erase.mpr ⟨hjk, hjC⟩)
              exact mem_feasibleVerts_iff.mpr ⟨hIc, y, fun j ↦ by
                by_cases hj : j ∈ C.1.erase k
                · exact (inner_framePointLM_eq hn1 u hIc (hgp _ hIc) (γ t) hj).le
                · exact (hy_out j hj).le,
                fun i hi ↦ inner_framePointLM_eq hn1 u hIc (hgp _ hIc) (γ t) hi, hy_out⟩
          · have hnotC : ¬ ∃ k, (k ∈ C.1 ∧ 0 < sgn * α k) ∧ C.1.erase k = I :=
              fun ⟨k, _, heq⟩ ↦ hIC (heq ▸ Finset.erase_subset k C.1)
            simp only [hnotC, or_false]
            by_cases hIc : I.card = n
            · exact (hI_t I hIc).1 hIC
            · exact ⟨fun h ↦ (hIc (mem_feasibleVerts_iff.mp h).1).elim,
                fun h ↦ (hIc (mem_feasibleVerts_iff.mp (Finset.mem_filter.mp h).1).1).elim⟩
      refine ⟨δ, hδpos, fun ε hε0 hεδ ↦ ?_⟩
      have hdm : dist (w - ε) w < δ₀ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]
        exact hεδ.trans_le (min_le_left _ _)
      have hdp : dist (w + ε) w < δ₀ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
        exact hεδ.trans_le (min_le_left _ _)
      have htm_Icc : w - ε ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [min_le_right δ₀ (min w (1 - w)), min_le_left w (1 - w)],
          by linarith [hw_Ioo.2]⟩
      have htp_Icc : w + ε ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hw_Ioo.1],
          by linarith [min_le_right δ₀ (min w (1 - w)), min_le_right w (1 - w)]⟩
      have htm_notW : w - ε ∉ W := fun hw' ↦ (hδ₀ hdm).1 (w - ε) hw' (by linarith) rfl
      have htp_notW : w + ε ∉ W := fun hw' ↦ (hδ₀ hdp).1 (w + ε) hw' (by linarith) rfl
      obtain ⟨Mm, Tm, ιm, hιm, hum, hvm_f, hcm, _, _⟩ :=
        exists_activeType_of_no_degenerate_pt hn2 hu_norm hgp (hγ_pos (w - ε) htm_Icc)
          (hcomp_all (γ (w - ε))) (hndeg_of_notW (w - ε) htm_Icc htm_notW)
      obtain ⟨Mp, Tp, ιp, hιp, hup, hvp_f, hcp, _, _⟩ :=
        exists_activeType_of_no_degenerate_pt hn2 hu_norm hgp (hγ_pos (w + ε) htp_Icc)
          (hcomp_all (γ (w + ε))) (hndeg_of_notW (w + ε) htp_Icc htp_notW)
      have hα_m : 0 < circuitLM α (γ (w - ε)) := by rw [hα_t]; nlinarith
      have hα_p : circuitLM α (γ (w + ε)) < 0 := by rw [hα_t]; nlinarith
      have hVm_eq : feasibleVerts u (γ (w - ε)) =
          Vext ∪ (C.1.filter fun i ↦ 0 < α i).image (C.1.erase ·) := by
        simpa [one_mul] using hside_verts (w - ε) 1 (Or.inl rfl) hdm (by linarith)
      have hVp_eq : feasibleVerts u (γ (w + ε)) =
          Vext ∪ (C.1.filter fun i ↦ α i < 0).image (C.1.erase ·) := by
        have h1 := hside_verts (w + ε) (-1) (Or.inr rfl) hdp (by linarith)
        simpa [neg_one_mul, Left.neg_pos_iff] using h1
      have hseg_helper : ∀ {M : ℕ} (T' : SimplePolytopeType n M) (ι' : Fin M → Fin N)
          (hι' : Function.Injective ι') (hu' : ∀ r, T'.normals r = u (ι' r))
          (hc' : (γ (w - ε) ∘ ι') ∈ T'.cone ∨ (γ (w + ε) ∘ ι') ∈ T'.cone)
          (hcone_ne : T'.cone.Nonempty) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
          (hv' : T'.vertices.image (fun I ↦ I.image ι') =
            Vext ∪ (C.1.filter fun i ↦ 0 < sgn * α i).image (C.1.erase ·)),
          ∀ s ∈ Set.Ico (0 : ℝ) 1,
            ((1 - s) • γ (w - sgn * ε) + s • γ w) ∘ ι' ∈ T'.cone :=
        fun T' ι' hι' hu' _ hne sgn hsgn hv' s hs ↦ by
          have hparam : (1 - s) • γ (w - sgn * ε) + s • γ w = γ (w - (1 - s) * sgn * ε) := by
            ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hparam]
          have hds : dist (w - (1 - s) * sgn * ε) w < δ₀ := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul,
              abs_of_pos (sub_pos.mpr hs.2), abs_of_pos hε0]
            have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            rw [habs, mul_one]
            calc (1 - s) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith [hs.1]) hε0.le
              _ < δ := by linarith
              _ ≤ δ₀ := min_le_left _ _
          have hsgn_pos : 0 < sgn * circuitLM α (γ (w - (1 - s) * sgn * ε)) := by
            rw [hα_t]
            have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            have h1 : sgn * ((w - (1 - s) * sgn * ε - w) *
                (circuitLM α h₁' - circuitLM α h₀')) =
                -(1 - s) * ε * (circuitLM α h₁' - circuitLM α h₀') := by
              calc _ = -((sgn * sgn) * (1 - s) * ε * (circuitLM α h₁' - circuitLM α h₀')) := by ring
                _ = _ := by rw [hsq]; ring
            rw [h1]
            have h1se : 0 < (1 - s) * ε := mul_pos (sub_pos.mpr hs.2) hε0
            nlinarith [hα_slope_neg]
          have hs_V := hside_verts (w - (1 - s) * sgn * ε) sgn hsgn hds hsgn_pos
          refine T'.isInCone_of_strictSlack (T'.normalFan_complete hne) fun I hI r hr ↦ ?_
          have hI_in : I.image ι' ∈ feasibleVerts u (γ (w - (1 - s) * sgn * ε)) := by
            rw [hs_V, ← hv']; exact Finset.mem_image_of_mem _ hI
          obtain ⟨_, x, _, hxI, hx_out'⟩ := mem_feasibleVerts_iff.mp hI_in
          have hx_eq : x = T'.vertexPoint I (γ (w - (1 - s) * sgn * ε) ∘ ι') :=
            T'.eq_vertexPoint_of_inner_eq hI fun r' hr' ↦ by
              rw [hu' r']; exact hxI (ι' r') (Finset.mem_image_of_mem ι' hr')
          rw [← hx_eq, hu' r]
          exact hx_out' (ι' r) fun hmem ↦ by
            obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hmem; exact hr (hι' heq ▸ hr')
      have hsegm : ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 - s) • γ (w - ε) + s • γ w) ∘ ιm ∈ Tm.cone := by
        simpa [one_mul] using hseg_helper Tm ιm hιm hum (Or.inl hcm) ⟨_, hcm⟩ 1 (Or.inl rfl)
          (by simpa [one_mul] using hvm_f.trans hVm_eq)
      have hsegp : ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 - s) • γ (w + ε) + s • γ w) ∘ ιp ∈ Tp.cone := by
        simpa [neg_one_mul, sub_neg_eq_add] using hseg_helper Tp ιp hιp hup (Or.inr hcp) ⟨_, hcp⟩
          (-1) (Or.inr rfl) (by simpa [neg_one_mul, Left.neg_pos_iff] using hvp_f.trans hVp_eq)
      rw [hP_iff_of_type Tm ιm hιm hum hvm_f hcm, hP_iff_of_type Tp ιp hιp hup hvp_f hcp]
      exact satisfiesHodgeRiemann_iff_across_active_wall hn Tm Tp hgp hιm hιp hum hup hCcard
        hα_ne hα_out hα_dep (hγ_pos w hw_Icc) hx_star hx_out hα_m hα_w hα_p
        (Finset.filter_subset _ _) (hvm_f.trans hVm_eq) (hvp_f.trans hVp_eq) hvm_f hvp_f
        hcm hcp hsegm hsegp hIH
    · have hndeg_w : ∀ y ∈ halfspacePolytope u (γ w),
          (Finset.univ.filter fun i : Fin N ↦ ⟪y, u i⟫ = γ w i).card ≤ n := fun y hy ↦ by
        by_contra hgt; push Not at hgt
        obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hgt
        let C's : Circuits := ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'card⟩⟩
        have h0 : circuitLM (αC C's) (γ w) = 0 :=
          (circuitLM_eq_zero_iff hn1 hgp hC'card (hαC_spec C's).1 (hαC_spec C's).2.1
            (hαC_spec C's).2.2 (γ w)).mpr ⟨y, fun i hi ↦ (Finset.mem_filter.mp (hC'sub hi)).2⟩
        have hCeq : C' = C.1 := congrArg Subtype.val (hC_uniq C's h0)
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < C.1.card)
        have hIc : (C.1.erase k).card = n := by rw [Finset.card_erase_of_mem hk, hCcard]; omega
        have hy_eq : y = x_star := by
          rw [eq_framePointLM_of_inner_eq hn1 u hIc (hgp _ hIc)
              (fun i hi ↦
                (Finset.mem_filter.mp (hC'sub (hCeq.symm ▸ Finset.mem_of_mem_erase hi))).2),
            eq_framePointLM_of_inner_eq hn1 u hIc (hgp _ hIc)
              (fun i hi ↦ hx_star i (Finset.mem_of_mem_erase hi))]
        exact hx_mem (hy_eq ▸ hy)
      obtain ⟨δ, hδ, hstab⟩ := hstable_of_ndeg w hw_Icc hndeg_w
      refine ⟨δ, hδ, fun ε hε0 hεδ ↦ hstab (w - ε) (w + ε)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hεδ)
        (by rw [add_sub_cancel_left, abs_of_pos hε0]; exact hεδ)⟩
  have hP01 : P 0 ↔ P 1 := iff_of_locally_constant_finite_walls hW_sub hloc hwall
  have hP1 : P 1 := by
    have hγ1 : γ 1 = h₁' := by ext i; simp [γ]
    refine ⟨n + 1, T_s, ι_s, hι_s_inj, hT_s_norm,
      hfeasible_eq_of_cone T_s ι_s hι_s_inj hT_s_norm (by rw [hγ1]; exact hh₁'_cone)
        (by rw [hγ1]; exact hh₁'_slack),
      by rw [hγ1]; exact hh₁'_cone, ?_⟩
    rw [hγ1]
    exact (satisfiesHodgeRiemann_of_cone_connected T_s) (fun h hh ↦ hHL_all _ T_s hh)
      hh_s_cone hT_s_HR hh₁'_cone
  have hγ0 : γ 0 = h₀' := by ext i; simp [γ]
  have hT_HR_h₀' : (SatisfiesHodgeRiemann T) h₀' := by
    have hT_v : T.vertices.image (fun I ↦ I.image id) = feasibleVerts u (γ 0) :=
      hfeasible_eq_of_cone T id Function.injective_id (fun _ ↦ rfl)
        (by simpa [hγ0] using hh₀'_cone) fun I hI j hj ↦ by
          rw [hγ0]
          exact ((isInCone_iff T).mp ((mem_cone_iff T).mp hh₀'_cone)).1 I hI j (by simpa using hj)
    simpa [hγ0] using (hP_iff_of_type T id Function.injective_id (fun _ ↦ rfl) hT_v
      (by simpa [hγ0] using hh₀'_cone)).mp (hP01.mpr hP1)
  exact (satisfiesHodgeRiemann_of_cone_connected T) (fun h hh ↦ hHL_all _ T hh)
    hh₀'_cone hT_HR_h₀' hh₀

/-- **McMullen--Timorin Hodge--Riemann Theorem (Unconditional)**: every compact simple
`n`-polytope type (`1 ≤ n`) satisfies the Hodge--Riemann bilinear relations at every support vector
in its chamber cone, strictly under standard Lean axioms. -/
theorem satisfiesHodgeRiemann_all {n N : ℕ} (hn : 1 ≤ n) (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) : (SatisfiesHodgeRiemann T) h := by
  induction n using Nat.strongRecOn generalizing N with
  | ind n ih =>
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl
      · exact (satisfiesHodgeRiemann_dim_one T) hh
      · exact (satisfiesHodgeRiemann_dim_two T) hh
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨x₀, hx₀⟩ := ((isInCone_iff T).mp ((mem_cone_iff T).mp hh)).2.2
      have hx₀_lt : ∀ i : Fin N, ⟪x₀, T.normals i⟫ < h i :=
        T.mem_interior_halfspacePolytope_iff.mp hx₀
      let h₀ : Fin N → ℝ := h + translationVecLM T.normals (-x₀)
      have hh₀_pos : ∀ i : Fin N, 0 < h₀ i := fun i ↦ by
        simp only [h₀, Pi.add_apply, translationVecLM_apply, inner_neg_left]; linarith [hx₀_lt i]
      have hh₀_cone : h₀ ∈ T.cone := T.add_translationVecLM_mem_cone hh (-x₀)
      have hdiff : h - h₀ ∈ translationSubspace T.normals :=
        ⟨x₀, by ext i; simp [h₀, translationVecLM_apply]⟩
      refine (satisfiesHodgeRiemann_of_sub_mem_translationSubspace T) hn ⟨h, hh⟩ hdiff ?_
      obtain ⟨Ts, hTs0, hTsv, hTscont, hTscone, hTs1_gp⟩ :=
        (exists_normal_homotopy_to_genPos T) hn2 hh₀_cone hh₀_pos
      have hTs0_eq : Ts 0 = T := by
        have hv0 : (Ts 0).vertices = T.vertices := hTsv 0
        cases hT0 : Ts 0 with
        | mk n1 n2 v1 v2 v3 v4 v5 =>
          cases T with
          | mk n1' n2' v1' v2' v3' v4' v5' =>
            simp only [hT0] at hTs0 hv0
            subst hTs0; subst hv0; rfl
      have hIH_prev : ∀ (M : ℕ) (S : SimplePolytopeType (n - 1) M) {g : Fin M → ℝ},
          g ∈ S.cone → (SatisfiesHodgeRiemann S) g := fun M S g hg ↦
        ih (n - 1) (by omega) (by omega) S hg
      have hHL : ∀ s : ℝ, (SatisfiesHardLefschetz (Ts s)) h₀ := fun s ↦
        (satisfiesHardLefschetz_of_facets_hodgeRiemann (Ts s)) hn2 (hTscone s) fun i ↦
          hIH_prev _ ((Ts s).facetType hn2 i) ((Ts s).facetHeightMap_mem_cone hn2 i (hTscone s))
      rw [← hTs0_eq]
      exact (satisfiesHodgeRiemann_iff_of_normal_homotopy Ts hn2 hh₀_pos
        (fun s ↦ by rw [hTsv s, hTsv 0]) hTscont hTscone hHL).mpr
        (satisfiesHodgeRiemann_of_genPos_of_facets (Ts 1) hge (hTscone 1) hh₀_pos hTs1_gp hIH_prev)

/-- **McMullen--Timorin Hard Lefschetz Theorem (Unconditional)**: every compact simple
`n`-polytope type (`1 ≤ n`) satisfies the Hard Lefschetz property at every support vector in its
chamber cone, strictly under standard Lean axioms. -/
theorem satisfiesHardLefschetz_all {n N : ℕ} (hn : 1 ≤ n) (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) : (SatisfiesHardLefschetz T) h :=
  ((satisfiesHodgeRiemann_iff T h).mp (satisfiesHodgeRiemann_all hn T hh)).1

end SimplePolytopeType

end PaperLib.Convex

namespace PaperLib.GeomHPolytope
open PaperLib _root_.GeomHPolytope PaperLib.Convex PaperLib.Convex.SimplePolytopeType

/-! ### Section 2: Unconditional Necessity and Full Biconditional of the Polytope $g$-Theorem -/

private lemma injective_lefschetzMulMap_of_hardLefschetz {d m : ℕ}
    (T : Convex.SimplePolytopeType d (m + 1)) {h : Fin (m + 1) → ℝ}
    (hHL : (SatisfiesHardLefschetz T) h) {k : ℕ} (hk : k < d / 2) :
    Function.Injective ((lefschetzMulMap T) h k) := by
  intro x y hxy
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [(lefschetzMulMap_apply T), (lefschetzMulMap_apply T),
    Submodule.Quotient.eq] at hxy
  have hmem : supportLinearForm h * P.1 -
      supportLinearForm h * Q.1 ∈ (polytopeAnnIdeal T)
        := hxy
  have hL_eq : supportLinearForm h =
      supportLinearFormN h := by
    rw [supportLinearForm_def,
      supportLinearFormN_def]
  have hpow_mem : (supportLinearFormN h) ^ (d - 2 * k) * P.1 -
      (supportLinearFormN h) ^ (d - 2 * k) * Q.1 ∈
        (polytopeAnnIdeal T) := by
    have h1 : (supportLinearFormN h) ^ (d - 2 * k - 1) *
        (supportLinearForm h * P.1 -
          supportLinearForm h * Q.1) ∈ (polytopeAnnIdeal T) :=
      Ideal.mul_mem_left _ _ hmem
    have hexp : (supportLinearFormN h) ^ (d - 2 * k - 1) *
        (supportLinearForm h * P.1 -
          supportLinearForm h * Q.1) =
        (supportLinearFormN h) ^ (d - 2 * k) * P.1 -
          (supportLinearFormN h) ^ (d - 2 * k) * Q.1 := by
      rw [hL_eq, mul_sub, ← mul_assoc, ← mul_assoc, ← pow_succ,
        show d - 2 * k - 1 + 1 = d - 2 * k by omega]
    rwa [← hexp]
  have hpow_eq : (lefschetzPowMap T) h k (d - 2 * k) (Submodule.Quotient.mk P) =
      (lefschetzPowMap T) h k (d - 2 * k) (Submodule.Quotient.mk Q) := by
    rw [(lefschetzPowMap_apply T), (lefschetzPowMap_apply T),
      Submodule.Quotient.eq]
    exact hpow_mem
  have hmk_eq := ((satisfiesHardLefschetz_iff T h).mp hHL)
    k (by omega) hpow_eq
  rw [Submodule.Quotient.eq] at hmk_eq ⊢
  exact hmk_eq

private lemma isMcMullenFVector_fin_unconditional {N d : ℕ} (hd : 1 ≤ d)
    {P : GeomHPolytope (Fin N) d} (hP : P.IsCompactSimpleHPolytope) :
    CombPolytope.IsMcMullenFVector d (fun k ↦ (P.fVector k : ℤ)) := by
  classical
  let T := (toSimplePolytopeType P) hP
  let h := (toSimplePolytopeSupport P) hP
  have hh : h ∈ T.cone := (toSimplePolytopeSupport_mem_cone P) hP
  have hNpos : 0 < N := by
    obtain ⟨I, hI⟩ := T.vertices_nonempty
    obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [T.card_vertex I hI]; omega : 0 < I.card)
    exact Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  have hHL : (SatisfiesHardLefschetz T) h :=
    satisfiesHardLefschetz_all hd T hh
  have hmcm : ∀ i, CombPolytope.mcmullenG d (fun k ↦ (P.fVector k : ℤ)) i =
      (CombPolytope.mk d P.geomNerve).hVector i := fun i ↦ by
    have hf : (fun k ↦ (P.fVector k : ℤ)) =
        fun k ↦ ((CombPolytope.mk d P.geomNerve).fVector k : ℤ) :=
      funext fun k ↦ by rw [P.fVector_eq_combPolytope k]
    rw [hf]; exact CombPolytope.mcmullenG_fVector_eq_hVector (CombPolytope.mk d P.geomNerve) i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- top_eq_one: f_d = 1
    rw [P.fVector_def d]; simp only [le_rfl, ↓reduceIte, Nat.sub_self]
    have hfilt : (P.geomNerve.filter fun σ : Finset (Fin (m + 1)) ↦ σ.card = 0) = {∅} := by
      ext σ; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
      refine ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨?_, h0⟩⟩
      subst h0
      rw [(mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P) hP]
      obtain ⟨I, hI⟩ := T.vertices_nonempty
      exact ⟨I, hI, Finset.empty_subset I⟩
    rw [hfilt, Finset.card_singleton]; rfl
  · -- pos: 0 < f_k for k < d
    intro k hk
    rw [P.fVector_def k]; simp only [hk.le, ↓reduceIte]
    obtain ⟨I, hI⟩ := T.vertices_nonempty
    obtain ⟨σ, hσI, hσcard⟩ := Finset.exists_subset_card_eq
      (show d - k ≤ I.card by rw [T.card_vertex I hI]; omega)
    have hσ_mem : σ ∈ P.geomNerve.filter fun τ ↦ τ.card = d - k :=
      Finset.mem_filter.mpr
        ⟨((mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P) hP σ).mpr ⟨I, hI, hσI⟩,
         hσcard⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσ_mem⟩)
  · -- symm: Dehn-Sommerville symmetry
    intro i hi
    rw [hmcm i, hmcm (d - i)]
    exact ((IsCompactSimpleHPolytope.hVector_sub_eq hP) (by omega)).symm
  · -- mono: lower-half monotonicity via Hard Lefschetz
    intro i hi
    have hd2 : 2 ≤ d := by omega
    have := finiteDimensional_gradedQuotient
      (m + 1) (polytopeAnnIdeal T) (i + 1)
    rw [hmcm i, hmcm (i +
      1), ← (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector hP) hd2 (by omega),
      ← (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector hP) hd2 (by omega)]
    exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
      (injective_lefschetzMulMap_of_hardLefschetz T hHL hi))
  · -- macaulay: Macaulay upper bound via reduced polytope ideal + Hard Lefschetz
    intro i hi1 hi2
    have hd2 : 2 ≤ d := by omega
    have := finiteDimensional_gradedQuotient
      (m + 1) (polytopeAnnIdeal T) (i - 1 + 1)
    have := finiteDimensional_gradedQuotient
      (m + 1) (polytopeAnnIdeal T) (i + 1)
    have hinj_i := injective_lefschetzMulMap_of_hardLefschetz T hHL hi2
    have hinj_pred := injective_lefschetzMulMap_of_hardLefschetz T hHL (show i - 1 < d / 2 by omega)
    have hred_i1 : MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) (i +
      1) =
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i + 1) -
          MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i :=
      (hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective T) h hinj_i
    have hred_i : MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) i =
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i -
          MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i - 1) := by
      have h1 := (hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective T) h hinj_pred
      rwa [show i - 1 + 1 = i by omega] at h1
    have hmac := (hilbertFun_reducedPolytopeIdeal_add_one_le_macaulayUpper T) h hi1
    rw [hred_i1, hred_i] at hmac
    have hle1 : MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i - 1) ≤
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i := by
      have := LinearMap.finrank_le_finrank_of_injective hinj_pred
      rwa [show i - 1 + 1 = i by omega] at this
    have hle2 : MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i ≤
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i + 1) :=
      LinearMap.finrank_le_finrank_of_injective hinj_i
    rw [hmcm (i + 1), hmcm i, hmcm (i - 1),
      ← (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector hP) hd2 (by omega),
      ← (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector hP) hd2 (by omega),
      ← (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_eq_hVector hP) hd2 (by omega)]
    have hsub_toNat : ((MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i : ℤ) -
        (MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i - 1) : ℤ)).toNat =
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i -
          MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i - 1) := by omega
    rw [hsub_toNat]
    have hcast : ((MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i + 1) -
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i : ℕ) : ℤ) =
        (MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (i + 1) : ℤ) -
          (MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) i : ℤ) :=
            Nat.cast_sub hle2
    rw [← hcast]
    exact Nat.cast_le.mpr hmac

/-- **Unconditional Necessity of the Polytope $g$-Theorem**: the $f$-vector of every compact
simple $H$-polytope `P` in $\mathbb{R}^d$ ($d \ge 1$) on a finite facet set `F` satisfies
McMullen's conditions, strictly under standard Lean axioms. -/
theorem IsCompactSimpleHPolytope.isMcMullenFVector_unconditional {F : Type*} [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    CombPolytope.IsMcMullenFVector d (fun k ↦ (P.fVector k : ℤ)) := by
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let Q : GeomHPolytope (Fin (Fintype.card F)) d :=
    { normal := fun i ↦ P.normal (e i), bound := fun i ↦ P.bound (e i) }
  have hQ_carrier : Q.carrier = P.carrier := by
    ext x; simp only [mem_carrier_iff, Q]
    exact ⟨fun h f ↦ by simpa using h (e.symm f), fun h i ↦ h (e i)⟩
  have hQ_strict : Q.strictInterior = P.strictInterior := by
    ext x; simp only [mem_strictInterior_iff, Q]
    exact ⟨fun h f ↦ by simpa using h (e.symm f), fun h i ↦ h (e i)⟩
  have hQ_faceSet : ∀ σ : Finset (Fin (Fintype.card F)),
      Q.faceSet σ = P.faceSet (σ.map e.toEmbedding) := fun σ ↦ by
    ext x
    simp only [mem_faceSet_iff, hQ_carrier, Finset.mem_map, Equiv.coe_toEmbedding, Q]
    refine and_congr_right fun _ ↦ ⟨fun h f ⟨i, hi, hif⟩ ↦ hif ▸ h i hi,
      fun h i hi ↦ h (e i) ⟨i, hi, rfl⟩⟩
  have hQ_simple : Q.IsCompactSimpleHPolytope := by
    refine ⟨hQ_carrier ▸ hP.isBounded, hQ_strict ▸ hP.interior_nonempty, fun i ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨x, hxP, hact⟩ := hP.irredundant (e i)
      refine ⟨x, hQ_carrier.symm ▸ hxP, Finset.ext fun j ↦ ?_⟩
      simp only [mem_activeFacets_iff, Finset.mem_singleton, Q]
      have hj : e j ∈ P.activeFacets x ↔ e j = e i := by rw [hact]; simp
      simpa [e.injective.eq_iff] using hj
    · rw [hQ_faceSet] at hσ
      have hli := hP.geomSimple (σ.map e.toEmbedding) hσ
      let φ : σ → σ.map e.toEmbedding := fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      exact hli.comp φ fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
  have hQ_fVec : ∀ k ≤ d, (Q.fVector k : ℤ) = (P.fVector k : ℤ) := fun k hk ↦ by
    congr 1
    rw [fVector_def, fVector_def]; simp only [hk, ↓reduceIte]
    refine Finset.card_bij (fun σ _ ↦ σ.map e.toEmbedding) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ heq ↦ Finset.map_injective e.toEmbedding heq) (fun τ hτ ↦ ?_)
    · obtain ⟨hσQ, hcard⟩ := Finset.mem_filter.mp hσ
      rw [mem_geomNerve_iff, hQ_faceSet] at hσQ
      exact Finset.mem_filter.mpr ⟨mem_geomNerve_iff.mpr hσQ, by rwa [Finset.card_map]⟩
    · obtain ⟨hτP, hcard⟩ := Finset.mem_filter.mp hτ
      rw [mem_geomNerve_iff] at hτP
      refine ⟨τ.map e.symm.toEmbedding, Finset.mem_filter.mpr ⟨?_, by rwa [Finset.card_map]⟩,
        by ext x; simp⟩
      rw [mem_geomNerve_iff, hQ_faceSet]
      have hmap : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by ext x; simp
      rwa [hmap]
  exact (CombPolytope.isMcMullenFVector_congr hQ_fVec).mp
    (isMcMullenFVector_fin_unconditional hd hQ_simple)

/-- **Billera--Lee--Stanley--McMullen $g$-Theorem (Unconditional)**: for every $d \ge 1$, an
integer sequence `f : ℕ → ℤ` satisfies McMullen's conditions if and only if there exists a compact
simple $H$-polytope `P` in $\mathbb{R}^d$ whose $f$-vector matches `f` on $0, \dots, d$, strictly
under standard Lean axioms. -/
theorem billera_lee_stanley_g_theorem_unconditional {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℤ) :
    CombPolytope.IsMcMullenFVector d f ↔
      ∃ (m : ℕ) (P : GeomHPolytope (Fin m) d),
        P.IsCompactSimpleHPolytope ∧ ∀ k ≤ d, (P.fVector k : ℤ) = f k :=
  ⟨exists_isCompactSimpleHPolytope_of_isMcMullenFVector_unconditional hd,
   fun ⟨_, _, hP, hf⟩ ↦ (CombPolytope.isMcMullenFVector_congr hf).mp
     (IsCompactSimpleHPolytope.isMcMullenFVector_unconditional hd hP)⟩

/-! ### Section 3: Concrete Non-Degenerate Witnesses -/

/-- Concrete 4-dimensional witness beyond the low-dimensional base cases: the standard 4-simplex
satisfies the Hodge--Riemann bilinear relations and Hard Lefschetz theorem unconditionally. -/
theorem satisfiesHodgeRiemann_stdSimplex_four :
    let hS := isCompactSimpleHPolytope_stdSimplex 4 (by omega)
    (SatisfiesHodgeRiemann ((toSimplePolytopeType (stdSimplex 4)) hS))
      ((toSimplePolytopeSupport (stdSimplex 4)) hS) :=
  satisfiesHodgeRiemann_all (by omega) _
    ((toSimplePolytopeSupport_mem_cone (stdSimplex 4)) _)

/-- Concrete 4-dimensional unconditional witness for the necessity direction of the $g$-theorem on
the standard 4-simplex. -/
theorem isMcMullenFVector_stdSimplex_four_unconditional :
    (stdSimplex 4).IsCompactSimpleHPolytope ∧
      CombPolytope.IsMcMullenFVector 4 (fun k ↦ ((stdSimplex 4).fVector k : ℤ)) :=
  let hS := isCompactSimpleHPolytope_stdSimplex 4 (by omega)
  ⟨hS, IsCompactSimpleHPolytope.isMcMullenFVector_unconditional (by omega) hS⟩

end PaperLib.GeomHPolytope
