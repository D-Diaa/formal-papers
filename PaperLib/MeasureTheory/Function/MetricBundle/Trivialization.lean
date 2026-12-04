module

public import PaperLib.MeasureTheory.Function.MetricBundle.Basic
public import PaperLib.Topology.Compactness.Metacompact

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Order.WellFoundedSet

/-!
# Borel Measurable Trivializations of Metric Bundles over Metacompact Spaces

This module proves that every metric bundle $\pi : E \to \Omega$ over a metacompact topological
space $\Omega$ admits a global Borel measurable, base-preserving, fiberwise-isometric
trivialization $\Psi : E \simeq \Omega \times X$. When the typical fiber $(X, d_X)$ is separable,
this yields:
- automatic measurability of the fiberwise distance function
  (`MetricBundle.isMeasurable_of_metacompactSpace`), and
- an isometric equivalence
  $L^p_{s_0}(\Omega, \mu, E) \simeq_i L^p_{\widehat{s_0}}(\Omega, \mu, X)$
  between the $L^p$-direct integral and the $L^p$-continuum product
  (`MetricBundle.lpDirectIntegralEquivLpContinuumProd`).

The construction refines the open cover of local trivializations to a point-finite open cover
$\{U_i\}$ via `MetacompactSpace.precise_refinement`, stratifies $\Omega$ by the open multiplicity
filtration $G_n = \{z \in \Omega : n \le \#\{i : z \in U_i\}\}$ into the countable Borel partition
$B_n = G_n \setminus G_{n+1}$, and selects a well-ordering minimal chart on each fiber so that
$\Psi$ and $\Psi^{-1}$ restrict to local homeomorphisms on every piece $\pi^{-1}(B_n)$ and
$B_n \times X$.

## Main definitions

- `PaperLib.MeasureTheory.MetricBundle.borelTriv`: chosen global Borel fiberwise-isometric
  trivialization $\Psi : E \simeq \Omega \times X$ over a metacompact base.
- `PaperLib.MeasureTheory.MetricBundle.lpDirectIntegralEquivLpContinuumProd`: isometric equivalence
  $L^p_{s_0}(\Omega, \mu, E) \simeq_i L^p_{\widehat{s_0}}(\Omega, \mu, X)$.

## Main results

- `PaperLib.MeasureTheory.MetricBundle.exists_borelTrivialization`: existence of a global Borel
  fiberwise-isometric trivialization over a metacompact base.
- `PaperLib.MeasureTheory.MetricBundle.borelTriv_fst`,
  `PaperLib.MeasureTheory.MetricBundle.dist_borelTriv_snd`,
  `PaperLib.MeasureTheory.MetricBundle.measurable_borelTriv`,
  `PaperLib.MeasureTheory.MetricBundle.measurable_borelTriv_symm`: API for `borelTriv`.
- `PaperLib.MeasureTheory.MetricBundle.isMeasurable_of_metacompactSpace`: every metric bundle with
  separable typical fiber over a metacompact space is measurable.
- `PaperLib.MeasureTheory.MetricBundle.isMeasurableSection_iff_nullMeasurable_borelTriv_snd`:
  equivalence between $\mu$-measurable sections of $E$ and $\mu$-null-measurable maps
  $\Omega \to X$.

## References

- A. Naor and L. Silberman, *Poincaré inequalities, embeddings, and wild groups*,
  Compos. Math. **147** (2011), 1546–1572, doi:10.1112/s0010437x11005343.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995,
  doi:10.1007/978-1-4612-4190-4.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer, 2007,
  doi:10.1007/978-3-540-34514-5.
-/

public section

open Filter Function Set TopologicalSpace Topology
open _root_.MeasureTheory
open scoped ENNReal MeasureTheory

namespace PaperLib.MeasureTheory

namespace MetricBundle

section MetacompactTrivialization

variable {Ω E X : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [MetricSpace X]

private def restrictLocalTriv (B : MetricBundle Ω E X) {U W : Set Ω} (hUW : U ⊆ W)
    (Φ₀ : B.proj ⁻¹' W ≃ₜ W × X) (hΦ₀_proj : ∀ u, (Φ₀ u).1.1 = B.proj u.1) :
    B.proj ⁻¹' U ≃ₜ U × X where
  toFun := fun u ↦
    (⟨(Φ₀ ⟨u.1, hUW u.2⟩).1.1, by rw [hΦ₀_proj ⟨u.1, hUW u.2⟩]; exact u.2⟩,
      (Φ₀ ⟨u.1, hUW u.2⟩).2)
  invFun := fun p ↦
    ⟨(Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2)).1, by
      have hproj := hΦ₀_proj (Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2))
      rw [Φ₀.apply_symm_apply] at hproj
      change B.proj (Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2)).1 ∈ U
      rw [← hproj]
      exact p.1.2⟩
  left_inv := fun u ↦ by
    apply Subtype.ext
    dsimp only
    have harg : (⟨(Φ₀ ⟨u.1, hUW u.2⟩).1.1, hUW (by rw [hΦ₀_proj]; exact u.2)⟩,
        (Φ₀ ⟨u.1, hUW u.2⟩).2) = Φ₀ ⟨u.1, hUW u.2⟩ := by
      ext <;> rfl
    rw [harg, Φ₀.symm_apply_apply]
  right_inv := fun p ↦ by
    have harg : (⟨(Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2)).1,
        hUW (by
          have hproj := hΦ₀_proj (Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2))
          rw [Φ₀.apply_symm_apply] at hproj
          change B.proj (Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2)).1 ∈ U
          rw [← hproj]; exact p.1.2)⟩ : B.proj ⁻¹' W) =
        Φ₀.symm (⟨p.1.1, hUW p.1.2⟩, p.2) := rfl
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [harg, Φ₀.apply_symm_apply]
    · dsimp only
      rw [harg, Φ₀.apply_symm_apply]
  continuous_toFun := by
    have hinc : Continuous (fun u : B.proj ⁻¹' U ↦ (⟨u.1, hUW u.2⟩ : B.proj ⁻¹' W)) :=
      Continuous.subtype_mk continuous_subtype_val _
    have hcomp : Continuous (fun u : B.proj ⁻¹' U ↦ Φ₀ ⟨u.1, hUW u.2⟩) :=
      Φ₀.continuous.comp hinc
    exact (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_fst.comp hcomp)) _).prodMk
      (continuous_snd.comp hcomp)
  continuous_invFun := by
    have hinc : Continuous (fun p : U × X ↦ ((⟨p.1.1, hUW p.1.2⟩ : W), p.2)) :=
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd
    exact Continuous.subtype_mk (continuous_subtype_val.comp (Φ₀.symm.continuous.comp hinc)) _

private lemma measurable_of_continuous_on_borel_cover {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} {P : ℕ → Set A}
    (hcov : ∀ a : A, ∃ n : ℕ, a ∈ P n)
    (hP_borel : ∀ n : ℕ, @MeasurableSet A (borel A) (P n))
    (hcont : ∀ n : ℕ, Continuous (fun a : P n ↦ f a.1)) :
    @Measurable A B (borel A) (borel B) f := by
  let _ : MeasurableSpace A := borel A
  have : OpensMeasurableSpace A := ⟨le_rfl⟩
  refine measurable_generateFrom fun W hWo ↦ ?_
  have hdec : f ⁻¹' W = ⋃ n : ℕ, (f ⁻¹' W ∩ P n) := by
    ext a
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun ha ↦ let ⟨n, hn⟩ := hcov a; ⟨n, ha, hn⟩, fun ⟨_, ha, _⟩ ↦ ha⟩
  rw [hdec]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hopen_sub : IsOpen ((Subtype.val : P n → A) ⁻¹' (f ⁻¹' W)) := hWo.preimage (hcont n)
  rcases isOpen_induced_iff.mp hopen_sub with ⟨O, hOo, hOeq⟩
  have hinter : f ⁻¹' W ∩ P n = O ∩ P n := by
    ext a
    constructor
    · rintro ⟨haW, haP⟩
      have hmem : (⟨a, haP⟩ : P n) ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact haW
      exact ⟨hmem, haP⟩
    · rintro ⟨haO, haP⟩
      have hmem : (⟨a, haP⟩ : P n) ∈ Subtype.val ⁻¹' (f ⁻¹' W) := by rw [← hOeq]; exact haO
      exact ⟨hmem, haP⟩
  rw [hinter]
  exact hOo.measurableSet.inter (hP_borel n)

/-- **Borel measurable trivialization over metacompact spaces**: every metric bundle
$\pi : E \to \Omega$ over a metacompact space $\Omega$ with typical metric fiber $(X, d_X)$
admits a global bijection $\Psi : E \simeq \Omega \times X$ that preserves base points, is
fiberwise isometric, and is Borel measurable in both directions (for `borel E` and
`borel (Ω × X)`). -/
theorem exists_borelTrivialization [MetacompactSpace Ω] (B : MetricBundle Ω E X) :
    ∃ Ψ : E ≃ Ω × X,
      (∀ u : E, (Ψ u).1 = B.proj u) ∧
      (∀ (z : Ω) (u v : {u : E // B.proj u = z}),
        dist (Ψ u.1).2 (Ψ v.1).2 = B.fiberDist z u v) ∧
      @Measurable E (Ω × X) (borel E) (borel (Ω × X)) Ψ ∧
      @Measurable (Ω × X) E (borel (Ω × X)) (borel E) Ψ.symm := by
  classical
  -- Step 1: Point-finite open cover with local trivializations via metacompactness.
  choose W hWo hzW Φ₀ hΦ₀_proj hΦ₀_iso using B.localTriv
  have hWcov : (⋃ z : Ω, W z) = Set.univ :=
    eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ⟨z, hzW z⟩
  rcases MetacompactSpace.precise_refinement W hWo hWcov with
    ⟨U, hUo, hUcov, hUpf, hUW⟩
  let Φ : ∀ i : Ω, B.proj ⁻¹' U i ≃ₜ U i × X := fun i ↦
    restrictLocalTriv B (hUW i) (Φ₀ i) (hΦ₀_proj i)
  have hΦ_proj : ∀ (i : Ω) (u : B.proj ⁻¹' U i), (Φ i u).1.1 = B.proj u.1 := fun i u ↦
    hΦ₀_proj i ⟨u.1, hUW i u.2⟩
  have hΦ_iso : ∀ (i z : Ω) (hz : z ∈ U i) (u v : {u : E // B.proj u = z}),
      dist (Φ i ⟨u.1, by change B.proj u.1 ∈ U i; rw [u.2]; exact hz⟩).2
        (Φ i ⟨v.1, by change B.proj v.1 ∈ U i; rw [v.2]; exact hz⟩).2 = B.fiberDist z u v :=
    fun i z hz u v ↦ by
      rw [B.fiberDist_def]
      exact @Isometry.dist_eq _ _ (B.fiberMetric z).toPseudoMetricSpace _ _
        (hΦ₀_iso i z (hUW i hz)) u v
  -- Step 2: Open multiplicity filtration G_n and countable Borel partition part n.
  let Λ : Ω → Set Ω := fun z ↦ {i : Ω | z ∈ U i}
  have hΛ_fin : ∀ z, (Λ z).Finite := hUpf
  have hΛ_ne : ∀ z, (Λ z).Nonempty := fun z ↦ by
    rcases mem_iUnion.mp (hUcov ▸ mem_univ z) with ⟨i, hi⟩
    exact ⟨i, hi⟩
  let card : Ω → ℕ := fun z ↦ (hΛ_fin z).toFinset.card
  let G : ℕ → Set Ω := fun n ↦ {z : Ω | n ≤ card z}
  let part : ℕ → Set Ω := fun n ↦ G n \ G (n + 1)
  have hG_open : ∀ n : ℕ, IsOpen (G n) := fun n ↦ by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    let V : Set Ω := ⋂ i ∈ (hΛ_fin z).toFinset, U i
    refine ⟨V, ?_, isOpen_biInter_finset fun i _ ↦ hUo i,
      mem_iInter₂.mpr fun i hi ↦ (hΛ_fin z).mem_toFinset.mp hi⟩
    intro z' hz'
    have hsub : (hΛ_fin z).toFinset ⊆ (hΛ_fin z').toFinset := fun i hi ↦
      (hΛ_fin z').mem_toFinset.mpr (mem_iInter₂.mp hz' i hi)
    exact hz.trans (Finset.card_le_card hsub)
  have hpart_borel : ∀ n : ℕ, @MeasurableSet Ω (borel Ω) (part n) := fun n ↦ by
    let _ : MeasurableSpace Ω := borel Ω
    have : OpensMeasurableSpace Ω := ⟨le_rfl⟩
    exact (hG_open n).measurableSet.diff (hG_open (n + 1)).measurableSet
  have hpart_mem : ∀ z : Ω, z ∈ part (card z) := fun z ↦
    ⟨show card z ≤ card z from le_rfl, Nat.not_succ_le_self (card z)⟩
  have hpart_eq_card : ∀ (n : ℕ) (z : Ω), z ∈ part n ↔ card z = n := fun n z ↦ by
    simp only [part, G, Set.mem_sdiff, mem_ofPred_eq, not_le]
    omega
  -- Step 3: Well-ordering on Ω and global fiberwise-isometric bijection Ψ : E ≃ Ω × X.
  have hwf : WellFounded (WellOrderingRel : Ω → Ω → Prop) := IsWellOrder.wf
  let idx : Ω → Ω := fun z ↦ hwf.min (Λ z) (hΛ_ne z)
  have hidx_mem : ∀ z : Ω, idx z ∈ Λ z := fun z ↦ hwf.min_mem (Λ z) (hΛ_ne z)
  have hidx_eq : ∀ {z z' : Ω}, Λ z = Λ z' → idx z = idx z' := fun {z z'} h ↦ by
    rcases trichotomous_of WellOrderingRel (idx z) (idx z') with hlt | heq | hgt
    · exact False.elim (hwf.not_lt_min (Λ z') (h ▸ hidx_mem z) hlt)
    · exact heq
    · exact False.elim (hwf.not_lt_min (Λ z) (h.symm ▸ hidx_mem z') hgt)
  let Ψ : E ≃ Ω × X :=
    { toFun := fun u ↦ (B.proj u, (Φ (idx (B.proj u)) ⟨u, hidx_mem (B.proj u)⟩).2)
      invFun := fun p ↦ ((Φ (idx p.1)).symm (⟨p.1, hidx_mem p.1⟩, p.2)).1
      left_inv := fun u ↦ by
        dsimp only
        have h1 : (Φ (idx (B.proj u)) ⟨u, hidx_mem (B.proj u)⟩).1 =
            ⟨B.proj u, hidx_mem (B.proj u)⟩ :=
          Subtype.ext (hΦ_proj (idx (B.proj u)) ⟨u, hidx_mem (B.proj u)⟩)
        have hpair : (⟨B.proj u, hidx_mem (B.proj u)⟩,
            (Φ (idx (B.proj u)) ⟨u, hidx_mem (B.proj u)⟩).2) =
            Φ (idx (B.proj u)) ⟨u, hidx_mem (B.proj u)⟩ :=
          Prod.ext h1.symm rfl
        rw [hpair, (Φ (idx (B.proj u))).symm_apply_apply]
      right_inv := fun p ↦ by
        set u : B.proj ⁻¹' U (idx p.1) := (Φ (idx p.1)).symm (⟨p.1, hidx_mem p.1⟩, p.2)
        have hproj : B.proj u.1 = p.1 := by
          have := hΦ_proj (idx p.1) u
          rw [(Φ (idx p.1)).apply_symm_apply] at this
          exact this.symm
        apply Prod.ext hproj
        have heq_snd : (Φ (idx (B.proj u.1)) ⟨u.1, hidx_mem (B.proj u.1)⟩).2 =
            (Φ (idx p.1) u).2 := by
          generalize_proofs hmem
          revert hmem
          rw [hproj]
          intro _; rfl
        rw [heq_snd, (Φ (idx p.1)).apply_symm_apply] }
  have hΨ_iso : ∀ (z : Ω) (u v : {u : E // B.proj u = z}),
      dist (Ψ u.1).2 (Ψ v.1).2 = B.fiberDist z u v := fun z u v ↦ by
    have hcoord : ∀ w : {w : E // B.proj w = z},
        (Ψ w.1).2 = (Φ (idx z) ⟨w.1, by
          change B.proj w.1 ∈ U (idx z); rw [w.2]; exact hidx_mem z⟩).2 := fun w ↦ by
      change (Φ (idx (B.proj w.1)) ⟨w.1, hidx_mem (B.proj w.1)⟩).2 = _
      generalize_proofs h1 h2
      revert h1 h2
      rw [w.2]
      intro _ _; rfl
    rw [hcoord u, hcoord v]
    exact hΦ_iso (idx z) z (hidx_mem z) u v
  -- Step 4: Local constancy of idx on each Borel piece part n implies continuity on each piece.
  have hconst_idx : ∀ (n : ℕ) {z z' : Ω}, z ∈ part n → z' ∈ part n →
      z' ∈ (⋂ i ∈ (hΛ_fin z).toFinset, U i) → idx z' = idx z := fun n {z z'} hz hz' hmem ↦ by
    have hsub : (hΛ_fin z).toFinset ⊆ (hΛ_fin z').toFinset := fun i hi ↦
      (hΛ_fin z').mem_toFinset.mpr (mem_iInter₂.mp hmem i hi)
    have hcard_eq : (hΛ_fin z').toFinset.card = (hΛ_fin z).toFinset.card :=
      ((hpart_eq_card n z').mp hz').trans ((hpart_eq_card n z).mp hz).symm
    have hfin_eq : (hΛ_fin z).toFinset = (hΛ_fin z').toFinset :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.le
    have hΛ_eq : Λ z' = Λ z := by
      ext i
      rw [← (hΛ_fin z').mem_toFinset, ← (hΛ_fin z).mem_toFinset, hfin_eq]
    exact hidx_eq hΛ_eq
  have hΨ_cont_part : ∀ n : ℕ, Continuous (fun u : ↥(B.proj ⁻¹' part n) ↦ Ψ u.1) := fun n ↦ by
    rw [continuous_iff_continuousAt]
    intro u
    let z : Ω := B.proj u.1
    let V : Set Ω := ⋂ i ∈ (hΛ_fin z).toFinset, U i
    have hVo : IsOpen V := isOpen_biInter_finset fun i _ ↦ hUo i
    have hzV : z ∈ V := mem_iInter₂.mpr fun i hi ↦ (hΛ_fin z).mem_toFinset.mp hi
    have hVU : V ⊆ U (idx z) := iInter₂_subset (idx z) ((hΛ_fin z).mem_toFinset.mpr (hidx_mem z))
    let N : Set ↥(B.proj ⁻¹' part n) := {w | B.proj w.1 ∈ V}
    have hNo : IsOpen N := (hVo.preimage B.continuous_proj).preimage continuous_subtype_val
    let g : ↥(B.proj ⁻¹' U (idx z)) → Ω × X := fun w ↦ (B.proj w.1, (Φ (idx z) w).2)
    have hg_cont : Continuous g :=
      (B.continuous_proj.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (Φ (idx z)).continuous)
    have hcont_N : ContinuousOn (fun w : ↥(B.proj ⁻¹' part n) ↦ Ψ w.1) N := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hinc : Continuous (fun w : N ↦ (⟨w.1.1, hVU w.2⟩ : B.proj ⁻¹' U (idx z))) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      have heq : (fun w : N ↦ g ⟨w.1.1, hVU w.2⟩) = N.domRestrict (fun w ↦ Ψ w.1) := by
        funext w
        have hidx_w : idx (B.proj w.1.1) = idx z := hconst_idx n u.2 w.1.2 w.2
        simp only [Set.domRestrict_apply, g, Ψ, Equiv.coe_fn_mk]
        refine Prod.ext rfl ?_
        generalize_proofs h1 h2
        revert h1 h2
        rw [hidx_w]
        intro _ _; rfl
      exact heq ▸ hg_cont.comp hinc
    exact hcont_N.continuousAt (hNo.mem_nhds hzV)
  have hΨ_symm_cont_part : ∀ n : ℕ,
      Continuous (fun p : ↥(Prod.fst ⁻¹' part n : Set (Ω × X)) ↦ Ψ.symm p.1) := fun n ↦ by
    rw [continuous_iff_continuousAt]
    intro p
    let z : Ω := p.1.1
    let V : Set Ω := ⋂ i ∈ (hΛ_fin z).toFinset, U i
    have hVo : IsOpen V := isOpen_biInter_finset fun i _ ↦ hUo i
    have hzV : z ∈ V := mem_iInter₂.mpr fun i hi ↦ (hΛ_fin z).mem_toFinset.mp hi
    have hVU : V ⊆ U (idx z) := iInter₂_subset (idx z) ((hΛ_fin z).mem_toFinset.mpr (hidx_mem z))
    let N : Set ↥(Prod.fst ⁻¹' part n : Set (Ω × X)) := {q | q.1.1 ∈ V}
    have hNo : IsOpen N := (hVo.preimage continuous_fst).preimage continuous_subtype_val
    let g : U (idx z) × X → E := fun q ↦ ((Φ (idx z)).symm q).1
    have hg_cont : Continuous g := continuous_subtype_val.comp (Φ (idx z)).symm.continuous
    have hcont_N :
        ContinuousOn (fun q : ↥(Prod.fst ⁻¹' part n : Set (Ω × X)) ↦ Ψ.symm q.1) N := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hinc : Continuous (fun q : N ↦ ((⟨q.1.1.1, hVU q.2⟩ : U (idx z)), q.1.1.2)) :=
        (Continuous.subtype_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      have heq : (fun q : N ↦ g (⟨q.1.1.1, hVU q.2⟩, q.1.1.2)) =
          N.domRestrict (fun q ↦ Ψ.symm q.1) := by
        funext q
        have hidx_q : idx q.1.1.1 = idx z := hconst_idx n p.2 q.1.2 q.2
        simp only [Set.domRestrict_apply, g, Ψ, Equiv.coe_fn_symm_mk]
        generalize_proofs h1 h2
        revert h1 h2
        rw [hidx_q]
        intro _ _; rfl
      exact heq ▸ hg_cont.comp hinc
    exact hcont_N.continuousAt (hNo.mem_nhds hzV)
  -- Step 5: Borel measurability of Ψ and Ψ.symm from the countable Borel partition.
  have hΨ_meas : @Measurable E (Ω × X) (borel E) (borel (Ω × X)) Ψ :=
    measurable_of_continuous_on_borel_cover
      (fun u ↦ ⟨card (B.proj u), hpart_mem (B.proj u)⟩)
      (fun n ↦ B.continuous_proj.borel_measurable (hpart_borel n))
      hΨ_cont_part
  have hΨ_symm_meas : @Measurable (Ω × X) E (borel (Ω × X)) (borel E) Ψ.symm :=
    measurable_of_continuous_on_borel_cover
      (fun p ↦ ⟨card p.1, hpart_mem p.1⟩)
      (fun n ↦ continuous_fst.borel_measurable (hpart_borel n))
      hΨ_symm_cont_part
  exact ⟨Ψ, fun _ ↦ rfl, hΨ_iso, hΨ_meas, hΨ_symm_meas⟩

/-- A chosen global Borel fiberwise-isometric trivialization $\Psi : E \simeq \Omega \times X$
of a metric bundle over a metacompact base space $\Omega$. -/
noncomputable def borelTriv [MetacompactSpace Ω] (B : MetricBundle Ω E X) : E ≃ Ω × X :=
  Classical.choose B.exists_borelTrivialization

/-- Base-point preservation of `MetricBundle.borelTriv`. -/
@[simp, grind =]
theorem borelTriv_fst [MetacompactSpace Ω] (B : MetricBundle Ω E X) (u : E) :
    (B.borelTriv u).1 = B.proj u :=
  (Classical.choose_spec B.exists_borelTrivialization).1 u

/-- Fiberwise isometry property of `MetricBundle.borelTriv`. -/
theorem dist_borelTriv_snd [MetacompactSpace Ω] (B : MetricBundle Ω E X) (z : Ω)
    (u v : {u : E // B.proj u = z}) :
    dist (B.borelTriv u.1).2 (B.borelTriv v.1).2 = B.fiberDist z u v :=
  (Classical.choose_spec B.exists_borelTrivialization).2.1 z u v

/-- Borel measurability of `MetricBundle.borelTriv`. -/
theorem measurable_borelTriv [MetacompactSpace Ω] (B : MetricBundle Ω E X) :
    @Measurable E (Ω × X) (borel E) (borel (Ω × X)) B.borelTriv :=
  (Classical.choose_spec B.exists_borelTrivialization).2.2.1

/-- Borel measurability of the inverse of `MetricBundle.borelTriv`. -/
theorem measurable_borelTriv_symm [MetacompactSpace Ω] (B : MetricBundle Ω E X) :
    @Measurable (Ω × X) E (borel (Ω × X)) (borel E) B.borelTriv.symm :=
  (Classical.choose_spec B.exists_borelTrivialization).2.2.2

/-- Every metric bundle with separable typical fiber over a metacompact base space is a measurable
metric bundle. -/
theorem isMeasurable_of_metacompactSpace [MetacompactSpace Ω] [SeparableSpace X]
    (B : MetricBundle Ω E X) : B.IsMeasurable where
  measurable_fiberwiseDist := by
    let mE : MeasurableSpace E := borel E
    let mX : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    have : BorelSpace (X × X) := Prod.borelSpace
    have hdist : @Measurable (X × X) ℝ (@Prod.instMeasurableSpace X X mX mX) inferInstance
        (fun p ↦ dist p.1 p.2) := continuous_dist.measurable
    have hsnd : @Measurable E X mE mX (fun u ↦ (B.borelTriv u).2) :=
      (@Continuous.borel_measurable (Ω × X) X _ _ Prod.snd continuous_snd).comp
        B.measurable_borelTriv
    have hmap : @Measurable {p : E × E // B.proj p.1 = B.proj p.2} (X × X)
        (@Subtype.instMeasurableSpace _ _ (@Prod.instMeasurableSpace E E mE mE))
        (@Prod.instMeasurableSpace X X mX mX)
        (fun p ↦ ((B.borelTriv p.1.1).2, (B.borelTriv p.1.2).2)) :=
      (hsnd.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        (hsnd.comp (measurable_snd.comp measurable_subtype_coe))
    have hcomp : @Measurable {p : E × E // B.proj p.1 = B.proj p.2} ℝ
        (@Subtype.instMeasurableSpace _ _ (@Prod.instMeasurableSpace E E mE mE))
        inferInstance
        (fun p ↦ dist (B.borelTriv p.1.1).2 (B.borelTriv p.1.2).2) := hdist.comp hmap
    have heq : (fun p : {p : E × E // B.proj p.1 = B.proj p.2} ↦
        dist (B.borelTriv p.1.1).2 (B.borelTriv p.1.2).2) = B.fiberwiseDist := by
      funext p
      rw [B.fiberwiseDist_def]
      exact B.dist_borelTriv_snd (B.proj p.1.1) ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩
    exact heq ▸ hcomp

/-- Under the Borel trivialization `B.borelTriv`, a section $s : \Omega \to E$ is $\mu$-measurable
if and only if its fiber coordinate $\widehat{s}(z) = (\Psi(s(z)))_2 : \Omega \to X$ is
$\mu$-null-measurable with respect to `borel X`. -/
theorem isMeasurableSection_iff_nullMeasurable_borelTriv_snd [MetacompactSpace Ω]
    [SeparableSpace X] [MeasurableSpace Ω] [BorelSpace Ω] (B : MetricBundle Ω E X)
    {μ : Measure Ω} {s : Ω → E} (hs_sec : ∀ z : Ω, B.proj (s z) = z) :
    B.IsMeasurableSection μ s ↔
      @NullMeasurable Ω X _ (borel X) (fun z ↦ (B.borelTriv (s z)).2) μ := by
  let mE : MeasurableSpace E := borel E
  let mX : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : BorelSpace (Ω × X) := Prod.borelSpace
  have hprod : borel (Ω × X) = @Prod.instMeasurableSpace Ω X _ mX :=
    (‹BorelSpace (Ω × X)›.measurable_eq).symm
  rw [isMeasurableSection_def]
  refine ⟨fun ⟨_, hnm⟩ ↦ ?_, fun hnm ↦ ⟨hs_sec, ?_⟩⟩
  · have hsnd : @Measurable E X mE mX (fun u ↦ (B.borelTriv u).2) :=
      (@Continuous.borel_measurable (Ω × X) X _ _ Prod.snd continuous_snd).comp
        B.measurable_borelTriv
    exact hsnd.comp hnm.measurable'
  · have hid : @Measurable (NullMeasurableSpace Ω μ) Ω _ _ id :=
      measurable_id.nullMeasurable.measurable'
    have hpair : @Measurable (NullMeasurableSpace Ω μ) (Ω × X) _ (borel (Ω × X))
        (fun z ↦ (z, (B.borelTriv (s z)).2)) := by
      rw [hprod]
      exact hid.prodMk hnm.measurable'
    have hcomp : @Measurable (NullMeasurableSpace Ω μ) E _ mE
        (fun z ↦ B.borelTriv.symm (z, (B.borelTriv (s z)).2)) :=
      B.measurable_borelTriv_symm.comp hpair
    have heq : (fun z ↦ B.borelTriv.symm (z, (B.borelTriv (s z)).2)) = s := by
      funext z
      have hp : (z, (B.borelTriv (s z)).2) = B.borelTriv (s z) :=
        Prod.ext (by rw [B.borelTriv_fst, hs_sec z]) rfl
      rw [hp, B.borelTriv.symm_apply_apply]
    exact heq ▸ hcomp

/-- Membership transfer from `LpDirectIntegral` to `LpContinuumProd` via `B.borelTriv`. -/
theorem mem_borelTriv_of_mem [MetacompactSpace Ω] [SeparableSpace X]
    [MeasurableSpace Ω] [BorelSpace Ω] (B : MetricBundle Ω E X)
    {μ : Measure Ω} {p : ℝ} {s₀ s : Ω → E} (hs₀ : ∀ z : Ω, B.proj (s₀ z) = z)
    (hs : LpDirectIntegral.Mem B μ p s₀ s) :
    LpContinuumProd.Mem Ω μ X p (fun z ↦ (B.borelTriv (s₀ z)).2)
      (fun z ↦ (B.borelTriv (s z)).2) := by
  refine ⟨(B.isMeasurableSection_iff_nullMeasurable_borelTriv_snd hs.1.1).mp hs.1, ?_⟩
  have heq : (fun z ↦ dist (B.borelTriv (s z)).2 (B.borelTriv (s₀ z)).2) =
      fun z ↦ B.pairDist (s z) (s₀ z) := by
    funext z
    rw [B.pairDist_eq_fiberDist (hs.1.1 z) (hs₀ z)]
    exact B.dist_borelTriv_snd z ⟨s z, hs.1.1 z⟩ ⟨s₀ z, hs₀ z⟩
  rw [heq]
  exact hs.2.2

/-- Membership transfer from `LpContinuumProd` back to `LpDirectIntegral` via `B.borelTriv.symm`. -/
theorem mem_of_mem_borelTriv [MetacompactSpace Ω] [SeparableSpace X]
    [MeasurableSpace Ω] [BorelSpace Ω] (B : MetricBundle Ω E X)
    {μ : Measure Ω} {p : ℝ} {s₀ : Ω → E} (hs₀ : ∀ z : Ω, B.proj (s₀ z) = z)
    {f : Ω → X}
    (hf : LpContinuumProd.Mem Ω μ X p (fun z ↦ (B.borelTriv (s₀ z)).2) f) :
    LpDirectIntegral.Mem B μ p s₀ (fun z ↦ B.borelTriv.symm (z, f z)) := by
  have hs_sec : ∀ z, B.proj (B.borelTriv.symm (z, f z)) = z := fun z ↦ by
    have h := B.borelTriv_fst (B.borelTriv.symm (z, f z))
    rw [B.borelTriv.apply_symm_apply] at h
    exact h.symm
  have hs_snd : ∀ z, (B.borelTriv (B.borelTriv.symm (z, f z))).2 = f z := fun z ↦ by
    simp only [Equiv.apply_symm_apply]
  refine ⟨(B.isMeasurableSection_iff_nullMeasurable_borelTriv_snd hs_sec).mpr
      (by simpa only [hs_snd] using hf.1),
    Eventually.of_forall hs₀, ?_⟩
  have heq : (fun z ↦ B.pairDist (B.borelTriv.symm (z, f z)) (s₀ z)) =
      fun z ↦ dist (f z) (B.borelTriv (s₀ z)).2 := by
    funext z
    rw [B.pairDist_eq_fiberDist (hs_sec z) (hs₀ z),
      ← B.dist_borelTriv_snd z ⟨_, hs_sec z⟩ ⟨s₀ z, hs₀ z⟩, hs_snd z]
  rw [heq]
  exact hf.2

/-- **Isometric trivialization of $L^p$-direct integrals over metacompact spaces**: for a metric
bundle `B` with separable typical fiber $X$ over a metacompact Borel space $\Omega$, $1 \le p$,
and any base section $s_0$, the Borel trivialization induces an isometric equivalence
$L^p_{s_0}(\Omega, \mu, E) \simeq_i L^p_{\widehat{s_0}}(\Omega, \mu, X)$, where
$\widehat{s_0}(z) = (\Psi(s_0(z)))_2$. -/
noncomputable def lpDirectIntegralEquivLpContinuumProd [MetacompactSpace Ω] [SeparableSpace X]
    [MeasurableSpace Ω] [BorelSpace Ω] (B : MetricBundle Ω E X) [B.IsMeasurable]
    (μ : Measure Ω) (p : ℝ) [Fact (1 ≤ p)] (s₀ : Ω → E) (hs₀ : ∀ z : Ω, B.proj (s₀ z) = z) :
    LpDirectIntegral B μ p s₀ ≃ᵢ
      LpContinuumProd Ω μ X p (fun z ↦ (B.borelTriv (s₀ z)).2) where
  toFun := Quotient.lift
    (fun s ↦ LpContinuumProd.mk (fun z ↦ (B.borelTriv (s.1 z)).2)
      (B.mem_borelTriv_of_mem hs₀ s.2))
    (fun _ _ hst ↦ (LpContinuumProd.mk_eq_mk_iff _ _).mpr <| by
      filter_upwards [hst] with z hz; rw [hz])
  invFun := Quotient.lift
    (fun f ↦ LpDirectIntegral.mk (fun z ↦ B.borelTriv.symm (z, f.1 z))
      (B.mem_of_mem_borelTriv hs₀ f.2))
    (fun _ _ hfg ↦ (LpDirectIntegral.mk_eq_mk_iff _ _).mpr <| by
      filter_upwards [hfg] with z hz; simp only [hz])
  left_inv := fun x ↦ LpDirectIntegral.ind (fun s hs ↦ (LpDirectIntegral.mk_eq_mk_iff _ _).mpr <|
    Eventually.of_forall fun z ↦ by
      dsimp only
      have hp : (z, (B.borelTriv (s z)).2) = B.borelTriv (s z) :=
        Prod.ext (by rw [B.borelTriv_fst, hs.1.1 z]) rfl
      rw [hp, B.borelTriv.symm_apply_apply]) x
  right_inv := fun y ↦ LpContinuumProd.ind (fun f hf ↦ (LpContinuumProd.mk_eq_mk_iff _ _).mpr <|
    Eventually.of_forall fun z ↦ by simp only [Equiv.apply_symm_apply]) y
  isometry_toFun := Isometry.of_dist_eq fun x y ↦
    LpDirectIntegral.ind (fun s hs ↦ LpDirectIntegral.ind (fun t ht ↦ by
      change dist
        (LpContinuumProd.mk (fun z ↦ (B.borelTriv (s z)).2) (B.mem_borelTriv_of_mem hs₀ hs))
        (LpContinuumProd.mk (fun z ↦ (B.borelTriv (t z)).2) (B.mem_borelTriv_of_mem hs₀ ht)) =
        dist (LpDirectIntegral.mk s hs) (LpDirectIntegral.mk t ht)
      rw [LpContinuumProd.dist_mk, LpDirectIntegral.dist_mk]
      congr 2
      funext z
      exact B.dist_borelTriv_snd z ⟨s z, hs.1.1 z⟩ ⟨t z, ht.1.1 z⟩) y) x

@[simp]
theorem lpDirectIntegralEquivLpContinuumProd_mk [MetacompactSpace Ω] [SeparableSpace X]
    [MeasurableSpace Ω] [BorelSpace Ω] (B : MetricBundle Ω E X) [B.IsMeasurable]
    (μ : Measure Ω) (p : ℝ) [Fact (1 ≤ p)] (s₀ : Ω → E) (hs₀ : ∀ z : Ω, B.proj (s₀ z) = z)
    (s : Ω → E) (hs : LpDirectIntegral.Mem B μ p s₀ s) :
    B.lpDirectIntegralEquivLpContinuumProd μ p s₀ hs₀ (LpDirectIntegral.mk s hs) =
      LpContinuumProd.mk (fun z ↦ (B.borelTriv (s z)).2) (B.mem_borelTriv_of_mem hs₀ hs) := by
  rfl

end MetacompactTrivialization

end MetricBundle

end PaperLib.MeasureTheory
