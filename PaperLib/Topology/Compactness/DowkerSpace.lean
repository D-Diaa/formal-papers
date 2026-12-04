module

public import PaperLib.Topology.Compactness.CountablyParacompact
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dowker Spaces and Dowker's Product Theorem

This module defines Dowker spaces (`Topology.IsDowkerSpace`)—normal topological spaces that fail
to be countably paracompact—and proves Rudin's monotone open cover characterization, Dowker's 1951
product theorem characterizing Dowker spaces via non-normality of $X \times [0, 1]$ (together with
its positive equivalence for normal spaces), and basic non-Dowker examples.

## Main declarations

- `Topology.IsDowkerSpace`, `Topology.isDowkerSpace_def`, `Topology.isDowkerSpace_iff`: predicate
  defining Dowker spaces and its definitional unfolding lemmas.
- `Topology.isDowkerSpace_iff_exists_monotone_open_cover`: Rudin's monotone open cover
  characterization of Dowker spaces.
- `Topology.countablyParacompactSpace_of_normalSpace_prod_unitInterval`,
  `Topology.normalSpace_prod_unitInterval_of_countablyParacompactSpace`,
  `Topology.countablyParacompactSpace_iff_normalSpace_prod_unitInterval`: positive form of Dowker's
  1951 product theorem for normal spaces.
- `Topology.isDowkerSpace_iff_not_normalSpace_prod_unitInterval`: Dowker's 1951 product theorem
  (`IsDowkerSpace X ↔ NormalSpace X ∧ ¬ NormalSpace (X × unitInterval)`).
- `Topology.not_isDowkerSpace_of_countablyParacompactSpace`, `Topology.not_isDowkerSpace_real`,
  `Topology.normalSpace_real_prod_unitInterval`: countably paracompact spaces (in particular
  $\mathbb{R}$) are not Dowker spaces, and $\mathbb{R} \times [0, 1]$ is normal.
-/

public section

open Filter Set Topology

namespace Topology

section Definitions

/-- A topological space $X$ is a *Dowker space* if $X$ is normal and not countably paracompact. -/
def IsDowkerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  NormalSpace X ∧ ¬ CountablyParacompactSpace X

/-- Definitional equality unfolding `IsDowkerSpace`. -/
theorem isDowkerSpace_def (X : Type*) [TopologicalSpace X] :
    IsDowkerSpace X = (NormalSpace X ∧ ¬ CountablyParacompactSpace X) := by rfl

/-- Unfolding characterization of `IsDowkerSpace`. -/
@[simp, grind =]
theorem isDowkerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsDowkerSpace X ↔ NormalSpace X ∧ ¬ CountablyParacompactSpace X := by rfl

end Definitions

section Characterizations

variable {X : Type*} [TopologicalSpace X]

private lemma countablyParacompactSpace_iff_monotone_closed_cover_of_normalSpace [NormalSpace X] :
    CountablyParacompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → Monotone U → (⋃ n, U n = Set.univ) →
        ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ U n) ∧ ⋃ n, F n = Set.univ := by
  rw [countablyParacompactSpace_iff_monotone_open_cover]
  refine forall₄_congr fun U hUo _ _ ↦ ⟨fun ⟨F, hFc, hFU, hFint⟩ ↦ ⟨F, hFc, hFU,
      univ_subset_iff.mp (hFint ▸ iUnion_mono fun _ ↦ interior_subset)⟩,
    fun ⟨F, hFc, hFU, hFcov⟩ ↦ ?_⟩
  choose G hGo hFG hGcl using fun n ↦ normal_exists_closure_subset (hFc n) (hUo n) (hFU n)
  refine ⟨fun n ↦ closure (G n), fun _ ↦ isClosed_closure, hGcl,
    univ_subset_iff.mp (hFcov ▸ iUnion_mono fun n ↦ ?_)⟩
  exact (hFG n).trans (interior_maximal subset_closure (hGo n))

/-- **Rudin's monotone open cover characterization of Dowker spaces**: a topological space $X$ is
a Dowker space if and only if $X$ is normal and admits a monotone countable open cover
$(U_n)_{n \in \mathbb{N}}$ with no countable closed cover $(F_n)_{n \in \mathbb{N}}$ satisfying
$F_n \subseteq U_n$ for every $n \in \mathbb{N}$. -/
theorem isDowkerSpace_iff_exists_monotone_open_cover :
    IsDowkerSpace X ↔ NormalSpace X ∧
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ Monotone U ∧ (⋃ n, U n = Set.univ) ∧
        ¬ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ U n) ∧ ⋃ n, F n = Set.univ := by
  rw [isDowkerSpace_iff]; refine and_congr_right fun hN ↦ ?_; have := hN
  rw [countablyParacompactSpace_iff_monotone_closed_cover_of_normalSpace]; push Not; rfl

private noncomputable def invUnitPt (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 1), by positivity,
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩

private lemma invUnitPt_pos (k : ℕ) : 0 < (invUnitPt k : ℝ) := by
  change 0 < 1 / ((k : ℝ) + 1); positivity

private lemma tendsto_invUnitPt_zero : Tendsto invUnitPt atTop (nhds (0 : unitInterval)) :=
  Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr <| by
    simpa [Function.comp_def, invUnitPt] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma exists_open_sdiff_lt_disjoint {Y : Type*} [TopologicalSpace Y] {T : ℕ → Set Y}
    (hTc : ∀ k, IsClosed (T k)) {p : Y} (hp : p ∈ (⋃ k, T k)ᶜ) {O : Set Y} (hOo : IsOpen O)
    (hpO : p ∈ O) (N : ℕ) (hge : ∀ ⦃k : ℕ⦄, N ≤ k → Disjoint O (T k)) :
    ∃ W ⊆ (⋃ k, T k)ᶜ, IsOpen W ∧ p ∈ W := by
  refine ⟨O \ ⋃ k ∈ {k : ℕ | k < N}, T k, ?_,
    hOo.sdiff ((finite_lt_nat N).isClosed_biUnion fun k _ ↦ hTc k), ⟨hpO, fun hmem ↦ ?_⟩⟩
  · rintro q ⟨hqO, hnot⟩ hqU; obtain ⟨k, hqk⟩ := mem_iUnion.mp hqU
    by_cases hk : k < N
    · exact hnot (mem_biUnion hk hqk)
    · exact disjoint_left.mp (hge (not_lt.mp hk)) hqO hqk
  · obtain ⟨k, _, hpk⟩ := mem_iUnion₂.mp hmem; exact hp (mem_iUnion.mpr ⟨k, hpk⟩)

/-- If $X$ is normal and $X \times [0, 1]$ is normal, then $X$ is countably paracompact. -/
theorem countablyParacompactSpace_of_normalSpace_prod_unitInterval [NormalSpace X]
    (hprod : NormalSpace (X × unitInterval)) : CountablyParacompactSpace X := by
  have := hprod; rw [countablyParacompactSpace_iff_monotone_closed_cover_of_normalSpace]
  intro U hUo hUmono hUcov
  let C₀ : Set (X × unitInterval) := Set.univ ×ˢ {(0 : unitInterval)}
  let T : ℕ → Set (X × unitInterval) := fun k ↦ (U k)ᶜ ×ˢ {invUnitPt k}
  have hC₀ : IsClosed C₀ := isClosed_univ.prod isClosed_singleton
  have hTc : ∀ k, IsClosed (T k) := fun k ↦ (hUo k).isClosed_compl.prod isClosed_singleton
  have hC₁ : IsClosed (⋃ k, T k) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; rintro ⟨x, s⟩ hxs
    by_cases hs0 : s = 0
    · subst hs0; obtain ⟨N, hxN⟩ := mem_iUnion.mp (hUcov ▸ mem_univ x)
      exact exists_open_sdiff_lt_disjoint hTc hxs ((hUo N).prod isOpen_univ) ⟨hxN, mem_univ _⟩ N
        fun k hk ↦ disjoint_left.mpr fun ⟨x', _⟩ ⟨hx'N, _⟩ ⟨hx'k, _⟩ ↦ hx'k (hUmono hk hx'N)
    · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext h.symm))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hs_pos
      refine exists_open_sdiff_lt_disjoint hTc hxs
        (isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val)) ⟨mem_univ _, hN⟩ N
        fun k hk ↦ disjoint_left.mpr fun ⟨_, s'⟩ ⟨_, hs'⟩ ⟨_, hsk⟩ ↦ ?_
      rw [mem_singleton_iff] at hsk; subst hsk
      exact not_lt_of_ge (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)) hs'
  have hdisj : Disjoint C₀ (⋃ k, T k) := disjoint_left.mpr fun ⟨_, s⟩ ⟨_, hs0⟩ hC₁mem ↦ by
    rw [mem_singleton_iff] at hs0; subst hs0; obtain ⟨k, _, hk⟩ := mem_iUnion.mp hC₁mem
    rw [mem_singleton_iff] at hk; exact (invUnitPt_pos k).ne (congrArg Subtype.val hk)
  obtain ⟨G₀, G₁, hG₀o, hG₁o, hC₀G₀, hC₁G₁, hGdisj⟩ := normal_separation hC₀ hC₁ hdisj
  refine ⟨fun n ↦ (fun x : X ↦ (x, invUnitPt n)) ⁻¹' G₁ᶜ,
    fun n ↦ hG₁o.isClosed_compl.preimage (continuous_id.prodMk continuous_const),
    fun n x hxF ↦ by_contra fun hxU ↦
      hxF (hC₁G₁ (mem_iUnion.mpr ⟨n, hxU, mem_singleton _⟩)),
    eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨V, W, _, hWo, hxV, h0W, hVW⟩ :=
    isOpen_prod_iff.mp hG₀o x 0 (hC₀G₀ ⟨mem_univ x, mem_singleton 0⟩)
  obtain ⟨n, hn⟩ := (tendsto_invUnitPt_zero.eventually (hWo.mem_nhds h0W)).exists
  exact mem_iUnion.mpr ⟨n, disjoint_left.mp hGdisj (hVW ⟨hxV, hn⟩)⟩

/-- If $X$ is normal and countably paracompact, then $X \times [0, 1]$ is normal. -/
theorem normalSpace_prod_unitInterval_of_countablyParacompactSpace
    [NormalSpace X] [CountablyParacompactSpace X] : NormalSpace (X × unitInterval) where
  normal A B hA hB hAB := by
    obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis unitInterval
    have : Countable ↥ℬ := hℬ_cnt.to_subtype
    let U_fn : Finset ↥ℬ → Set unitInterval := fun S ↦ ⋃ b ∈ S, (b : Set unitInterval)
    have hUo : ∀ S, IsOpen (U_fn S) := fun S ↦ isOpen_biUnion fun b _ ↦ hℬ_basis.isOpen b.2
    let W_fn : Finset ↥ℬ → Set X := fun S ↦
      (Prod.fst '' (A ∩ (Set.univ ×ˢ (U_fn S)ᶜ)))ᶜ ∩
        (Prod.fst '' (B ∩ (Set.univ ×ˢ closure (U_fn S))))ᶜ
    have hWo : ∀ S, IsOpen (W_fn S) := fun S ↦
      (isClosedMap_fst_of_compactSpace _
        (hA.inter (isClosed_univ.prod (hUo S).isClosed_compl))).isOpen_compl.inter
      (isClosedMap_fst_of_compactSpace _
        (hB.inter (isClosed_univ.prod isClosed_closure))).isOpen_compl
    have hW_mem : ∀ {S : Finset ↥ℬ} {x : X}, x ∈ W_fn S ↔
        (∀ t : unitInterval, (x, t) ∈ A → t ∈ U_fn S) ∧
          ∀ t : unitInterval, (x, t) ∈ B → t ∉ closure (U_fn S) := fun {S x} ↦ by
      simp only [W_fn, mem_inter_iff, mem_compl_iff, mem_image, Prod.exists, exists_and_right,
        exists_eq_right, mem_prod, mem_univ, true_and, not_exists, not_and, not_not]
    have hWcov : (⋃ S : Finset ↥ℬ, W_fn S) = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
      let Ax : Set unitInterval := Prod.mk x ⁻¹' A
      let Bx : Set unitInterval := Prod.mk x ⁻¹' B
      have hAx_cl : IsClosed Ax := hA.preimage (continuous_const.prodMk continuous_id)
      have hBx_cl : IsClosed Bx := hB.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨O, hOo, hAxO, hOcl⟩ := normal_exists_closure_subset hAx_cl hBx_cl.isOpen_compl
        fun t htA htB ↦ disjoint_left.mp hAB htA htB
      choose b hbℬ htb hbO using fun t : ↥Ax ↦ hℬ_basis.isOpen_iff.mp hOo t.1 (hAxO t.2)
      obtain ⟨T, hT⟩ := hAx_cl.isCompact.elim_finite_subcover b (fun t ↦ hℬ_basis.isOpen (hbℬ t))
        fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, htb ⟨t, ht⟩⟩
      classical
      let S : Finset ↥ℬ := T.image fun t ↦ ⟨b t, hbℬ t⟩
      have hU_sub_O : U_fn S ⊆ O := iUnion₂_subset fun _ hb' ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb'; exact hbO t
      refine mem_iUnion.mpr ⟨S, hW_mem.mpr ⟨fun t htA ↦ ?_, fun t htB htcl ↦ ?_⟩⟩
      · obtain ⟨y, hyT, hty⟩ := mem_iUnion₂.mp (hT htA)
        exact mem_biUnion (Finset.mem_image_of_mem _ hyT) hty
      · exact hOcl (closure_mono hU_sub_O htcl) htB
    obtain ⟨V₀, hV₀o, hV₀cov, hV₀lf, hV₀W⟩ :=
      CountablyParacompactSpace.precise_refinement W_fn hWo hWcov
    obtain ⟨V, hVcov, hVo, hVV₀⟩ :=
      hV₀lf.pointFinite.exists_iUnion_eq_closure_subset hV₀o hV₀cov
    have hPlf : LocallyFinite (fun S : Finset ↥ℬ ↦ V S ×ˢ U_fn S) :=
      ((hV₀lf.subset fun S ↦ subset_closure.trans (hVV₀ S)).preimage_continuous
        continuous_fst).subset fun _ _ hp ↦ hp.1
    let G : Set (X × unitInterval) := ⋃ S, V S ×ˢ U_fn S
    have hAG : A ⊆ G := fun ⟨x, t⟩ hxtA ↦ by
      obtain ⟨S, hxV⟩ := mem_iUnion.mp (hVcov ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨S, hxV, (hW_mem.mp (hV₀W S (hVV₀ S (subset_closure hxV)))).1 t hxtA⟩
    have hBGcl : B ⊆ (closure G)ᶜ := fun ⟨x, t⟩ hxtB hxtcl ↦ by
      rw [hPlf.closure_iUnion] at hxtcl; obtain ⟨S, hpS⟩ := mem_iUnion.mp hxtcl
      rw [closure_prod_eq] at hpS; exact (hW_mem.mp (hV₀W S (hVV₀ S hpS.1))).2 t hxtB hpS.2
    exact ⟨G, (closure G)ᶜ, isOpen_iUnion fun S ↦ (hVo S).prod (hUo S),
      isClosed_closure.isOpen_compl, hAG, hBGcl, disjoint_compl_right.mono_left subset_closure⟩

/-- **Dowker's product theorem (positive form)**: a normal topological space $X$ is countably
paracompact if and only if its product $X \times [0, 1]$ with `unitInterval` is normal. -/
theorem countablyParacompactSpace_iff_normalSpace_prod_unitInterval [NormalSpace X] :
    CountablyParacompactSpace X ↔ NormalSpace (X × unitInterval) :=
  ⟨fun _ ↦ normalSpace_prod_unitInterval_of_countablyParacompactSpace,
    countablyParacompactSpace_of_normalSpace_prod_unitInterval⟩

/-- **Dowker's product theorem**: a topological space $X$ is a Dowker space if and only if $X$ is
normal and its product $X \times [0, 1]$ with the closed unit interval `unitInterval` is not
normal. -/
theorem isDowkerSpace_iff_not_normalSpace_prod_unitInterval :
    IsDowkerSpace X ↔ NormalSpace X ∧ ¬ NormalSpace (X × unitInterval) := by
  rw [isDowkerSpace_iff]; refine and_congr_right fun hN ↦ not_congr ?_; have := hN
  exact countablyParacompactSpace_iff_normalSpace_prod_unitInterval

/-- Every countably paracompact topological space fails to be a Dowker space. -/
theorem not_isDowkerSpace_of_countablyParacompactSpace [CountablyParacompactSpace X] :
    ¬ IsDowkerSpace X :=
  fun h ↦ h.2 inferInstance

end Characterizations

section Witnesses

/-- The real line $\mathbb{R}$ is paracompact and hence not a Dowker space. -/
theorem not_isDowkerSpace_real : ¬ IsDowkerSpace ℝ :=
  not_isDowkerSpace_of_countablyParacompactSpace

/-- Since $\mathbb{R}$ is normal and not a Dowker space, the product $\mathbb{R} \times [0, 1]$
is normal by Dowker's product theorem. -/
theorem normalSpace_real_prod_unitInterval : NormalSpace (ℝ × unitInterval) := by
  by_contra hnot
  exact not_isDowkerSpace_real
    (isDowkerSpace_iff_not_normalSpace_prod_unitInterval.mpr ⟨inferInstance, hnot⟩)

end Witnesses

end Topology
