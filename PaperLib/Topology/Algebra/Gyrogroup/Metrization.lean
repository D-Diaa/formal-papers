module

public import PaperLib.Topology.Algebra.Gyrogroup.Basic
public import PaperLib.Topology.Metrizable.Bing
public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn
public import Mathlib.Topology.Instances.ZMod

/-!
# Metrization and Strong $\alpha_4$ Convergence of Topological Additive Gyrogroups

This module establishes the metrization and sequential convergence theorems for topological additive
gyrogroups (`IsTopologicalAddGyrogroup`):

1. **Cai--Lin--He Metrization Theorem**: every first-countable topological additive gyrogroup admits
   a strong development (`TopologicalSpace.IsStrongDevelopment`) given by left translates of an
   antitone open neighborhood basis at `0`. Combined with the Morita--Arhangel'skii theorem
   (`TopologicalSpace.metrizableSpace_of_isStrongDevelopment`), every $T_0$ first-countable
   topological additive gyrogroup is metrizable, yielding
   `FirstCountableTopology G ↔ TopologicalSpace.MetrizableSpace G`.
2. **Lin--Liu--Lin Strong $\alpha_4$ Theorem**: every Hausdorff Fréchet--Urysohn topological
   additive gyrogroup satisfies the strong $\alpha_4$ property (`StrongAlpha4Space`) and is
   therefore strongly Fréchet--Urysohn (`StronglyFrechetUrysohnSpace`).
3. **Non-group and sharpness witnesses**: concrete metrizable, strong $\alpha_4$, and strongly
   Fréchet--Urysohn non-associative topological gyrogroups `MobiusDisk` and `MobiusDisk × ℝ`;
   the compact Hausdorff topological additive group/gyrogroup `ℝ → ZMod 2` which fails
   first-countability, metrizability, and strong developments; indiscrete `ZMod 2` showing the
   necessity of `T0Space` in Cai--Lin--He metrization; and `SeqFan` showing that no
   `IsTopologicalAddGyrogroup` structure can exist on the sequential fan.

## Main results

- `PaperLib.IsTopologicalAddGyrogroup.isStrongDevelopment_leftAdd_of_hasAntitoneBasis`,
  `PaperLib.IsTopologicalAddGyrogroup.isStrongDevelopment_of_firstCountableTopology`,
  `PaperLib.IsTopologicalAddGyrogroup.metrizableSpace_of_firstCountableTopology_t0Space`,
  `PaperLib.IsTopologicalAddGyrogroup.firstCountableTopology_iff_metrizableSpace`:
  strong developments, Cai--Lin--He metrization, and equivalence of first-countability and
  metrizability for $T_0$ topological additive gyrogroups.
- `PaperLib.IsTopologicalAddGyrogroup.strongAlpha4At_of_frechetUrysohnAt`,
  `PaperLib.IsTopologicalAddGyrogroup.strongAlpha4Space_of_frechetUrysohnSpace`,
  `PaperLib.IsTopologicalAddGyrogroup.stronglyFrechetUrysohnSpace_of_frechetUrysohnSpace`:
  Lin--Liu--Lin strong $\alpha_4$ and strong Fréchet--Urysohn theorems for Hausdorff
  Fréchet--Urysohn topological additive gyrogroups.
- `PaperLib.MobiusDisk.metrizableSpace`, `PaperLib.MobiusDisk.strongAlpha4Space`,
  `PaperLib.MobiusDisk.stronglyFrechetUrysohnSpace`,
  `PaperLib.MobiusDisk.metrizableSpace_prod_real`,
  `PaperLib.MobiusDisk.strongAlpha4Space_prod_real`,
  `PaperLib.MobiusDisk.stronglyFrechetUrysohnSpace_prod_real`,
  `PaperLib.MobiusDisk.not_add_assoc_prod_real`: positive non-group witnesses.
- `PaperLib.IsTopologicalAddGyrogroup.not_firstCountableTopology_real_pi_zmod_two`,
  `PaperLib.IsTopologicalAddGyrogroup.not_metrizableSpace_real_pi_zmod_two`,
  `PaperLib.IsTopologicalAddGyrogroup.not_exists_isStrongDevelopment_real_pi_zmod_two`,
  `PaperLib.IsTopologicalAddGyrogroup.not_metrizableSpace_indiscrete_zmod_two`,
  `PaperLib.IsTopologicalAddGyrogroup.not_exists_isTopologicalAddGyrogroup_seqFan`: negative and
  sharpness witnesses.

## References

- Z. Cai, S. Lin, and W. He, *A Note on Paratopological Loops*, *Bull. Malays. Math. Sci. Soc.*
  42 (2019), 2535--2547, DOI: `10.1007/s40840-018-0616-y`.
- F. Lin, C. Liu, and S. Lin, *A note on rectifiable spaces*, *Topology Appl.* 159 (2012),
  2090--2101, DOI: `10.1016/j.topol.2012.02.002`.
- W. Atiponrat, *Topological gyrogroups: Generalization of topological groups*, *Topology Appl.*
  224 (2017), 73--82, DOI: `10.1016/j.topol.2017.04.004`.
-/

public section

open Filter Set Topology

namespace PaperLib

open scoped IsTopologicalAddGyrogroup

namespace IsTopologicalAddGyrogroup

/-! ### Cai--Lin--He Metrization Theorem -/

section CaiLinHe

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
  [IsTopologicalAddGyrogroup G]

/-- Left translates `{U | ∃ y : G, U = (y + ·) '' V n}` of an antitone open neighborhood basis
`V : ℕ → Set G` at `0` form a strong development of a topological additive gyrogroup `G`. -/
theorem isStrongDevelopment_leftAdd_of_hasAntitoneBasis {V : ℕ → Set G}
    (hV_open : ∀ n : ℕ, IsOpen (V n)) (hV_basis : (𝓝 (0 : G)).HasAntitoneBasis V) :
    TopologicalSpace.IsStrongDevelopment
      (fun n : ℕ ↦ {U : Set G | ∃ y : G, U = (y + ·) '' V n}) := by
  refine ⟨fun n ↦ Set.isOpenCover_iff.mpr ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩,
    fun x W hW ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact isOpenMap_add_left y (V n) (hV_open n)
  · refine mem_sUnion.mpr ⟨(x + ·) '' V n, ⟨x, rfl⟩, 0, mem_of_mem_nhds (hV_basis.mem n), ?_⟩
    exact add_zero x
  · let Ψ : G × G × G → G := fun p ↦ (p.1 + AddGyrogroup.gyr p.1 p.2.1 (-p.2.1)) + p.2.2
    have hΨ_cont : Continuous Ψ := by fun_prop
    have hΨ_eval : Ψ (x, 0, 0) = x := by simp [Ψ]
    have hpre : Ψ ⁻¹' W ∈ 𝓝 (x, (0, 0)) :=
      hΨ_cont.continuousAt (x := (x, (0, 0))) (by simpa only [hΨ_eval] using hW)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨U₀, hU₀, U₁₂, hU₁₂, hprod⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU₁₂
    rcases hU₁₂ with ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩
    obtain ⟨n₁, hn₁⟩ := hV_basis.mem_iff.mp hA₁
    obtain ⟨n₂, hn₂⟩ := hV_basis.mem_iff.mp hA₂
    let n : ℕ := max n₁ n₂
    have hn_left : V n ⊆ A₁ := (hV_basis.antitone (le_max_left n₁ n₂)).trans hn₁
    have hn_right : V n ⊆ A₂ := (hV_basis.antitone (le_max_right n₁ n₂)).trans hn₂
    refine ⟨U₀, hU₀, n, fun z hz ↦ ?_⟩
    rcases mem_sUnion.mp hz with ⟨U, ⟨⟨y, rfl⟩, p, hpU₀, v₁, hv₁, hpy⟩, v', hv', hyz⟩
    change y + v₁ = p at hpy
    change y + v' = z at hyz
    have hy_eq : y = p + AddGyrogroup.gyr p v₁ (-v₁) := by
      rw [← hpy, AddGyrogroup.gyr_add_left, ← AddGyrogroup.add_assoc_gyr,
        AddGyrogroup.add_neg_cancel, add_zero]
    have hz_eq : z = Ψ (p, (v₁, v')) := by
      dsimp only [Ψ]
      rw [← hy_eq, hyz]
    rw [hz_eq]
    exact hprod (Set.mk_mem_prod hpU₀ (hA₁₂ (Set.mk_mem_prod (hn_left hv₁) (hn_right hv'))))

/-- Every first-countable topological additive gyrogroup admits a strong development formed by
left translates of an antitone open neighborhood basis at `0`. -/
theorem isStrongDevelopment_of_firstCountableTopology [FirstCountableTopology G] :
    ∃ 𝒰 : ℕ → Set (Set G), TopologicalSpace.IsStrongDevelopment 𝒰 := by
  obtain ⟨B, hB⟩ := (𝓝 (0 : G)).exists_antitone_basis
  let V : ℕ → Set G := fun n ↦ interior (B n)
  have hV_open : ∀ n : ℕ, IsOpen (V n) := fun _ ↦ isOpen_interior
  have hV_basis : (𝓝 (0 : G)).HasAntitoneBasis V := by
    refine ⟨Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun ⟨n, _, hns⟩ ↦ ?_⟩,
      fun _ _ hmn ↦ interior_mono (hB.antitone hmn)⟩
    · obtain ⟨n, hn⟩ := hB.mem_iff.mp hs
      exact ⟨n, trivial, interior_subset.trans hn⟩
    · exact mem_of_superset (interior_mem_nhds.mpr (hB.mem n)) hns
  exact ⟨_, isStrongDevelopment_leftAdd_of_hasAntitoneBasis hV_open hV_basis⟩

/-- **Cai--Lin--He metrization theorem**: every first-countable $T_0$ topological additive
gyrogroup is metrizable. -/
theorem metrizableSpace_of_firstCountableTopology_t0Space [T0Space G]
    [FirstCountableTopology G] : TopologicalSpace.MetrizableSpace G :=
  TopologicalSpace.metrizableSpace_of_isStrongDevelopment
    isStrongDevelopment_of_firstCountableTopology

/-- A $T_0$ topological additive gyrogroup is first-countable if and only if it is metrizable. -/
theorem firstCountableTopology_iff_metrizableSpace [T0Space G] :
    FirstCountableTopology G ↔ TopologicalSpace.MetrizableSpace G :=
  ⟨fun _ ↦ metrizableSpace_of_firstCountableTopology_t0Space, fun _ ↦ inferInstance⟩

end CaiLinHe

/-! ### Lin--Liu--Lin Strong $\alpha_4$ Theorem -/

section LinLiuLin

private lemma neg_ne_zero {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] {g : G}
    (hg : g ≠ 0) : -g ≠ 0 :=
  fun h ↦ hg (by rw [← AddGyrogroup.neg_neg g, h, AddGyrogroup.neg_zero])

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
  [IsTopologicalAddGyrogroup G]

private lemma tendsto_row_index_atTop [T2Space G] {z : ℕ → G} (hz_ne : ∀ p, z p ≠ 0)
    {y : ℕ → ℕ → G} (hy_ne : ∀ p q, z p + y p q ≠ 0) (hx : ∀ p, Tendsto (y p) atTop (𝓝 0))
    {w : ℕ → G} (hw_lim : Tendsto w atTop (𝓝 0)) {p' q' : ℕ → ℕ}
    (hw_eq : ∀ k, w k = z (p' k) + y (p' k) (q' k)) :
    Tendsto p' atTop atTop := by
  rw [tendsto_atTop_atTop]
  by_contra! hnot
  obtain ⟨P, hP⟩ := hnot
  have hfreq_lt : ∃ᶠ k in atTop, p' k < P :=
    frequently_atTop.mpr fun K ↦ let ⟨k, hk, hlt⟩ := hP K; ⟨k, hk, hlt⟩
  have hex_p₀ : ∃ p₀ ∈ Finset.range P, ∃ᶠ k in atTop, p' k = p₀ := by
    by_contra! hall
    have hev : ∀ᶠ k in atTop, ∀ p₀ ∈ Finset.range P, p' k ≠ p₀ :=
      (Filter.eventually_all_finset (Finset.range P)).mpr fun p₀ hp₀ ↦ by
        simpa only [not_frequently, not_not] using hall p₀ hp₀
    obtain ⟨k, hlt, hne⟩ := (hfreq_lt.and_eventually hev).exists
    exact hne (p' k) (Finset.mem_range.mpr hlt) rfl
  obtain ⟨p₀, -, hfreq_p₀⟩ := hex_p₀
  have hq'_ge : ∀ B : ℕ, ∀ᶠ k in atTop, p' k = p₀ → B ≤ q' k := fun B ↦ by
    have hnot_q : ∀ q₀ : ℕ, ∀ᶠ k in atTop, ¬ (p' k = p₀ ∧ q' k = q₀) := fun q₀ ↦ by
      obtain ⟨U, V, hUo, _, h0U, hzV, hUV⟩ := t2_separation (hy_ne p₀ q₀).symm
      filter_upwards [hw_lim (hUo.mem_nhds h0U)] with k hk ⟨hp_eq, hq_eq⟩
      have hwk : w k = z p₀ + y p₀ q₀ := by rw [hw_eq k, hp_eq, hq_eq]
      exact Set.disjoint_left.mp hUV hk (hwk ▸ hzV)
    filter_upwards [(Filter.eventually_all_finset (Finset.range B)).mpr fun q₀ _ ↦ hnot_q q₀]
      with k hk hp_eq
    by_contra! hlt
    exact hk (q' k) (Finset.mem_range.mpr hlt) ⟨hp_eq, rfl⟩
  obtain ⟨U, V, hUo, hVo, h0U, hnegV, hUV⟩ := t2_separation (neg_ne_zero (hz_ne p₀)).symm
  have hadd_nhds : (-z p₀ + ·) ⁻¹' V ∈ 𝓝 (0 : G) :=
    (leftAddHomeomorph (-z p₀)).continuous.continuousAt (x := (0 : G))
      (by simpa only [leftAddHomeomorph_apply, add_zero] using hVo.mem_nhds hnegV)
  have hw_ev : ∀ᶠ k in atTop, -z p₀ + w k ∈ V := hw_lim hadd_nhds
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hx p₀ (hUo.mem_nhds h0U))
  obtain ⟨k, hp_eq, hwkV, hqkM⟩ :=
    (hfreq_p₀.and_eventually (hw_ev.and (hq'_ge M))).exists
  have hyk_eq : -z p₀ + w k = y p₀ (q' k) := by
    rw [hw_eq k, hp_eq, AddGyrogroup.neg_add_cancel_left]
  exact Set.disjoint_left.mp hUV (hM (q' k) (hqkM hp_eq)) (hyk_eq ▸ hwkV)

private lemma strongAlpha4At_zero_of_frechetUrysohnAt_zero [T2Space G]
    (hfu0 : FrechetUrysohnAt G 0) : StrongAlpha4At G 0 := strongAlpha4At_iff.mpr fun x hx ↦ by
  by_cases h0 : IsOpen ({0} : Set G)
  · have hQ_ex : ∀ p : ℕ, ∃ Q : ℕ, ∀ q ≥ Q, x p q = 0 := fun p ↦ by
      simpa only [mem_singleton_iff] using eventually_atTop.mp (hx p (h0.mem_nhds rfl))
    choose Q hQ using hQ_ex
    let m : ℕ → ℕ := Nat.rec (Q 0) fun k mk ↦ max (mk + 1) (Q (k + 1))
    have hm_ge : ∀ k : ℕ, Q k ≤ m k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (m k)) (le_max_left _ _)
    refine ⟨id, m, strictMono_id, hm_mono, ?_⟩
    have hconst : (fun k ↦ x k (m k)) = fun _ ↦ (0 : G) := funext fun k ↦ hQ k (m k) (hm_ge k)
    change Tendsto (fun k ↦ x k (m k)) atTop (𝓝 0)
    rw [hconst]
    exact tendsto_const_nhds
  · have h0_cl : (0 : G) ∈ closure ({0}ᶜ : Set G) := mem_closure_iff_nhds.mpr fun U hU ↦ by
      by_contra hne
      have hsub : U ⊆ {0} := fun y hy ↦ by_contra fun hy0 ↦ hne ⟨y, hy, hy0⟩
      obtain ⟨V, hVU, hVo, h0V⟩ := mem_nhds_iff.mp hU
      have hV_eq : V = {0} :=
        Set.Subset.antisymm (hVU.trans hsub) (Set.singleton_subset_iff.mpr h0V)
      exact h0 (hV_eq ▸ hVo)
    obtain ⟨z, hz_mem, hz_lim⟩ := frechetUrysohnAt_iff.mp hfu0 ({0}ᶜ) h0_cl
    have hz_ne : ∀ p : ℕ, z p ≠ 0 := fun p ↦ mem_compl_singleton_iff.mp (hz_mem p)
    have hQ_ex : ∀ p : ℕ, ∃ Q : ℕ, ∀ q ≥ Q, x p q ≠ -z p := fun p ↦ by
      have hopen : IsOpen ({-z p}ᶜ : Set G) := isClosed_singleton.isOpen_compl
      have hmem : ({-z p}ᶜ : Set G) ∈ 𝓝 (0 : G) := hopen.mem_nhds (neg_ne_zero (hz_ne p)).symm
      simpa only [mem_compl_iff, mem_singleton_iff] using eventually_atTop.mp (hx p hmem)
    choose Q hQ using hQ_ex
    let y : ℕ → ℕ → G := fun p q ↦ x p (Q p + p + q)
    have hy_ne : ∀ p q : ℕ, z p + y p q ≠ 0 := fun p q hadd ↦
      hQ p (Q p + p + q) (by omega) (AddGyrogroup.eq_neg_of_add_eq_zero_right hadd)
    have hy_lim : ∀ p : ℕ, Tendsto (y p) atTop (𝓝 0) := fun p ↦
      (hx p).comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun q hq ↦ by omega⟩)
    let S : Set G := {w : G | ∃ p q : ℕ, w = z p + y p q}
    have hS_cl : (0 : G) ∈ closure S := mem_closure_iff_nhds.mpr fun U hU ↦ by
      have hadd_nhds : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0, 0) : G × G) :=
        continuous_add.continuousAt (x := (0, 0)) (by simpa only [add_zero] using hU)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hadd_nhds
      rcases hadd_nhds with ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩
      obtain ⟨P, hP⟩ := eventually_atTop.mp (hz_lim hV₁)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hx P hV₂)
      refine ⟨z P + y P N, hV₁₂ (Set.mk_mem_prod (hP P le_rfl) ?_), P, N, rfl⟩
      exact hN (Q P + P + N) (by omega)
    obtain ⟨w, hw_mem, hw_lim⟩ := frechetUrysohnAt_iff.mp hfu0 S hS_cl
    choose p' q' hw_eq using hw_mem
    have hp'_top : Tendsto p' atTop atTop :=
      tendsto_row_index_atTop hz_ne hy_ne hy_lim hw_lim hw_eq
    let m' : ℕ → ℕ := fun k ↦ Q (p' k) + p' k + q' k
    have hm'_top : Tendsto m' atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp only [m']; omega) hp'_top
    have hx_sub_eq : ∀ k : ℕ, x (p' k) (m' k) = -z (p' k) + w k := fun k ↦ by
      have hwy : w k = z (p' k) + x (p' k) (m' k) := hw_eq k
      rw [hwy, AddGyrogroup.neg_add_cancel_left]
    have hx_sub_lim : Tendsto (fun k ↦ x (p' k) (m' k)) atTop (𝓝 0) := by
      have hnegz : Tendsto (fun k ↦ -z (p' k)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, AddGyrogroup.neg_zero] using (hz_lim.comp hp'_top).neg
      have hsum : Tendsto (fun k ↦ -z (p' k) + w k) atTop (𝓝 0) := by
        simpa only [add_zero] using hnegz.add hw_lim
      exact hsum.congr fun k ↦ (hx_sub_eq k).symm
    have hstep_ex : ∀ n : ℕ, ∃ k > n, p' n < p' k ∧ m' n < m' k := fun n ↦ by
      have hev₁ : ∀ᶠ k in atTop, n + 1 ≤ k := eventually_ge_atTop (n + 1)
      have hev₂ : ∀ᶠ k in atTop, p' n + 1 ≤ p' k :=
        (tendsto_atTop.mp hp'_top) (p' n + 1)
      have hev₃ : ∀ᶠ k in atTop, m' n + 1 ≤ m' k :=
        (tendsto_atTop.mp hm'_top) (m' n + 1)
      obtain ⟨k, hk₁, hk₂, hk₃⟩ := (hev₁.and (hev₂.and hev₃)).exists
      exact ⟨k, hk₁, hk₂, hk₃⟩
    choose step hstep_lt hstep_p hstep_m using hstep_ex
    let φ : ℕ → ℕ := Nat.rec 0 fun _ n ↦ step n
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hstep_lt (φ k)
    have hl : StrictMono (p' ∘ φ) := strictMono_nat_of_lt_succ fun k ↦ hstep_p (φ k)
    have hm : StrictMono (m' ∘ φ) := strictMono_nat_of_lt_succ fun k ↦ hstep_m (φ k)
    exact ⟨p' ∘ φ, m' ∘ φ, hl, hm, hx_sub_lim.comp hφ.tendsto_atTop⟩

/-- In a Hausdorff topological additive gyrogroup, `FrechetUrysohnAt G a` implies
`StrongAlpha4At G a`. -/
theorem strongAlpha4At_of_frechetUrysohnAt [T2Space G] {a : G}
    (hfu : FrechetUrysohnAt G a) : StrongAlpha4At G a := by
  have hfu0 : FrechetUrysohnAt G 0 := by
    have h := Homeomorph.frechetUrysohnAt_iff (leftAddHomeomorph (-a)) a
    rw [leftAddHomeomorph_apply, AddGyrogroup.neg_add_cancel] at h
    exact h.mp hfu
  have ha40 : StrongAlpha4At G 0 := strongAlpha4At_zero_of_frechetUrysohnAt_zero hfu0
  have h := Homeomorph.strongAlpha4At_iff (leftAddHomeomorph (-a)) a
  rw [leftAddHomeomorph_apply, AddGyrogroup.neg_add_cancel] at h
  exact h.mpr ha40

/-- **Lin--Liu--Lin strong $\alpha_4$ theorem**: every Hausdorff Fréchet--Urysohn topological
additive gyrogroup is a strong $\alpha_4$-space. -/
theorem strongAlpha4Space_of_frechetUrysohnSpace [T2Space G] [FrechetUrysohnSpace G] :
    StrongAlpha4Space G :=
  strongAlpha4Space_iff_forall_strongAlpha4At.mpr fun a ↦
    strongAlpha4At_of_frechetUrysohnAt (FrechetUrysohnSpace.frechetUrysohnAt a)

/-- Every Hausdorff Fréchet--Urysohn topological additive gyrogroup is strongly
Fréchet--Urysohn. -/
theorem stronglyFrechetUrysohnSpace_of_frechetUrysohnSpace [T2Space G] [FrechetUrysohnSpace G] :
    StronglyFrechetUrysohnSpace G :=
  stronglyFrechetUrysohnSpace_iff_frechetUrysohnSpace_and_strongAlpha4Space.mpr
    ⟨inferInstance, strongAlpha4Space_of_frechetUrysohnSpace⟩

end LinLiuLin

end IsTopologicalAddGyrogroup

/-! ### Non-Group Positive Witnesses on `MobiusDisk` and `MobiusDisk × ℝ` -/

namespace MobiusDisk

/-- `MobiusDisk` is a metrizable non-associative topological additive gyrogroup. -/
theorem metrizableSpace : TopologicalSpace.MetrizableSpace MobiusDisk :=
  IsTopologicalAddGyrogroup.metrizableSpace_of_firstCountableTopology_t0Space

/-- `MobiusDisk` is a strong $\alpha_4$-space. -/
theorem strongAlpha4Space : StrongAlpha4Space MobiusDisk :=
  IsTopologicalAddGyrogroup.strongAlpha4Space_of_frechetUrysohnSpace

/-- `MobiusDisk` is strongly Fréchet--Urysohn. -/
theorem stronglyFrechetUrysohnSpace : StronglyFrechetUrysohnSpace MobiusDisk :=
  IsTopologicalAddGyrogroup.stronglyFrechetUrysohnSpace_of_frechetUrysohnSpace

/-- `MobiusDisk × ℝ` is a metrizable topological additive gyrogroup by Cai--Lin--He
metrization. -/
theorem metrizableSpace_prod_real : TopologicalSpace.MetrizableSpace (MobiusDisk × ℝ) :=
  IsTopologicalAddGyrogroup.metrizableSpace_of_firstCountableTopology_t0Space

/-- `MobiusDisk × ℝ` is a strong $\alpha_4$-space. -/
theorem strongAlpha4Space_prod_real : StrongAlpha4Space (MobiusDisk × ℝ) :=
  IsTopologicalAddGyrogroup.strongAlpha4Space_of_frechetUrysohnSpace

/-- `MobiusDisk × ℝ` is strongly Fréchet--Urysohn. -/
theorem stronglyFrechetUrysohnSpace_prod_real :
    StronglyFrechetUrysohnSpace (MobiusDisk × ℝ) :=
  IsTopologicalAddGyrogroup.stronglyFrechetUrysohnSpace_of_frechetUrysohnSpace

/-- `MobiusDisk × ℝ` is non-associative under its product gyrogroup addition, witnessing that the
product example is not a group. -/
theorem not_add_assoc_prod_real :
    ∃ x y z : MobiusDisk × ℝ, (x + y) + z ≠ x + (y + z) := by
  obtain ⟨x, y, z, hne⟩ := not_add_assoc_mobiusDisk
  refine ⟨(x, 0), (y, 0), (z, 0), fun h ↦ hne ?_⟩
  exact congrArg Prod.fst h

end MobiusDisk

/-! ### Negative and Sharpness Witnesses -/

namespace IsTopologicalAddGyrogroup

section Witnesses

/-- The compact Hausdorff topological additive group/gyrogroup `ℝ → ZMod 2` is not
first-countable. -/
theorem not_firstCountableTopology_real_pi_zmod_two :
    ¬ FirstCountableTopology (ℝ → ZMod 2) := by
  classical
  intro hfc
  let x₀ : ℝ → ZMod 2 := 0
  obtain ⟨B, hB, -⟩ := (𝓝 x₀).exists_antitone_basis
  have hcyl : ∀ n : ℕ, ∃ F : Finset ℝ, ∀ f : ℝ → ZMod 2, (∀ r ∈ F, f r = 0) → f ∈ B n := by
    intro n
    have hmem : B n ∈ Filter.pi fun _ ↦ 𝓝 (0 : ZMod 2) := by
      simpa only [nhds_pi, x₀, Pi.zero_apply] using hB.mem_of_mem (i := n) trivial
    rcases Filter.mem_pi'.mp hmem with ⟨F, t, ht_nhds, htB⟩
    refine ⟨F, fun f hf ↦ htB fun r hr ↦ ?_⟩
    change f r ∈ t r
    rw [hf r hr]
    exact mem_of_mem_nhds (ht_nhds r)
  choose F hF using hcyl
  let S : Set ℝ := ⋃ n : ℕ, (F n : Set ℝ)
  have hS_cnt : S.Countable := Set.countable_iUnion fun n ↦ (F n).countable_toSet
  have hS_ne_univ : S ≠ Set.univ := fun heq ↦
    not_countable_iff.mpr inferInstance (Set.countable_univ_iff.mp (heq ▸ hS_cnt))
  have hnot_all : ∃ r₀ : ℝ, r₀ ∉ S := by
    by_contra! hall
    exact hS_ne_univ (Set.eq_univ_of_forall hall)
  obtain ⟨r₀, hr₀⟩ := hnot_all
  have hW_open : IsOpen ((fun f : ℝ → ZMod 2 ↦ f r₀) ⁻¹' ({(1 : ZMod 2)}ᶜ)) :=
    isOpen_compl_singleton.preimage (continuous_apply r₀)
  obtain ⟨n, -, hnW⟩ := hB.mem_iff.mp (hW_open.mem_nhds (zero_ne_one : x₀ r₀ ≠ 1))
  let f : ℝ → ZMod 2 := Function.update x₀ r₀ 1
  have hf_mem : f ∈ B n := hF n f fun r hr ↦ by
    have hne : r ≠ r₀ := fun heq ↦ hr₀ (Set.mem_iUnion.mpr ⟨n, heq ▸ hr⟩)
    exact Function.update_of_ne hne 1 x₀
  exact hnW hf_mem (Function.update_self r₀ 1 x₀)

/-- The compact Hausdorff topological additive group/gyrogroup `ℝ → ZMod 2` is not metrizable. -/
theorem not_metrizableSpace_real_pi_zmod_two :
    ¬ TopologicalSpace.MetrizableSpace (ℝ → ZMod 2) :=
  fun h ↦ not_firstCountableTopology_real_pi_zmod_two
    (firstCountableTopology_iff_metrizableSpace.mpr h)

/-- The compact Hausdorff topological additive group/gyrogroup `ℝ → ZMod 2` admits no strong
development. -/
theorem not_exists_isStrongDevelopment_real_pi_zmod_two :
    ¬ ∃ 𝒰 : ℕ → Set (Set (ℝ → ZMod 2)), TopologicalSpace.IsStrongDevelopment 𝒰 :=
  fun h ↦ not_metrizableSpace_real_pi_zmod_two
    (TopologicalSpace.metrizableSpace_of_isStrongDevelopment h)

/-- Combined negative witness: `ℝ → ZMod 2` is a nontrivial Hausdorff topological additive
group and topological additive gyrogroup that fails first-countability and metrizability. -/
private theorem real_pi_zmod_two_witness :
    Nontrivial (ℝ → ZMod 2) ∧
      Nonempty (AddGroup (ℝ → ZMod 2)) ∧
      IsTopologicalAddGroup (ℝ → ZMod 2) ∧
      IsTopologicalAddGyrogroup (ℝ → ZMod 2) ∧
      T2Space (ℝ → ZMod 2) ∧
      ¬ FirstCountableTopology (ℝ → ZMod 2) ∧
      ¬ TopologicalSpace.MetrizableSpace (ℝ → ZMod 2) :=
  ⟨inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance, inferInstance,
    not_firstCountableTopology_real_pi_zmod_two, not_metrizableSpace_real_pi_zmod_two⟩

/-- Sharpness of `[T0Space G]`: `ZMod 2` with the indiscrete topology `⊤` is a nontrivial
first-countable topological additive gyrogroup that is not metrizable. -/
theorem not_metrizableSpace_indiscrete_zmod_two :
    Nontrivial (ZMod 2) ∧
      @IsTopologicalAddGyrogroup (ZMod 2) ⊤ _ _ _ ∧
      @FirstCountableTopology (ZMod 2) ⊤ ∧
      ¬ @TopologicalSpace.MetrizableSpace (ZMod 2) ⊤ := by
  let tTop : TopologicalSpace (ZMod 2) := ⊤
  have htop : @IndiscreteTopology (ZMod 2) tTop := ⟨rfl⟩
  have hgrp : @IsTopologicalAddGyrogroup (ZMod 2) tTop _ _ _ :=
    { continuous_add := continuous_top, continuous_neg := continuous_top }
  refine ⟨inferInstance, hgrp, inferInstance, fun hmet ↦ ?_⟩
  have ht0 : @T0Space (ZMod 2) tTop := @TopologicalSpace.MetrizableSpace.toT0Space _ tTop hmet
  have hinsep : @Inseparable (ZMod 2) tTop 0 1 := by
    change @nhds (ZMod 2) tTop 0 = @nhds (ZMod 2) tTop 1
    simp [tTop, nhds_top]
  exact zero_ne_one hinsep.eq

/-- Sharpness of `[IsTopologicalAddGyrogroup G]` in Lin--Liu--Lin: the Hausdorff Fréchet--Urysohn
space `SeqFan` admits no `AddGyrogroup` instance making it a topological additive gyrogroup. -/
theorem not_exists_isTopologicalAddGyrogroup_seqFan :
    ¬ ∃ (_ : AddZeroClass SeqFan) (_ : Neg SeqFan) (_ : AddGyrogroup SeqFan),
      IsTopologicalAddGyrogroup SeqFan := by
  rintro ⟨_, _, _, _⟩
  exact not_strongAlpha4Space_seqFan
    strongAlpha4Space_of_frechetUrysohnSpace

end Witnesses

end IsTopologicalAddGyrogroup

end PaperLib
