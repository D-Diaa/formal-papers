module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Topology.Sets.Opens

/-!
# Finite Connected-Component Decomposition of Bounded $C^{1,1}$ Domains

Every bounded $C^{1,1}$ domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) decomposes into
finitely many nonempty open preconnected $C^{1,1}$ components with pairwise disjoint compact
closures and a strictly positive separation radius, and the union of two $C^{1,1}$ domains with
disjoint closures is again a $C^{1,1}$ domain.

## Main declarations

* `TauCeti.PDE.IsC11Domain.exists_finite_connectedComponents`: finite connected-component
  decomposition of any bounded $C^{1,1}$ domain with pairwise disjoint closures and positive
  separation radius.
* `TauCeti.PDE.IsC11Domain.union_of_disjoint_closure`: union of two $C^{1,1}$ domains with
  disjoint closures is $C^{1,1}$.
-/

public section

noncomputable section

open Metric Set TopologicalSpace
open scoped NNReal

namespace TauCeti.PDE

/-- Any connected component of an open subset of `ℝⁿ` is open. -/
private lemma isOpen_connectedComponentIn_euclidean {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (x : EuclideanSpace ℝ (Fin n)) :
    IsOpen (connectedComponentIn Ω x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyΩ : y ∈ Ω := connectedComponentIn_subset Ω x hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ y hyΩ
  refine Filter.mem_of_superset (ball_mem_nhds y hr) fun z hz ↦ ?_
  have hsub : ball y r ⊆ connectedComponentIn Ω y :=
    (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hball
  rw [connectedComponentIn_eq hy]
  exact hsub hz

/-- Every point in `closure Ω` of a `C^{1,1}` domain `Ω` admits an open neighborhood `W₀` whose
intersection with `Ω` is nonempty and preconnected. -/
private lemma exists_open_nhds_inter_nonempty_isPreconnected {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) :
    ∃ W₀ : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧ (W₀ ∩ Ω).Nonempty ∧ IsPreconnected (W₀ ∩ Ω) := by
  by_cases hx₀Ω : x₀ ∈ Ω
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀Ω
    refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, ?_, ?_⟩
    · rw [inter_eq_left.2 hball]; exact ⟨x₀, mem_ball_self hr⟩
    · rw [inter_eq_left.2 hball]; exact (convex_ball x₀ r).isPreconnected
  · have hx₀_fr : x₀ ∈ frontier Ω := by
      rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx₀, hx₀Ω⟩
    obtain ⟨_, _, _, hcharts⟩ := (isC11Domain_iff hn Ω).1 hΩ
    obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _, _, hchart⟩ :=
      hcharts x₀ hx₀_fr
    obtain ⟨r, hr, hBV⟩ := Metric.isOpen_iff.1 hV (Φ x₀) (hΦUV hx₀U)
    let W₀ : Set (EuclideanSpace ℝ (Fin n)) := U ∩ Φ ⁻¹' ball (Φ x₀) r
    have hW₀_open : IsOpen W₀ := hΦcd.continuousOn.isOpen_inter_preimage hU isOpen_ball
    have hx₀W₀ : x₀ ∈ W₀ := ⟨hx₀U, by rw [mem_preimage]; exact mem_ball_self hr⟩
    let H : Set (EuclideanSpace ℝ (Fin n)) :=
      {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩} ∩ ball (Φ x₀) r
    have hH_conv : Convex ℝ H := by
      refine Convex.inter (fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_) (convex_ball (Φ x₀) r)
      change 0 < (a • y₁ + b • y₂) ⟨0, hn⟩
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'; simpa using hy₂
      · have h1 : 0 < a * y₁ ⟨0, hn⟩ := mul_pos ha' hy₁
        have h2 : 0 ≤ b * y₂ ⟨0, hn⟩ := mul_nonneg hb (le_of_lt hy₂)
        linarith
    have hW₀_eq : W₀ ∩ Ω = Ψ '' H := by
      ext x
      constructor
      · rintro ⟨⟨hxU, hxB⟩, hxΩ⟩
        exact ⟨Φ x, ⟨(hchart x hxU).1 hxΩ, hxB⟩, hL hxU⟩
      · rintro ⟨y, ⟨hy0, hyB⟩, rfl⟩
        have hyV : y ∈ V := hBV hyB
        have hΨU : Ψ y ∈ U := hΨVU hyV
        refine ⟨⟨hΨU, ?_⟩, (hchart (Ψ y) hΨU).2 ?_⟩
        · rw [mem_preimage, hR hyV]; exact hyB
        · rw [hR hyV]; exact hy0
    refine ⟨W₀, hW₀_open, hx₀W₀, mem_closure_iff.1 hx₀ W₀ hW₀_open hx₀W₀, ?_⟩
    rw [hW₀_eq]
    exact hH_conv.isPreconnected.image Ψ (hΨcd.continuousOn.mono fun y hy ↦ hBV hy.2)

/-- Distinct connected components of a `C^{1,1}` domain have disjoint closures. -/
private lemma disjoint_closure_connectedComponentIn {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hne : connectedComponentIn Ω x₁ ≠ connectedComponentIn Ω x₂) :
    Disjoint (closure (connectedComponentIn Ω x₁)) (closure (connectedComponentIn Ω x₂)) := by
  rw [Set.disjoint_iff]
  intro z ⟨hz₁, hz₂⟩
  have hzΩ : z ∈ closure Ω :=
    closure_mono (connectedComponentIn_subset Ω x₁) hz₁
  obtain ⟨W₀, hW₀_open, hzW₀, -, hW₀_pre⟩ :=
    exists_open_nhds_inter_nonempty_isPreconnected hΩ hzΩ
  obtain ⟨y₁, hy₁W, hy₁C⟩ := mem_closure_iff.1 hz₁ W₀ hW₀_open hzW₀
  obtain ⟨y₂, hy₂W, hy₂C⟩ := mem_closure_iff.1 hz₂ W₀ hW₀_open hzW₀
  have hsub₁ : W₀ ∩ Ω ⊆ connectedComponentIn Ω y₁ :=
    hW₀_pre.subset_connectedComponentIn
      ⟨hy₁W, connectedComponentIn_subset Ω x₁ hy₁C⟩ inter_subset_right
  have hy₂C₁ : y₂ ∈ connectedComponentIn Ω x₁ := by
    rw [connectedComponentIn_eq hy₁C]
    exact hsub₁ ⟨hy₂W, connectedComponentIn_subset Ω x₂ hy₂C⟩
  exact hne ((connectedComponentIn_eq hy₂C₁).trans (connectedComponentIn_eq hy₂C).symm)

/-- Each connected component of a `C^{1,1}` domain is itself a `C^{1,1}` domain. -/
private lemma isC11Domain_connectedComponentIn {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ω) :
    IsC11Domain hn (connectedComponentIn Ω z) := by
  let C := connectedComponentIn Ω z
  have hC_open : IsOpen C := isOpen_connectedComponentIn_euclidean hΩ.isOpen z
  rw [isC11Domain_iff]
  refine ⟨hC_open, hΩ.isBounded.subset (connectedComponentIn_subset Ω z),
    ⟨z, mem_connectedComponentIn hz⟩, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_clΩ : x₀ ∈ closure Ω := closure_mono (connectedComponentIn_subset Ω z) hx₀.1
  have hx₀_notΩ : x₀ ∉ Ω := by
    intro hx₀Ω
    have hdisj := disjoint_closure_connectedComponentIn hΩ (x₁ := z) (x₂ := x₀)
    have hnot_eq : connectedComponentIn Ω z ≠ connectedComponentIn Ω x₀ := fun heq ↦
      hx₀.2 (by
        rw [hC_open.interior_eq]
        change x₀ ∈ connectedComponentIn Ω z
        rw [heq]
        exact mem_connectedComponentIn hx₀Ω)
    exact (hdisj hnot_eq).le_bot ⟨hx₀.1, subset_closure (mem_connectedComponentIn hx₀Ω)⟩
  have hx₀_frΩ : x₀ ∈ frontier Ω := by
    rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx₀_clΩ, hx₀_notΩ⟩
  obtain ⟨_, _, _, hcharts⟩ := (isC11Domain_iff hn Ω).1 hΩ
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦlip, hΨlip, hchart⟩ :=
    hcharts x₀ hx₀_frΩ
  obtain ⟨r, hr, hBV⟩ := Metric.isOpen_iff.1 hV (Φ x₀) (hΦUV hx₀U)
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ Φ ⁻¹' ball (Φ x₀) r
  let V' : Set (EuclideanSpace ℝ (Fin n)) := ball (Φ x₀) r
  have hU'_open : IsOpen U' := hΦcd.continuousOn.isOpen_inter_preimage hU isOpen_ball
  have hx₀U' : x₀ ∈ U' := ⟨hx₀U, by rw [mem_preimage]; exact mem_ball_self hr⟩
  let H : Set (EuclideanSpace ℝ (Fin n)) :=
    {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩} ∩ ball (Φ x₀) r
  have hH_conv : Convex ℝ H := by
    refine Convex.inter (fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_) (convex_ball (Φ x₀) r)
    change 0 < (a • y₁ + b • y₂) ⟨0, hn⟩
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using hy₂
    · have h1 : 0 < a * y₁ ⟨0, hn⟩ := mul_pos ha' hy₁
      have h2 : 0 ≤ b * y₂ ⟨0, hn⟩ := mul_nonneg hb (le_of_lt hy₂)
      linarith
  have hU'_eq : U' ∩ Ω = Ψ '' H := by
    ext x
    constructor
    · rintro ⟨⟨hxU, hxB⟩, hxΩ⟩
      exact ⟨Φ x, ⟨(hchart x hxU).1 hxΩ, hxB⟩, hL hxU⟩
    · rintro ⟨y, ⟨hy0, hyB⟩, rfl⟩
      have hyV : y ∈ V := hBV hyB
      have hΨU : Ψ y ∈ U := hΨVU hyV
      refine ⟨⟨hΨU, ?_⟩, (hchart (Ψ y) hΨU).2 ?_⟩
      · rw [mem_preimage, hR hyV]; exact hyB
      · rw [hR hyV]; exact hy0
  have hU'_pre : IsPreconnected (U' ∩ Ω) := by
    rw [hU'_eq]
    exact hH_conv.isPreconnected.image Ψ (hΨcd.continuousOn.mono fun y hy ↦ hBV hy.2)
  obtain ⟨y₀, hy₀U', hy₀C⟩ := mem_closure_iff.1 hx₀.1 U' hU'_open hx₀U'
  have hsubC : U' ∩ Ω ⊆ C := by
    have h1 := hU'_pre.subset_connectedComponentIn
      ⟨hy₀U', connectedComponentIn_subset Ω z hy₀C⟩ inter_subset_right
    rwa [← connectedComponentIn_eq hy₀C] at h1
  refine ⟨U', V', Φ, Ψ, K, hU'_open, isOpen_ball, hx₀U', fun _ hx ↦ hx.2,
    fun y hy ↦ ⟨hΨVU (hBV hy), by rw [mem_preimage, hR (hBV hy)]; exact hy⟩,
    hL.mono inter_subset_left, hR.mono hBV, hΦcd.mono inter_subset_left, hΨcd.mono hBV,
    hΦlip.mono inter_subset_left, hΨlip.mono hBV, fun x hx ↦ ?_⟩
  exact ⟨fun hxC ↦ (hchart x hx.1).1 (connectedComponentIn_subset Ω z hxC),
    fun hpos ↦ hsubC ⟨hx, (hchart x hx.1).2 hpos⟩⟩

/-- **Finite connected-component decomposition of bounded $C^{1,1}$ domains.**
Every bounded $C^{1,1}$ domain $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) decomposes into
finitely many ($m > 0$) nonempty open preconnected $C^{1,1}$ components $C_i$ covering $\Omega$,
with pairwise disjoint compact closures and a positive separation radius $\delta > 0$. -/
theorem IsC11Domain.exists_finite_connectedComponents {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (m : ℕ) (C : Fin m → Opens (EuclideanSpace ℝ (Fin n))) (δ : ℝ),
      0 < m ∧ 0 < δ ∧
      ⨆ i : Fin m, C i = Omega ∧
      (∀ i : Fin m, (C i : Set (EuclideanSpace ℝ (Fin n))).Nonempty) ∧
      (∀ i : Fin m, IsPreconnected (C i : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ i : Fin m, IsC11Domain hn (C i : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Pairwise (fun i j ↦ Disjoint (C i : Set (EuclideanSpace ℝ (Fin n)))
        (C j : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Pairwise (fun i j ↦ Disjoint (closure (C i : Set (EuclideanSpace ℝ (Fin n))))
        (closure (C j : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j →
        ∀ x ∈ closure (C i : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ closure (C j : Set (EuclideanSpace ℝ (Fin n))), δ ≤ dist x y) := by
  classical
  choose W₀ hW₀_open hmemW₀ hneW₀ hpreW₀ using
    fun x : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦
      exists_open_nhds_inter_nonempty_isPreconnected hΩ x.2
  have hcov_cl : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ x : closure (Omega : Set _), W₀ x := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, hmemW₀ ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hΩ.isCompact_closure.elim_finite_subcover W₀ hW₀_open hcov_cl
  let z : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (hneW₀ x).choose
  have hz_mem : ∀ x, z x ∈ W₀ x ∩ (Omega : Set _) := fun x ↦ (hneW₀ x).choose_spec
  let reps : Finset (EuclideanSpace ℝ (Fin n)) := t.image z
  have hreps_Ω : ∀ r ∈ reps, r ∈ (Omega : Set _) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hr
    exact (hz_mem x).2
  let compFin : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
    reps.image (fun r ↦ connectedComponentIn (Omega : Set _) r)
  have hcomp_ne : compFin.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hΩ.nonempty
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.1 (ht (subset_closure hy₀))
    exact ⟨connectedComponentIn (Omega : Set _) (z x),
      Finset.mem_image.2 ⟨z x, Finset.mem_image.2 ⟨x, hx, rfl⟩, rfl⟩⟩
  let m : ℕ := compFin.card
  have hm_pos : 0 < m := Finset.card_pos.2 hcomp_ne
  let e : Fin m ≃ ↥compFin := compFin.equivFin.symm
  have he_mem : ∀ i : Fin m, ∃ r ∈ (Omega : Set _),
      (e i).1 = connectedComponentIn (Omega : Set _) r := fun i ↦ by
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.1 (e i).2
    exact ⟨r, hreps_Ω r hr, hreq.symm⟩
  let C : Fin m → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⟨(e i).1, by
      obtain ⟨r, _, hreq⟩ := he_mem i
      rw [hreq]
      exact isOpen_connectedComponentIn_euclidean Omega.isOpen r⟩
  have hC_nonempty : ∀ i : Fin m, (C i : Set (EuclideanSpace ℝ (Fin n))).Nonempty := fun i ↦ by
    obtain ⟨r, hr, hreq⟩ := he_mem i
    change ((e i).1).Nonempty
    rw [hreq]
    exact ⟨r, mem_connectedComponentIn hr⟩
  have hC_pre : ∀ i : Fin m, IsPreconnected (C i : Set (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    obtain ⟨r, _, hreq⟩ := he_mem i
    change IsPreconnected (e i).1
    rw [hreq]
    exact isPreconnected_connectedComponentIn
  have hC_c11 : ∀ i : Fin m, IsC11Domain hn (C i : Set (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    obtain ⟨r, hr, hreq⟩ := he_mem i
    change IsC11Domain hn (e i).1
    rw [hreq]
    exact isC11Domain_connectedComponentIn hΩ hr
  have hC_disj_cl : Pairwise (fun i j ↦
      Disjoint (closure (C i : Set (EuclideanSpace ℝ (Fin n))))
        (closure (C j : Set (EuclideanSpace ℝ (Fin n))))) := by
    intro i j hij
    obtain ⟨r₁, _, hr₁⟩ := he_mem i
    obtain ⟨r₂, _, hr₂⟩ := he_mem j
    have hne_set : connectedComponentIn (Omega : Set _) r₁ ≠
        connectedComponentIn (Omega : Set _) r₂ := by
      rw [← hr₁, ← hr₂]
      exact fun heq ↦ hij (e.injective (Subtype.ext heq))
    change Disjoint (closure (e i).1) (closure (e j).1)
    rw [hr₁, hr₂]
    exact disjoint_closure_connectedComponentIn hΩ hne_set
  have hC_disj : Pairwise (fun i j ↦ Disjoint (C i : Set (EuclideanSpace ℝ (Fin n)))
      (C j : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun i j hij ↦ (hC_disj_cl hij).mono subset_closure subset_closure
  have hC_sup : ⨆ i : Fin m, C i = Omega := by
    refine Opens.ext (Subset.antisymm ?_ ?_)
    · rw [Opens.coe_iSup]
      refine iUnion_subset fun i ↦ ?_
      obtain ⟨r, _, hreq⟩ := he_mem i
      change (e i).1 ⊆ (Omega : Set _)
      rw [hreq]
      exact connectedComponentIn_subset _ _
    · intro y hyΩ
      rw [Opens.coe_iSup, mem_iUnion]
      obtain ⟨x, hx, hyW⟩ := mem_iUnion₂.1 (ht (subset_closure hyΩ))
      have hy_cc : y ∈ connectedComponentIn (Omega : Set _) (z x) :=
        (hpreW₀ x).subset_connectedComponentIn (hz_mem x) inter_subset_right ⟨hyW, hyΩ⟩
      have hmem_comp : connectedComponentIn (Omega : Set _) (z x) ∈ compFin :=
        Finset.mem_image.2 ⟨z x, Finset.mem_image.2 ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e.symm ⟨_, hmem_comp⟩, ?_⟩
      change y ∈ (e (e.symm ⟨_, hmem_comp⟩)).1
      simpa using hy_cc
  have hpair_sep : ∀ i j : Fin m, i ≠ j → ∃ δ_ij : ℝ, 0 < δ_ij ∧
      ∀ x ∈ closure (C i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (C j : Set (EuclideanSpace ℝ (Fin n))), δ_ij ≤ dist x y := by
    intro i j hij
    have hK_prod : IsCompact (closure (C i : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (C j : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hC_c11 i).isCompact_closure.prod (hC_c11 j).isCompact_closure
    have hne_prod : (closure (C i : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (C j : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
      obtain ⟨x, hx⟩ := hC_nonempty i
      obtain ⟨y, hy⟩ := hC_nonempty j
      exact ⟨(x, y), subset_closure hx, subset_closure hy⟩
    obtain ⟨p, hp_mem, hp_min⟩ := hK_prod.exists_isMinOn hne_prod
      (continuous_fst.dist continuous_snd).continuousOn
    have hpos : 0 < dist p.1 p.2 := dist_pos.2 fun heq ↦
      (hC_disj_cl hij).le_bot ⟨hp_mem.1, heq ▸ hp_mem.2⟩
    exact ⟨dist p.1 p.2, hpos, fun x hx y hy ↦ isMinOn_iff.1 hp_min (x, y) ⟨hx, hy⟩⟩
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hsep_all : ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃i j : Fin m⦄, i ≠ j →
      ∀ x ∈ closure (C i : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (C j : Set (EuclideanSpace ℝ (Fin n))), δ ≤ dist x y := by
    by_cases hp : pairs.Nonempty
    · choose δ_ij hδ_pos hδ_le using
        fun p : pairs ↦ hpair_sep p.1.1 p.1.2 (Finset.mem_filter.1 p.2).2
      let s : Finset ℝ := pairs.attach.image (fun p ↦ δ_ij p)
      have hs_ne : s.Nonempty := by
        obtain ⟨p, hp'⟩ := hp
        exact ⟨δ_ij ⟨p, hp'⟩, Finset.mem_image.2 ⟨⟨p, hp'⟩, Finset.mem_attach _ _, rfl⟩⟩
      refine ⟨s.min' hs_ne, (Finset.lt_min'_iff s hs_ne).2 fun d hd ↦ ?_,
        fun i j hij x hx y hy ↦ ?_⟩
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hd
        exact hδ_pos p
      · have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
        have hmin : s.min' hs_ne ≤ δ_ij ⟨(i, j), hp_mem⟩ :=
          Finset.min'_le s _ (Finset.mem_image.2 ⟨⟨(i, j), hp_mem⟩, Finset.mem_attach _ _, rfl⟩)
        exact hmin.trans (hδ_le ⟨(i, j), hp_mem⟩ x hx y hy)
    · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      exfalso
      exact hp ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hsep_all
  exact ⟨m, C, δ, hm_pos, hδ_pos, hC_sup, hC_nonempty, hC_pre, hC_c11, hC_disj, hC_disj_cl, hδ_le⟩

/-- Helper for `IsC11Domain.union_of_disjoint_closure`: produce a chart at `x₀ ∈ frontier Ω₁`
when `closure Ω₁` is disjoint from `closure Ω₂`. -/
private lemma exists_chart_union_left {n : ℕ} {hn : 0 < n}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₁ : IsC11Domain hn Ω₁)
    (hdisj : Disjoint (closure Ω₁) (closure Ω₂))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀₁ : x₀ ∈ frontier Ω₁) :
    ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
      (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
      ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
      LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
      ∀ x ∈ U, x ∈ Ω₁ ∪ Ω₂ ↔ 0 < Φ x ⟨0, hn⟩ := by
  obtain ⟨_, _, _, hcharts₁⟩ := (isC11Domain_iff hn Ω₁).1 hΩ₁
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦcd, hΨcd, hΦlip, hΨlip, hchart⟩ :=
    hcharts₁ x₀ hx₀₁
  have hnot₂ : x₀ ∈ (closure Ω₂)ᶜ := fun h ↦ hdisj.le_bot ⟨hx₀₁.1, h⟩
  obtain ⟨r, hr, hB_disj⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x₀ hnot₂
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ ball x₀ r
  have hU'_open : IsOpen U' := hU.inter isOpen_ball
  let V' : Set (EuclideanSpace ℝ (Fin n)) := V ∩ Ψ ⁻¹' U'
  have hV'_open : IsOpen V' := hΨcd.continuousOn.isOpen_inter_preimage hV hU'_open
  refine ⟨U', V', Φ, Ψ, K, hU'_open, hV'_open, ⟨hx₀U, mem_ball_self hr⟩,
    fun x hx ↦ ⟨hΦUV hx.1, by rw [mem_preimage, hL hx.1]; exact hx⟩,
    fun _ hy ↦ hy.2, hL.mono inter_subset_left, hR.mono inter_subset_left,
    hΦcd.mono inter_subset_left, hΨcd.mono inter_subset_left,
    hΦlip.mono inter_subset_left, hΨlip.mono inter_subset_left, fun x hx ↦ ?_⟩
  have hnot_Ω₂ : x ∉ Ω₂ := fun hx₂ ↦ hB_disj hx.2 (subset_closure hx₂)
  rw [mem_union, or_iff_left hnot_Ω₂]
  exact hchart x hx.1

/-- The union of two `C^{1,1}` domains with disjoint closures is again a `C^{1,1}` domain. -/
theorem IsC11Domain.union_of_disjoint_closure {n : ℕ} {hn : 0 < n}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₁ : IsC11Domain hn Ω₁) (hΩ₂ : IsC11Domain hn Ω₂)
    (hdisj : Disjoint (closure Ω₁) (closure Ω₂)) :
    IsC11Domain hn (Ω₁ ∪ Ω₂) := by
  rw [isC11Domain_iff]
  refine ⟨hΩ₁.isOpen.union hΩ₂.isOpen, hΩ₁.isBounded.union hΩ₂.isBounded,
    ⟨hΩ₁.nonempty.some, Or.inl hΩ₁.nonempty.some_mem⟩, fun x₀ hx₀ ↦ ?_⟩
  have hcl : closure (Ω₁ ∪ Ω₂) = closure Ω₁ ∪ closure Ω₂ := closure_union
  have hfr_sub : frontier (Ω₁ ∪ Ω₂) ⊆ frontier Ω₁ ∪ frontier Ω₂ := fun x hx ↦ by
    have hxcl : x ∈ closure Ω₁ ∪ closure Ω₂ := hcl ▸ hx.1
    rcases hxcl with hx₁ | hx₂
    · exact Or.inl ⟨hx₁, fun hx_int ↦ hx.2 (by
        rw [(hΩ₁.isOpen.union hΩ₂.isOpen).interior_eq]
        exact Or.inl (hΩ₁.isOpen.interior_eq ▸ hx_int))⟩
    · exact Or.inr ⟨hx₂, fun hx_int ↦ hx.2 (by
        rw [(hΩ₁.isOpen.union hΩ₂.isOpen).interior_eq]
        exact Or.inr (hΩ₂.isOpen.interior_eq ▸ hx_int))⟩
  rcases hfr_sub hx₀ with hx₀₁ | hx₀₂
  · exact exists_chart_union_left hΩ₁ hdisj hx₀₁
  · simpa only [union_comm Ω₂ Ω₁] using
      exists_chart_union_left hΩ₂ hdisj.symm hx₀₂

end TauCeti.PDE
