module

public import PaperLib.GroupTheory.TreeInvariant.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Hausdorff Dimension of Subgroups of Rooted Tree Automorphisms

Develops the relative and absolute Hausdorff dimensions `TreeAut.relHausdorffDim` and
`TreeAut.hausdorffDim` of subgroups of `TreeAut X` via finite-level truncations, closure and
finite-index invariance, and the exact formula for closed iterated wreath subgroups `W_H`, building
on `PaperLib.GroupTheory.TreeInvariant.Topology`.

## Main declarations

- `TreeAut.relHausdorffDim`, `TreeAut.relHausdorffDim_def`,
  `TreeAut.hausdorffDim`, `TreeAut.hausdorffDim_def`
- `TreeAut.relHausdorffDim_nonneg`, `TreeAut.relHausdorffDim_le_one`,
  `TreeAut.relHausdorffDim_mem_Icc`, `TreeAut.relHausdorffDim_mono_right`,
  `TreeAut.relHausdorffDim_bot`, `TreeAut.hausdorffDim_nonneg`,
  `TreeAut.hausdorffDim_le_one`, `TreeAut.hausdorffDim_mem_Icc`,
  `TreeAut.hausdorffDim_mono`, `TreeAut.hausdorffDim_bot`,
  `TreeAut.tendsto_card_map_truncHom_atTop`,
  `TreeAut.tendsto_log_card_map_truncHom_atTop`,
  `TreeAut.relHausdorffDim_self`, `TreeAut.hausdorffDim_top`
- `TreeAut.relHausdorffDim_topologicalClosure_right`,
  `TreeAut.relHausdorffDim_topologicalClosure_left`,
  `TreeAut.hausdorffDim_topologicalClosure`,
  `TreeAut.relHausdorffDim_eq_of_relIndex_ne_zero`,
  `TreeAut.hausdorffDim_eq_of_relIndex_ne_zero`
- `TreeAut.relHausdorffDim_iteratedWreathSubgroup`,
  `TreeAut.hausdorffDim_iteratedWreathSubgroup`,
  `TreeAut.hausdorffDim_iteratedWreathSubgroup_pos_iff`
- `TreeAut.Fin2.hausdorffDim_top`,
  `TreeAut.Fin3.hausdorffDim_iteratedWreathSubgroup_cycle`,
  `TreeAut.Fin3.hausdorffDim_iteratedWreathSubgroup_cycle_pos`,
  `TreeAut.Fin2.exists_nontrivial_relIndex_ne_zero_relHausdorffDim_bot_ne_self`,
  `TreeAut.Fin2.relHausdorffDim_bot_ne_top`
-/

@[expose] public section

open Filter

namespace TreeAut

/-! ### 1. Relative and Absolute Hausdorff Dimension -/

section HausdorffDim

variable {X : Type*}

/-- Relative Hausdorff dimension of a subgroup $H \le \mathrm{Aut}(X^*)$ with respect to a
subgroup $G \le \mathrm{Aut}(X^*)$, defined as
$\liminf_{n \to \infty}
\frac{\log \lvert \mathrm{res}_n(H) \rvert}{\log \lvert \mathrm{res}_n(G) \rvert}$. -/
noncomputable def relHausdorffDim (G H : Subgroup (TreeAut X)) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦
      Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
        Real.log (Nat.card (G.map (TreeAut.truncHom n))))
    Filter.atTop

/-- Definitional unfolding of `TreeAut.relHausdorffDim G H`. -/
theorem relHausdorffDim_def (G H : Subgroup (TreeAut X)) :
    relHausdorffDim G H =
      Filter.liminf
        (fun n : ℕ ↦
          Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
            Real.log (Nat.card (G.map (TreeAut.truncHom n))))
        Filter.atTop := rfl

/-- Hausdorff dimension of a subgroup $G \le \mathrm{Aut}(X^*)$, defined as its relative
Hausdorff dimension `relHausdorffDim ⊤ G` in the full automorphism group. -/
noncomputable def hausdorffDim (G : Subgroup (TreeAut X)) : ℝ :=
  relHausdorffDim ⊤ G

/-- Definitional unfolding of `TreeAut.hausdorffDim G`. -/
theorem hausdorffDim_def (G : Subgroup (TreeAut X)) :
    hausdorffDim G = relHausdorffDim ⊤ G := rfl

private theorem log_natCard_nonneg (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hk)

private theorem relHausdorffDim_term_nonneg (G H : Subgroup (TreeAut X)) (n : ℕ) :
    0 ≤ Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
      Real.log (Nat.card (G.map (TreeAut.truncHom n))) :=
  div_nonneg (log_natCard_nonneg _) (log_natCard_nonneg _)

private theorem card_map_truncHom_pos [Finite X] (H : Subgroup (TreeAut X)) (n : ℕ) :
    0 < Nat.card (H.map (TreeAut.truncHom n)) :=
  Nat.card_pos

private theorem card_map_truncHom_le [Finite X] {H₁ H₂ : Subgroup (TreeAut X)} (h : H₁ ≤ H₂)
    (n : ℕ) :
    Nat.card (H₁.map (TreeAut.truncHom n)) ≤ Nat.card (H₂.map (TreeAut.truncHom n)) :=
  Nat.card_le_card_of_injective (Set.inclusion (Subgroup.map_mono h))
    (Set.inclusion_injective (Subgroup.map_mono h))

private theorem relHausdorffDim_term_mono [Finite X] {G H₁ H₂ : Subgroup (TreeAut X)}
    (h : H₁ ≤ H₂) (n : ℕ) :
    Real.log (Nat.card (H₁.map (TreeAut.truncHom n))) /
        Real.log (Nat.card (G.map (TreeAut.truncHom n))) ≤
      Real.log (Nat.card (H₂.map (TreeAut.truncHom n))) /
        Real.log (Nat.card (G.map (TreeAut.truncHom n))) := by
  refine div_le_div_of_nonneg_right ?_ (log_natCard_nonneg _)
  exact Real.log_le_log (Nat.cast_pos.mpr (card_map_truncHom_pos H₁ n))
    (Nat.cast_le.mpr (card_map_truncHom_le h n))

private theorem relHausdorffDim_term_le_one [Finite X] {G H : Subgroup (TreeAut X)} (hHG : H ≤ G)
    (n : ℕ) :
    Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
      Real.log (Nat.card (G.map (TreeAut.truncHom n))) ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (log_natCard_nonneg _)
  exact Real.log_le_log (Nat.cast_pos.mpr (card_map_truncHom_pos H n))
    (Nat.cast_le.mpr (card_map_truncHom_le hHG n))

private theorem isBoundedUnder_ge_zero (G H : Subgroup (TreeAut X)) :
    atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ ↦
        Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
          Real.log (Nat.card (G.map (TreeAut.truncHom n)))) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (relHausdorffDim_term_nonneg G H))

private theorem isCoboundedUnder_ge_of_le [Finite X] {G H : Subgroup (TreeAut X)} (hHG : H ≤ G) :
    atTop.IsCoboundedUnder (· ≥ ·)
      (fun n : ℕ ↦
        Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
          Real.log (Nat.card (G.map (TreeAut.truncHom n)))) :=
  IsCoboundedUnder.of_frequently_le (a := 1)
    (Frequently.of_forall (relHausdorffDim_term_le_one hHG))

private theorem liminf_eq_zero_of_not_isCoboundedUnder {u : ℕ → ℝ}
    (h : ¬ atTop.IsCoboundedUnder (· ≥ ·) u) :
    Filter.liminf u atTop = 0 := by
  have huniv : {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} = Set.univ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hna : ¬ ∃ᶠ n in atTop, u n ≤ a := fun hfa ↦ h (IsCoboundedUnder.of_frequently_le hfa)
    rw [not_frequently] at hna
    exact hna.mono fun _ hn ↦ le_of_not_ge hn
  rw [Filter.liminf_eq, huniv, Real.sSup_univ]

/-- Relative Hausdorff dimension is always nonnegative. -/
theorem relHausdorffDim_nonneg (G H : Subgroup (TreeAut X)) :
    0 ≤ relHausdorffDim G H := by
  rw [relHausdorffDim_def]
  set u : ℕ → ℝ := fun n ↦
    Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
      Real.log (Nat.card (G.map (TreeAut.truncHom n)))
  by_cases hcb : atTop.IsCoboundedUnder (· ≥ ·) u
  · exact le_liminf_of_le hcb (Eventually.of_forall (relHausdorffDim_term_nonneg G H))
  · exact (liminf_eq_zero_of_not_isCoboundedUnder hcb).ge

/-- Over a finite alphabet $X$, if $H \le G$ then $\dim_G(H) \le 1$. -/
theorem relHausdorffDim_le_one [Finite X] {G H : Subgroup (TreeAut X)} (hHG : H ≤ G) :
    relHausdorffDim G H ≤ 1 := by
  rw [relHausdorffDim_def]
  exact liminf_le_of_frequently_le (Frequently.of_forall (relHausdorffDim_term_le_one hHG))
    (isBoundedUnder_ge_zero G H)

/-- Over a finite alphabet $X$, if $H \le G$ then $\dim_G(H) \in [0, 1]$. -/
theorem relHausdorffDim_mem_Icc [Finite X] {G H : Subgroup (TreeAut X)} (hHG : H ≤ G) :
    relHausdorffDim G H ∈ Set.Icc 0 1 :=
  ⟨relHausdorffDim_nonneg G H, relHausdorffDim_le_one hHG⟩

/-- Monotonicity of relative Hausdorff dimension in the second argument: over a finite alphabet
$X$, $H_1 \le H_2 \le G$ implies $\dim_G(H_1) \le \dim_G(H_2)$. -/
theorem relHausdorffDim_mono_right [Finite X] {G H₁ H₂ : Subgroup (TreeAut X)}
    (h₁₂ : H₁ ≤ H₂) (h₂G : H₂ ≤ G) :
    relHausdorffDim G H₁ ≤ relHausdorffDim G H₂ := by
  rw [relHausdorffDim_def, relHausdorffDim_def]
  exact liminf_le_liminf (Eventually.of_forall (relHausdorffDim_term_mono h₁₂))
    (isBoundedUnder_ge_zero G H₁) (isCoboundedUnder_ge_of_le h₂G)

/-- The relative Hausdorff dimension of the trivial subgroup $\bot$ is $0$. -/
@[simp]
theorem relHausdorffDim_bot (G : Subgroup (TreeAut X)) : relHausdorffDim G ⊥ = 0 := by
  rw [relHausdorffDim_def]
  have hzero : (fun n : ℕ ↦
      Real.log (Nat.card ((⊥ : Subgroup (TreeAut X)).map (TreeAut.truncHom n))) /
        Real.log (Nat.card (G.map (TreeAut.truncHom n)))) = fun _ ↦ 0 := by
    funext n
    simp
  rw [hzero, liminf_const]

/-- Hausdorff dimension is always nonnegative. -/
theorem hausdorffDim_nonneg (G : Subgroup (TreeAut X)) : 0 ≤ hausdorffDim G :=
  relHausdorffDim_nonneg ⊤ G

/-- Over a finite alphabet $X$, every subgroup $G \le \mathrm{Aut}(X^*)$ has Hausdorff dimension at
most $1$. -/
theorem hausdorffDim_le_one [Finite X] (G : Subgroup (TreeAut X)) : hausdorffDim G ≤ 1 :=
  relHausdorffDim_le_one le_top

/-- Over a finite alphabet $X$, every subgroup $G \le \mathrm{Aut}(X^*)$ has Hausdorff dimension in
$[0, 1]$. -/
theorem hausdorffDim_mem_Icc [Finite X] (G : Subgroup (TreeAut X)) :
    hausdorffDim G ∈ Set.Icc 0 1 :=
  relHausdorffDim_mem_Icc le_top

/-- Monotonicity of Hausdorff dimension: over a finite alphabet $X$, $G \le H$ implies
$\dim_{\mathrm{H}}(G) \le \dim_{\mathrm{H}}(H)$. -/
theorem hausdorffDim_mono [Finite X] {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) :
    hausdorffDim G ≤ hausdorffDim H :=
  relHausdorffDim_mono_right hGH le_top

/-- The trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ has Hausdorff dimension $0$. -/
@[simp]
theorem hausdorffDim_bot : hausdorffDim (⊥ : Subgroup (TreeAut X)) = 0 :=
  relHausdorffDim_bot ⊤

/-- Over a finite alphabet $X$, the finite-level truncation cardinalities
$\lvert \mathrm{res}_n(G) \rvert$ of any infinite subgroup $G \le \mathrm{Aut}(X^*)$ tend to
$+\infty$ as $n \to \infty$. -/
theorem tendsto_card_map_truncHom_atTop [Finite X] (G : Subgroup (TreeAut X)) [Infinite G] :
    Tendsto (fun n : ℕ ↦ Nat.card (G.map (TreeAut.truncHom n))) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq G M
  have hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ k : ℕ, TreeAut.truncHom k a.1 ≠ TreeAut.truncHom k b.1 := by
    intro a _ b _ hab
    by_contra! h
    exact hab (Subtype.ext (truncPiHom_injective (funext h)))
  choose sep hsep using hsep
  let sepNat (a b : G) : ℕ :=
    if h : a ∈ S ∧ b ∈ S ∧ a ≠ b then sep a h.1 b h.2.1 h.2.2 else 0
  refine ⟨S.sup fun a ↦ S.sup fun b ↦ sepNat a b, fun n hn ↦ ?_⟩
  have hinj : Set.InjOn (fun a : G ↦ TreeAut.truncHom n a.1) (S : Set G) := by
    intro a ha b hb heq
    by_contra hab
    let k : ℕ := sepNat a b
    have hk_le : k ≤ n := le_trans (le_trans (Finset.le_sup (f := fun b ↦ sepNat a b) hb)
      (Finset.le_sup (f := fun a ↦ S.sup fun b ↦ sepNat a b) ha)) hn
    have hneq : TreeAut.truncHom k a.1 ≠ TreeAut.truncHom k b.1 := by
      have hk_eq : k = sep a ha b hb hab := dite_eq_left_of_eq_true (eq_true ⟨ha, hb, hab⟩)
      rw [hk_eq]
      exact hsep a ha b hb hab
    apply hneq
    rw [← TruncatedTreeAut.castLE_truncHom hk_le a.1,
      ← TruncatedTreeAut.castLE_truncHom hk_le b.1]
    exact congrArg (TruncatedTreeAut.castLE hk_le) heq
  have hsub : ((S.image (fun a : G ↦ TreeAut.truncHom n a.1) : Finset (TruncatedTreeAut X n)) :
      Set (TruncatedTreeAut X n)) ⊆ (G.map (TreeAut.truncHom n) : Set (TruncatedTreeAut X n)) := by
    intro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨a, _, rfl⟩ := hmem
    exact ⟨a.1, a.2, rfl⟩
  rw [← hScard, ← Finset.card_image_of_injOn hinj, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- Over a finite alphabet $X$, $\log \lvert \mathrm{res}_n(G) \rvert \to +\infty$ as $n \to \infty$
for every infinite subgroup $G \le \mathrm{Aut}(X^*)$. -/
theorem tendsto_log_card_map_truncHom_atTop [Finite X] (G : Subgroup (TreeAut X)) [Infinite G] :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.card (G.map (TreeAut.truncHom n)))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_card_map_truncHom_atTop G))

/-- Over a finite alphabet $X$, any infinite subgroup $G \le \mathrm{Aut}(X^*)$ satisfies
$\dim_G(G) = 1$. -/
theorem relHausdorffDim_self [Finite X] (G : Subgroup (TreeAut X)) [Infinite G] :
    relHausdorffDim G G = 1 := by
  rw [relHausdorffDim_def]
  have hpos : ∀ᶠ n in atTop, 0 < Real.log (Nat.card (G.map (TreeAut.truncHom n))) :=
    (tendsto_log_card_map_truncHom_atTop G).eventually_gt_atTop 0
  have hev : (fun n : ℕ ↦
      Real.log (Nat.card (G.map (TreeAut.truncHom n))) /
        Real.log (Nat.card (G.map (TreeAut.truncHom n)))) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    hpos.mono fun _ hn ↦ div_self hn.ne'
  exact (tendsto_const_nhds.congr' hev.symm).liminf_eq

/-- Over a finite nontrivial alphabet $X$, the full rooted tree automorphism group
$\mathrm{Aut}(X^*)$ has Hausdorff dimension $1$. -/
theorem hausdorffDim_top [Finite X] [Nontrivial X] :
    hausdorffDim (⊤ : Subgroup (TreeAut X)) = 1 := by
  have : Infinite (⊤ : Subgroup (TreeAut X)) := isLevelTransitive_top.infinite
  exact relHausdorffDim_self ⊤

end HausdorffDim

/-! ### 2. Closure and Finite-Index Invariance -/

section ClosureAndIndex

variable {X : Type*}

/-- Relative Hausdorff dimension is invariant under taking topological closure in the second
argument: $\dim_G(\overline{H}) = \dim_G(H)$. -/
@[simp]
theorem relHausdorffDim_topologicalClosure_right (G H : Subgroup (TreeAut X)) :
    relHausdorffDim G H.topologicalClosure = relHausdorffDim G H := by
  simp only [relHausdorffDim_def, map_truncHom_topologicalClosure]

/-- Relative Hausdorff dimension is invariant under taking topological closure in the first
argument: $\dim_{\overline{G}}(H) = \dim_G(H)$. -/
@[simp]
theorem relHausdorffDim_topologicalClosure_left (G H : Subgroup (TreeAut X)) :
    relHausdorffDim G.topologicalClosure H = relHausdorffDim G H := by
  simp only [relHausdorffDim_def, map_truncHom_topologicalClosure]

/-- Hausdorff dimension is invariant under taking topological closure:
$\dim_{\mathrm{H}}(\overline{G}) = \dim_{\mathrm{H}}(G)$. -/
@[simp]
theorem hausdorffDim_topologicalClosure (G : Subgroup (TreeAut X)) :
    hausdorffDim G.topologicalClosure = hausdorffDim G :=
  relHausdorffDim_topologicalClosure_right ⊤ G

private theorem card_map_le_card_map_mul_relIndex {K H : Subgroup (TreeAut X)}
    (hKH : K ≤ H) (hidx : K.relIndex H ≠ 0) (n : ℕ) :
    Nat.card (H.map (TreeAut.truncHom n)) ≤
      Nat.card (K.map (TreeAut.truncHom n)) * K.relIndex H := by
  let f := TreeAut.truncHom (X := X) n
  let K' : Subgroup (H.map f) := (K.map f).subgroupOf (H.map f)
  have hdvd : (K.map f).relIndex (H.map f) ∣ K.relIndex H := by
    change K'.index ∣ (K.subgroupOf H).index
    rw [← Subgroup.index_comap_of_surjective K' (f.subgroupMap_surjective H)]
    exact Subgroup.index_dvd_of_le fun x hx ↦ ⟨x.1, hx, rfl⟩
  have hle_idx : (K.map f).relIndex (H.map f) ≤ K.relIndex H :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hidx) hdvd
  have hmul : Nat.card K' * K'.index = Nat.card (H.map f) := Subgroup.card_mul_index K'
  have hK'card : Nat.card K' = Nat.card (K.map f) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.map_mono hKH)).toEquiv
  rw [← hmul, hK'card]
  exact Nat.mul_le_mul_left _ hle_idx

/-- Over a finite alphabet $X$, if $G \le \mathrm{Aut}(X^*)$ is infinite and $K \le H$ has finite
index in $H$ (`K.relIndex H ≠ 0`), then $\dim_G(K) = \dim_G(H)$. -/
theorem relHausdorffDim_eq_of_relIndex_ne_zero [Finite X] {G H K : Subgroup (TreeAut X)}
    [Infinite G] (hKH : K ≤ H) (hidx : K.relIndex H ≠ 0) :
    relHausdorffDim G K = relHausdorffDim G H := by
  rw [relHausdorffDim_def, relHausdorffDim_def]
  set uK : ℕ → ℝ := fun n ↦
    Real.log (Nat.card (K.map (TreeAut.truncHom n))) /
      Real.log (Nat.card (G.map (TreeAut.truncHom n)))
  set uH : ℕ → ℝ := fun n ↦
    Real.log (Nat.card (H.map (TreeAut.truncHom n))) /
      Real.log (Nat.card (G.map (TreeAut.truncHom n)))
  set ε : ℕ → ℝ := fun n ↦
    Real.log (K.relIndex H) / Real.log (Nat.card (G.map (TreeAut.truncHom n)))
  have hK_le_H : ∀ n : ℕ, uK n ≤ uH n := relHausdorffDim_term_mono hKH
  have hH_le_add : ∀ n : ℕ, uH n ≤ ε n + uK n := fun n ↦ by
    have hlogH : Real.log (Nat.card (H.map (TreeAut.truncHom n))) ≤
        Real.log (K.relIndex H) + Real.log (Nat.card (K.map (TreeAut.truncHom n))) := by
      have hposK : (0 : ℝ) < Nat.card (K.map (TreeAut.truncHom n)) :=
        Nat.cast_pos.mpr (card_map_truncHom_pos K n)
      have hposIdx : (0 : ℝ) < K.relIndex H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hidx)
      calc Real.log (Nat.card (H.map (TreeAut.truncHom n)))
          ≤ Real.log ((Nat.card (K.map (TreeAut.truncHom n)) : ℝ) * (K.relIndex H : ℝ)) := by
            refine Real.log_le_log (Nat.cast_pos.mpr (card_map_truncHom_pos H n)) ?_
            exact_mod_cast card_map_le_card_map_mul_relIndex hKH hidx n
        _ = Real.log (K.relIndex H) + Real.log (Nat.card (K.map (TreeAut.truncHom n))) := by
            rw [Real.log_mul hposK.ne' hposIdx.ne', add_comm]
    calc uH n
        ≤ (Real.log (K.relIndex H) + Real.log (Nat.card (K.map (TreeAut.truncHom n)))) /
            Real.log (Nat.card (G.map (TreeAut.truncHom n))) :=
          div_le_div_of_nonneg_right hlogH (log_natCard_nonneg _)
      _ = ε n + uK n := add_div _ _ _
  have hε_tendsto : Tendsto ε atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_card_map_truncHom_atTop G)
  have hε_bdd_above : atTop.IsBoundedUnder (· ≤ ·) ε := hε_tendsto.isBoundedUnder_le
  have hε_bdd_below : atTop.IsBoundedUnder (· ≥ ·) ε := hε_tendsto.isBoundedUnder_ge
  have huK_bdd_below : atTop.IsBoundedUnder (· ≥ ·) uK := isBoundedUnder_ge_zero G K
  have huH_bdd_below : atTop.IsBoundedUnder (· ≥ ·) uH := isBoundedUnder_ge_zero G H
  by_cases hcb : atTop.IsCoboundedUnder (· ≥ ·) uK
  · have hcbH : atTop.IsCoboundedUnder (· ≥ ·) uH := by
      obtain ⟨a, ha⟩ := hcb.frequently_le
      obtain ⟨b, hb⟩ := hε_bdd_above.eventually_le
      refine IsCoboundedUnder.of_frequently_le (a := b + a) ?_
      exact (ha.and_eventually hb).mono fun n ⟨hna, hnb⟩ ↦
        (hH_le_add n).trans (add_le_add hnb hna)
    have hle : Filter.liminf uK atTop ≤ Filter.liminf uH atTop :=
      liminf_le_liminf (Eventually.of_forall hK_le_H) huK_bdd_below hcbH
    have hcb_sum : atTop.IsCoboundedUnder (· ≥ ·) (ε + uK) :=
      isCoboundedUnder_ge_add hε_bdd_above hcb
    have hge : Filter.liminf uH atTop ≤ Filter.liminf uK atTop := by
      calc Filter.liminf uH atTop
          ≤ Filter.liminf (ε + uK) atTop :=
            liminf_le_liminf (Eventually.of_forall hH_le_add) huH_bdd_below hcb_sum
        _ ≤ Filter.limsup ε atTop + Filter.liminf uK atTop :=
            liminf_add_le hε_bdd_below hε_bdd_above huK_bdd_below hcb
        _ = 0 + Filter.liminf uK atTop := by rw [hε_tendsto.limsup_eq]
        _ = Filter.liminf uK atTop := zero_add _
    exact le_antisymm hle hge
  · have hcbH : ¬ atTop.IsCoboundedUnder (· ≥ ·) uH := fun hH ↦ by
      obtain ⟨a, ha⟩ := hH.frequently_le
      exact hcb (IsCoboundedUnder.of_frequently_le (ha.mono fun n hn ↦ (hK_le_H n).trans hn))
    rw [liminf_eq_zero_of_not_isCoboundedUnder hcb,
      liminf_eq_zero_of_not_isCoboundedUnder hcbH]

/-- Over a finite nontrivial alphabet $X$, if $K \le H \le \mathrm{Aut}(X^*)$ has finite index in
$H$ (`K.relIndex H ≠ 0`), then $\dim_{\mathrm{H}}(K) = \dim_{\mathrm{H}}(H)$. -/
theorem hausdorffDim_eq_of_relIndex_ne_zero [Finite X] [Nontrivial X]
    {H K : Subgroup (TreeAut X)} (hKH : K ≤ H) (hidx : K.relIndex H ≠ 0) :
    hausdorffDim K = hausdorffDim H := by
  have : Infinite (⊤ : Subgroup (TreeAut X)) := isLevelTransitive_top.infinite
  exact relHausdorffDim_eq_of_relIndex_ne_zero hKH hidx

end ClosureAndIndex

/-! ### 3. Hausdorff Dimension of Iterated Wreath Subgroups -/

section IteratedWreath

variable {X : Type*}

private theorem iteratedWreathSubgroup_top (X : Type*) :
    iteratedWreathSubgroup X (⊤ : Subgroup (Equiv.Perm X)) = ⊤ := by
  ext g
  simp

private theorem card_map_truncHom_iteratedWreathSubgroup [Fintype X]
    (H : Subgroup (Equiv.Perm X)) (n : ℕ) :
    Nat.card ((iteratedWreathSubgroup X H).map (TreeAut.truncHom n)) =
      Nat.card H ^ (∑ k ∈ Finset.range n, Fintype.card X ^ k) :=
  TruncatedTreeAut.card_iteratedWreathSubgroup H n

/-- Over a finite alphabet $X$, the relative Hausdorff dimension between two iterated wreath
subgroups $W_G, W_H \le \mathrm{Aut}(X^*)$ equals
$\frac{\log \lvert H \rvert}{\log \lvert G \rvert}$. -/
theorem relHausdorffDim_iteratedWreathSubgroup [Finite X] (G H : Subgroup (Equiv.Perm X)) :
    relHausdorffDim (iteratedWreathSubgroup X G) (iteratedWreathSubgroup X H) =
      Real.log (Nat.card H) / Real.log (Nat.card G) := by
  let _ := Fintype.ofFinite X
  rw [relHausdorffDim_def]
  have hev : (fun n : ℕ ↦
      Real.log (Nat.card ((iteratedWreathSubgroup X H).map (TreeAut.truncHom n))) /
        Real.log (Nat.card ((iteratedWreathSubgroup X G).map (TreeAut.truncHom n)))) =ᶠ[atTop]
      fun _ ↦ Real.log (Nat.card H) / Real.log (Nat.card G) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    set S : ℕ := ∑ k ∈ Finset.range n, Fintype.card X ^ k
    have hSpos : 0 < S :=
      lt_of_lt_of_le (by simp)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn))
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSpos.ne'
    rw [card_map_truncHom_iteratedWreathSubgroup H n,
      card_map_truncHom_iteratedWreathSubgroup G n]
    push_cast
    rw [Real.log_pow, Real.log_pow, mul_div_mul_left _ _ hS_ne]
  exact (tendsto_const_nhds.congr' hev.symm).liminf_eq

/-- Over a finite alphabet $X$, the Hausdorff dimension of the iterated wreath subgroup $W_H$ for
$H \le \mathrm{Sym}(X)$ is $\frac{\log \lvert H \rvert}{\log (\lvert X \rvert!)}$. -/
theorem hausdorffDim_iteratedWreathSubgroup [Fintype X] (H : Subgroup (Equiv.Perm X)) :
    hausdorffDim (iteratedWreathSubgroup X H) =
      Real.log (Nat.card H) / Real.log (Nat.factorial (Fintype.card X)) := by
  rw [hausdorffDim_def, ← iteratedWreathSubgroup_top X,
    relHausdorffDim_iteratedWreathSubgroup ⊤ H]
  have htop : Nat.card (⊤ : Subgroup (Equiv.Perm X)) = (Fintype.card X).factorial := by
    rw [Nat.card_congr (Subgroup.topEquiv (G := Equiv.Perm X)).toEquiv, Nat.card_perm,
      Nat.card_eq_fintype_card]
  rw [htop]

/-- Over a finite alphabet $X$, the iterated wreath subgroup $W_H$ has strictly positive Hausdorff
dimension if and only if $H \le \mathrm{Sym}(X)$ is nontrivial. -/
theorem hausdorffDim_iteratedWreathSubgroup_pos_iff [Finite X] (H : Subgroup (Equiv.Perm X)) :
    0 < hausdorffDim (iteratedWreathSubgroup X H) ↔ Nontrivial H := by
  let _ := Fintype.ofFinite X
  rw [hausdorffDim_iteratedWreathSubgroup H]
  by_cases hX : 1 < Fintype.card X
  · have hfac : 1 < (Fintype.card X).factorial := by
      have h2 : 2 ≤ Fintype.card X := hX
      exact lt_of_lt_of_le (by decide) (Nat.factorial_le h2)
    have hden_pos : 0 < Real.log (Nat.factorial (Fintype.card X)) :=
      Real.log_pos (Nat.one_lt_cast.mpr hfac)
    rw [div_pos_iff_of_pos_right hden_pos, Real.log_pos_iff (Nat.cast_nonneg _),
      Nat.one_lt_cast, Finite.one_lt_card_iff_nontrivial]
  · have hsubX : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hX)
    have hcard : Fintype.card X = 0 ∨ Fintype.card X = 1 := by
      have : Fintype.card X ≤ 1 := not_lt.mp hX
      omega
    have hfac1 : (Fintype.card X).factorial = 1 := by
      rcases hcard with h | h <;> simp [h]
    simp only [hfac1, Nat.cast_one, Real.log_one, div_zero, lt_self_iff_false, false_iff]
    exact not_nontrivial H

end IteratedWreath

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: $\dim_{\mathrm{H}}(\mathrm{Aut}(\{0, 1\}^*)) = 1$. -/
theorem Fin2.hausdorffDim_top : hausdorffDim (⊤ : Subgroup (TreeAut (Fin 2))) = 1 :=
  TreeAut.hausdorffDim_top

/-- Positive witness on `Fin 3`: the iterated wreath subgroup of the $3$-cycle subgroup
$\langle (0\,1\,2) \rangle \le \mathrm{Sym}(\mathrm{Fin}\,3)$ has Hausdorff dimension
$\frac{\log 3}{\log 6}$. -/
theorem Fin3.hausdorffDim_iteratedWreathSubgroup_cycle :
    hausdorffDim
        (iteratedWreathSubgroup (Fin 3) (Subgroup.zpowers (Equiv.addRight (1 : Fin 3)))) =
      Real.log 3 / Real.log 6 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  have hσ3 : σ ^ 3 = 1 := by ext x; fin_cases x <;> decide
  have hσ1 : σ ≠ 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp [σ] at h0
  have hord : orderOf σ = 3 := orderOf_eq_prime hσ3 hσ1
  have hcard : Nat.card (Subgroup.zpowers σ) = 3 := by
    rw [Nat.card_zpowers, hord]
  rw [hausdorffDim_iteratedWreathSubgroup, hcard]
  norm_num

/-- Positive witness on `Fin 3`: the iterated wreath subgroup of $\langle (0\,1\,2) \rangle$ has
strictly positive Hausdorff dimension. -/
theorem Fin3.hausdorffDim_iteratedWreathSubgroup_cycle_pos :
    0 < hausdorffDim
      (iteratedWreathSubgroup (Fin 3) (Subgroup.zpowers (Equiv.addRight (1 : Fin 3)))) := by
  rw [hausdorffDim_iteratedWreathSubgroup_pos_iff]
  refine ⟨⟨⟨Equiv.addRight (1 : Fin 3), Subgroup.mem_zpowers _⟩, 1, ?_⟩⟩
  intro h
  have h0 := DFunLike.congr_fun (congrArg Subtype.val h) 0
  simp at h0

/-- Negative witness on `Fin 2` showing `Infinite G` cannot be dropped from
`relHausdorffDim_eq_of_relIndex_ne_zero`: for the finite order-$2$ subgroup
$G = \mathrm{ext}_1(\mathrm{Aut}(\{0, 1\}^{[1]})) \le \mathrm{Aut}(\{0, 1\}^*)$,
$\bot \le G$ has finite relative index $2 \ne 0$ in $G$, yet
$\dim_G(\bot) = 0 \ne 1 = \dim_G(G)$. -/
theorem Fin2.exists_nontrivial_relIndex_ne_zero_relHausdorffDim_bot_ne_self :
    ∃ G : Subgroup (TreeAut (Fin 2)),
      Nontrivial G ∧ (⊥ : Subgroup (TreeAut (Fin 2))).relIndex G ≠ 0 ∧
        relHausdorffDim G ⊥ ≠ relHausdorffDim G G := by
  set G : Subgroup (TreeAut (Fin 2)) :=
    (⊤ : Subgroup (TruncatedTreeAut (Fin 2) 1)).map (TruncatedTreeAut.extendHom 1)
  have hcard1 : Nat.card (TruncatedTreeAut (Fin 2) 1) = 2 := by
    rw [TruncatedTreeAut.card_one, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hcardG : Nat.card G = 2 := by
    dsimp only [G]
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _
      (TruncatedTreeAut.extendHom_injective 1)).toEquiv.symm,
      Nat.card_congr (Subgroup.topEquiv (G := TruncatedTreeAut (Fin 2) 1)).toEquiv, hcard1]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hidx : (⊥ : Subgroup (TreeAut (Fin 2))).relIndex G ≠ 0 := by
    rw [Subgroup.relIndex_bot_left, hcardG]
    decide
  have hev : (fun n : ℕ ↦
      Real.log (Nat.card (G.map (TreeAut.truncHom n))) /
        Real.log (Nat.card (G.map (TreeAut.truncHom n)))) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    have hcard_map : Nat.card (G.map (TreeAut.truncHom n)) = 2 := by
      have hsurj : Function.Surjective ((TreeAut.truncHom (X := Fin 2) n).subgroupMap G) :=
        (TreeAut.truncHom n).subgroupMap_surjective G
      have hinj' : Function.Injective ((TreeAut.truncHom (X := Fin 2) n).subgroupMap G) := by
        intro a b hab
        rcases a with ⟨_, ha⟩
        rcases b with ⟨_, hb⟩
        rw [Subgroup.mem_map] at ha hb
        rcases ha with ⟨p, -, rfl⟩
        rcases hb with ⟨q, -, rfl⟩
        have hpq1 : p = q := by
          have h1 := congrArg (TruncatedTreeAut.castLE hn) (congrArg Subtype.val hab)
          simpa using h1
        subst hpq1
        rfl
      rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj', hsurj⟩), hcardG]
    rw [hcard_map]
    exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  have hself : relHausdorffDim G G = 1 := by
    rw [relHausdorffDim_def]
    exact (tendsto_const_nhds.congr' hev.symm).liminf_eq
  refine ⟨G, hnt, hidx, ?_⟩
  rw [relHausdorffDim_bot, hself]
  norm_num

/-- Negative witness on `Fin 2` showing finite relative index `K.relIndex H ≠ 0` cannot be
dropped from `relHausdorffDim_eq_of_relIndex_ne_zero`: $\dim_{\mathrm{H}}(\bot) = 0 \ne 1 =
\dim_{\mathrm{H}}(\top)$. -/
theorem Fin2.relHausdorffDim_bot_ne_top :
    relHausdorffDim (⊤ : Subgroup (TreeAut (Fin 2))) ⊥ ≠
      relHausdorffDim (⊤ : Subgroup (TreeAut (Fin 2))) ⊤ := by
  rw [relHausdorffDim_bot, ← hausdorffDim_def, hausdorffDim_top]
  norm_num

end Witnesses

end TreeAut
