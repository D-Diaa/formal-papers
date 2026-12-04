module

public import PaperLib.Analysis.TranslationalTiling.BoundedDistance

/-!
# One-Dimensional Bounded-Discrepancy Characterization for Scaled Lattices

Proves the one-dimensional bounded-discrepancy characterization for bounded-distance equivalence
to a scaled integer lattice $\alpha\mathbb{Z}$ ($\alpha > 0$): a `Delone.DeloneSet ℝ` is
bounded-distance equivalent to `Delone.scaledIntLattice α` if and only if its closed-interval
discrepancy $|\#(D \cap [x, x + r]) - r/\alpha|$ is uniformly bounded over all $x \in \mathbb{R}$
and $r \ge 0$, together with half-open interval variants, unbounded-discrepancy obstructions, and
domain witnesses, under standard Lean axioms.

## Main declarations

- `Delone.BoundedDistanceEquiv.hasUniformDensityReal_scaledIntLattice`,
  `Delone.BoundedDistanceEquiv.exists_inter_Icc_discrepancy_le`,
  `Delone.BoundedDistanceEquiv.exists_inter_Ico_discrepancy_le`,
  `Delone.not_boundedDistanceEquiv_scaledIntLattice_of_unbounded_Ico`: necessity of uniform
  density $\alpha^{-1}$, uniform closed/half-open interval discrepancy bounds, and the unbounded
  half-open interval discrepancy obstruction.
- `Delone.boundedDistanceEquiv_scaledIntLattice_of_inter_Icc_discrepancy_le`,
  `Delone.boundedDistanceEquiv_scaledIntLattice_iff`: sufficiency via order-preserving signed rank
  enumeration and full iff characterization for `Delone.DeloneSet ℝ`.
- `Delone.boundedDistanceEquiv_scaledIntDeloneSet_self`,
  `Delone.not_boundedDistanceEquiv_scaledIntDeloneSet_one_two`: positive and negative witnesses on
  `Delone.DeloneSet ℝ`.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise

namespace Delone

/-! ### 1. Necessity and Unbounded-Discrepancy Obstruction -/

section Necessity

/-- **Necessity (uniform density)**: if $\Lambda \subseteq \mathbb{R}$ is bounded-distance
equivalent to $\alpha\mathbb{Z}$ ($\alpha > 0$), then $\Lambda$ has uniform density
$\alpha^{-1}$. -/
theorem BoundedDistanceEquiv.hasUniformDensityReal_scaledIntLattice {Λ : Set ℝ} {α : ℝ}
    (hα : 0 < α) (h : BoundedDistanceEquiv Λ (scaledIntLattice α)) :
    MeasureTheory.HasUniformDensityReal Λ α⁻¹ :=
  h.symm.hasUniformDensityReal (Delone.hasUniformDensityReal_scaledIntLattice hα)

private lemma ncard_inter_Ico_le_Icc (Λ : Set ℝ) {x r : ℝ}
    (hfin : (Λ ∩ Set.Icc x (x + r)).Finite) :
    (Λ ∩ Set.Ico x (x + r)).Finite ∧
      (Λ ∩ Set.Ico x (x + r)).ncard ≤ (Λ ∩ Set.Icc x (x + r)).ncard ∧
      (Λ ∩ Set.Icc x (x + r)).ncard ≤ (Λ ∩ Set.Ico x (x + r)).ncard + 1 := by
  have hsub1 : Λ ∩ Set.Ico x (x + r) ⊆ Λ ∩ Set.Icc x (x + r) :=
    Set.inter_subset_inter_right Λ Set.Ico_subset_Icc_self
  have hfin_Ico : (Λ ∩ Set.Ico x (x + r)).Finite := hfin.subset hsub1
  have hle1 : (Λ ∩ Set.Ico x (x + r)).ncard ≤ (Λ ∩ Set.Icc x (x + r)).ncard :=
    Set.ncard_le_ncard hsub1 hfin
  have hsub2 : Λ ∩ Set.Icc x (x + r) ⊆ (Λ ∩ Set.Ico x (x + r)) ∪ {x + r} := by
    intro y ⟨hy, hxy1, hxy2⟩
    rcases lt_or_eq_of_le hxy2 with hlt | rfl
    · exact Or.inl ⟨hy, hxy1, hlt⟩
    · exact Or.inr rfl
  have hle2 : (Λ ∩ Set.Icc x (x + r)).ncard ≤ (Λ ∩ Set.Ico x (x + r)).ncard + 1 := by
    calc (Λ ∩ Set.Icc x (x + r)).ncard
        ≤ ((Λ ∩ Set.Ico x (x + r)) ∪ {x + r}).ncard :=
          Set.ncard_le_ncard hsub2 (hfin_Ico.union (Set.finite_singleton _))
      _ ≤ (Λ ∩ Set.Ico x (x + r)).ncard + ({x + r} : Set ℝ).ncard :=
          Set.ncard_union_le _ _
      _ = (Λ ∩ Set.Ico x (x + r)).ncard + 1 := by simp
  exact ⟨hfin_Ico, hle1, hle2⟩

/-- **Necessity (closed intervals)**: if $\Lambda \subseteq \mathbb{R}$ is bounded-distance
equivalent to $\alpha\mathbb{Z}$ ($\alpha > 0$), then $\Lambda$ has uniformly bounded
closed-interval discrepancy $|\#(\Lambda \cap [x, x + r]) - r/\alpha| \le B$. -/
theorem BoundedDistanceEquiv.exists_inter_Icc_discrepancy_le {Λ : Set ℝ} {α : ℝ} (hα : 0 < α)
    (h : BoundedDistanceEquiv Λ (scaledIntLattice α)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x r : ℝ, 0 ≤ r →
      (Λ ∩ Set.Icc x (x + r)).Finite ∧
      |((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) - r / α| ≤ B := by
  have hfin_L : ∀ a b : ℝ, (Λ ∩ Set.Icc a b).Finite :=
    h.finite_inter_Icc_iff.mpr (finite_scaledIntLattice_inter_Icc hα)
  rw [boundedDistanceEquiv_iff] at h
  obtain ⟨e, C, hC, he⟩ := h
  refine ⟨2 * C / α + 1, by positivity, fun x r hr ↦ ?_⟩
  refine ⟨hfin_L x (x + r), ?_⟩
  have hupp : ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) ≤ r / α + (2 * C / α + 1) := by
    have h1 : (Λ ∩ Set.Icc x (x + r)).ncard ≤
        (scaledIntLattice α ∩ Set.Icc (x - C) (x + r + C)).ncard :=
      BoundedDistanceEquiv.ncard_inter_Icc_le he (finite_scaledIntLattice_inter_Icc hα _ _)
    have h2 := (abs_le.mp (abs_ncard_scaledIntLattice_inter_Icc_sub_le hα
      (a := x - C) (b := x + r + C) (by linarith))).2
    have h3 : (x + r + C - (x - C)) / α = r / α + 2 * C / α := by ring
    linarith [show ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) ≤
      ((scaledIntLattice α ∩ Set.Icc (x - C) (x + r + C)).ncard : ℝ) from by exact_mod_cast h1]
  have hlow : r / α - (2 * C / α + 1) ≤ ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) := by
    rcases lt_or_ge r (2 * C) with hr_lt | hr_ge
    · have h0 : (0 : ℝ) ≤ ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) := Nat.cast_nonneg _
      have hdiv : r / α ≤ 2 * C / α := div_le_div_of_nonneg_right hr_lt.le hα.le
      linarith
    · have h1 : (scaledIntLattice α ∩ Set.Icc (x + C) (x + r - C)).ncard ≤
          (Λ ∩ Set.Icc x (x + r)).ncard := by
        have hcard := BoundedDistanceEquiv.ncard_inter_Icc_le (e := e.symm) (C := C)
          (fun y ↦ by simpa [dist_comm] using he (e.symm y))
          (a := x + C) (b := x + r - C)
          (by rw [show x + C - C = x by ring, show x + r - C + C = x + r by ring]
              exact hfin_L x (x + r))
        rwa [show x + C - C = x by ring, show x + r - C + C = x + r by ring] at hcard
      have h2 := (abs_le.mp (abs_ncard_scaledIntLattice_inter_Icc_sub_le hα
        (a := x + C) (b := x + r - C) (by linarith))).1
      have h3 : (x + r - C - (x + C)) / α = r / α - 2 * C / α := by ring
      linarith [show ((scaledIntLattice α ∩ Set.Icc (x + C) (x + r - C)).ncard : ℝ) ≤
        ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) from by exact_mod_cast h1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Necessity (half-open intervals)**: if $\Lambda \subseteq \mathbb{R}$ is bounded-distance
equivalent to $\alpha\mathbb{Z}$ ($\alpha > 0$), then $\Lambda$ has uniformly bounded half-open
interval discrepancy $|\#(\Lambda \cap [x, x + r)) - r/\alpha| \le B$. -/
theorem BoundedDistanceEquiv.exists_inter_Ico_discrepancy_le {Λ : Set ℝ} {α : ℝ} (hα : 0 < α)
    (h : BoundedDistanceEquiv Λ (scaledIntLattice α)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x r : ℝ, 0 ≤ r →
      (Λ ∩ Set.Ico x (x + r)).Finite ∧
      |((Λ ∩ Set.Ico x (x + r)).ncard : ℝ) - r / α| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := h.exists_inter_Icc_discrepancy_le hα
  refine ⟨B + 1, by linarith, fun x r hr ↦ ?_⟩
  obtain ⟨hfin, hIcc⟩ := hbound x r hr
  obtain ⟨hfin_Ico, hle1, hle2⟩ := ncard_inter_Ico_le_Icc Λ hfin
  refine ⟨hfin_Ico, ?_⟩
  have h1 : ((Λ ∩ Set.Ico x (x + r)).ncard : ℝ) ≤ ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) := by
    exact_mod_cast hle1
  have h2 : ((Λ ∩ Set.Icc x (x + r)).ncard : ℝ) ≤ ((Λ ∩ Set.Ico x (x + r)).ncard + 1 : ℝ) := by
    exact_mod_cast hle2
  obtain ⟨hlo, hhi⟩ := abs_le.mp hIcc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Unbounded-discrepancy obstruction**: if $\Lambda \subseteq \mathbb{R}$ has uniform density
$D$ and unbounded half-open interval discrepancy $|\#(\Lambda \cap [x, x + r)) - D r|$, then
$\Lambda$ is not bounded-distance equivalent to $\alpha\mathbb{Z}$ for any $\alpha > 0$. -/
theorem not_boundedDistanceEquiv_scaledIntLattice_of_unbounded_Ico
    {Λ : Set ℝ} {D : ℝ} (hD : MeasureTheory.HasUniformDensityReal Λ D)
    (hunb : ∀ B : ℝ, ∃ x r : ℝ, 0 ≤ r ∧ (Λ ∩ Set.Ico x (x + r)).Finite ∧
      B < |((Λ ∩ Set.Ico x (x + r)).ncard : ℝ) - D * r|)
    {α : ℝ} (hα : 0 < α) : ¬ BoundedDistanceEquiv Λ (scaledIntLattice α) := by
  intro hbde
  have hD_inv : D = α⁻¹ :=
    hD.unique (hbde.symm.hasUniformDensityReal (hasUniformDensityReal_scaledIntLattice hα))
  obtain ⟨B, _, hbound⟩ := hbde.exists_inter_Ico_discrepancy_le hα
  obtain ⟨x, r, hr, _, hgt⟩ := hunb B
  have hle := (hbound x r hr).2
  rw [hD_inv, inv_mul_eq_div] at hgt
  linarith

end Necessity

/-! ### 2. Sufficiency via Signed Rank Enumeration and Full Characterization -/

section Sufficiency

private lemma finite_deloneSet_inter_Icc (D : DeloneSet ℝ) (a b : ℝ) :
    ((D : Set ℝ) ∩ Set.Icc a b).Finite := by
  let δ : ℝ := D.packingRadius
  have hδ : 0 < δ := D.packingRadius_pos
  let f : ℝ → ℤ := fun x ↦ ⌊x / δ⌋
  have hinj : Set.InjOn f ((D : Set ℝ) ∩ Set.Icc a b) := by
    intro x hx y hy hxy
    by_contra hne
    have hsep := D.packingRadius_lt_dist_of_mem_ne hx.1 hy.1 hne
    have hfl1 : (f x : ℝ) ≤ x / δ ∧ x / δ < (f x : ℝ) + 1 :=
      ⟨Int.floor_le (x / δ), Int.lt_floor_add_one (x / δ)⟩
    have hfl2 : (f y : ℝ) ≤ y / δ ∧ y / δ < (f y : ℝ) + 1 :=
      ⟨Int.floor_le (y / δ), Int.lt_floor_add_one (y / δ)⟩
    rw [hxy] at hfl1
    have hdiff : |x / δ - y / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdist : dist x y < δ := by
      rw [Real.dist_eq]
      have hmul : |x - y| = δ * |x / δ - y / δ| := calc
        |x - y| = |δ * (x / δ - y / δ)| := by congr 1; field_simp [hδ.ne']
        _ = |δ| * |x / δ - y / δ| := abs_mul _ _
        _ = δ * |x / δ - y / δ| := by rw [abs_of_pos hδ]
      rw [hmul]
      nlinarith
    exact hsep.not_ge hdist.le
  have himg_sub : f '' ((D : Set ℝ) ∩ Set.Icc a b) ⊆ (Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋ : Set ℤ) := by
    rintro _ ⟨x, ⟨_, hxa, hxb⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hxa hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hxb hδ.le)⟩
  exact ((Finset.finite_toSet _).subset himg_sub).of_finite_image hinj

private lemma finite_deloneSet_inter_Ico (D : DeloneSet ℝ) (a b : ℝ) :
    ((D : Set ℝ) ∩ Set.Ico a b).Finite :=
  (finite_deloneSet_inter_Icc D a b).subset
    (Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self)

private noncomputable def deloneRank (D : DeloneSet ℝ) (y : ↥(D : Set ℝ)) : ℤ :=
  if 0 ≤ (y : ℝ) then (((D : Set ℝ) ∩ Set.Ico 0 (y : ℝ)).ncard : ℤ)
  else -((((D : Set ℝ) ∩ Set.Ico (y : ℝ) 0).ncard : ℤ))

private lemma deloneRank_strictMono (D : DeloneSet ℝ) :
    ∀ x y : ↥(D : Set ℝ), (x : ℝ) < (y : ℝ) → deloneRank D x < deloneRank D y := by
  intro x y hxy
  unfold deloneRank
  split_ifs with hx hy hy
  · have hsub : (D : Set ℝ) ∩ Set.Ico 0 (x : ℝ) ⊂ (D : Set ℝ) ∩ Set.Ico 0 (y : ℝ) :=
      ⟨Set.inter_subset_inter_right _ (Set.Ico_subset_Ico_right hxy.le),
        fun h ↦ (h ⟨x.2, hx, hxy⟩).2.2.false⟩
    have hlt := Set.ncard_lt_ncard hsub (finite_deloneSet_inter_Ico D 0 y)
    exact_mod_cast hlt
  · exact absurd (hx.trans hxy.le) hy
  · have hne : ((D : Set ℝ) ∩ Set.Ico (x : ℝ) 0).Nonempty :=
      ⟨x.1, x.2, le_rfl, lt_of_not_ge hx⟩
    have hpos : 0 < ((D : Set ℝ) ∩ Set.Ico (x : ℝ) 0).ncard :=
      (Set.ncard_pos (finite_deloneSet_inter_Ico D x 0)).mpr hne
    have hnonneg : (0 : ℤ) ≤ (((D : Set ℝ) ∩ Set.Ico 0 (y : ℝ)).ncard : ℤ) :=
      Nat.cast_nonneg _
    omega
  · have hsub : (D : Set ℝ) ∩ Set.Ico (y : ℝ) 0 ⊂ (D : Set ℝ) ∩ Set.Ico (x : ℝ) 0 :=
      ⟨Set.inter_subset_inter_right _ (Set.Ico_subset_Ico_left hxy.le),
        fun h ↦ hxy.not_ge (h ⟨x.2, le_rfl, lt_of_not_ge hx⟩).2.1⟩
    have hlt := Set.ncard_lt_ncard hsub (finite_deloneSet_inter_Ico D x 0)
    omega

private lemma deloneRank_surjective_nonneg (D : DeloneSet ℝ)
    (hgrow : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ n < ((D : Set ℝ) ∩ Set.Ico 0 R).ncard) (n : ℕ) :
    ∃ y : ↥(D : Set ℝ), deloneRank D y = n := by
  classical
  obtain ⟨R, _, hR⟩ := hgrow n
  have hfinR := finite_deloneSet_inter_Ico D 0 R
  let F : Finset ℝ := hfinR.toFinset
  have hFcard : n + 1 ≤ F.card := by simpa [F, Set.ncard_eq_toFinset_card _ hfinR] using hR
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let y₀ : ℝ := F.max' hFne
  have hy₀F : y₀ ∈ F := Finset.max'_mem F hFne
  have hy₀_mem : y₀ ∈ (D : Set ℝ) ∩ Set.Ico 0 R := hfinR.mem_toFinset.mp hy₀F
  have hIco_y₀ : (D : Set ℝ) ∩ Set.Ico 0 y₀ = (F : Set ℝ) \ {y₀} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff, F, hfinR.mem_toFinset]
    refine ⟨fun ⟨hz, hz0, hzy⟩ ↦ ⟨⟨hz, hz0, hzy.trans hy₀_mem.2.2⟩, hzy.ne⟩,
      fun ⟨⟨hz, hz0, hzR⟩, hne⟩ ↦ ⟨hz, hz0, lt_of_le_of_ne
        (F.le_max' z (hfinR.mem_toFinset.mpr ⟨hz, hz0, hzR⟩)) hne⟩⟩
  have hy₀_cnt : n ≤ ((D : Set ℝ) ∩ Set.Ico 0 y₀).ncard := by
    rw [hIco_y₀, Set.ncard_sdiff_singleton_of_mem (Finset.mem_coe.mpr hy₀F),
      Set.ncard_coe_finset]
    omega
  let F' : Finset ℝ := F.filter fun y ↦ n ≤ ((D : Set ℝ) ∩ Set.Ico 0 y).ncard
  have hF'ne : F'.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀F, hy₀_cnt⟩⟩
  let y : ℝ := F'.min' hF'ne
  have hyF' : y ∈ F' := Finset.min'_mem F' hF'ne
  have hyF : y ∈ F := (Finset.mem_filter.mp hyF').1
  have hy_cnt : n ≤ ((D : Set ℝ) ∩ Set.Ico 0 y).ncard := (Finset.mem_filter.mp hyF').2
  have hy_mem : y ∈ (D : Set ℝ) ∩ Set.Ico 0 R := hfinR.mem_toFinset.mp hyF
  have hy_eq : ((D : Set ℝ) ∩ Set.Ico 0 y).ncard = n := by
    by_contra hne
    have hlt : n + 1 ≤ ((D : Set ℝ) ∩ Set.Ico 0 y).ncard := by omega
    have hfin_y := finite_deloneSet_inter_Ico D 0 y
    let G : Finset ℝ := hfin_y.toFinset
    have hGcard : n + 1 ≤ G.card := by simpa [G, Set.ncard_eq_toFinset_card _ hfin_y] using hlt
    have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
    let z : ℝ := G.max' hGne
    have hzG : z ∈ G := Finset.max'_mem G hGne
    have hz_mem : z ∈ (D : Set ℝ) ∩ Set.Ico 0 y := hfin_y.mem_toFinset.mp hzG
    have hzF : z ∈ F :=
      hfinR.mem_toFinset.mpr ⟨hz_mem.1, hz_mem.2.1, hz_mem.2.2.trans hy_mem.2.2⟩
    have hIco_z : (D : Set ℝ) ∩ Set.Ico 0 z = (G : Set ℝ) \ {z} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_sdiff, Finset.mem_coe,
        Set.mem_singleton_iff, G, hfin_y.mem_toFinset]
      refine ⟨fun ⟨hw, hw0, hwz⟩ ↦ ⟨⟨hw, hw0, hwz.trans hz_mem.2.2⟩, hwz.ne⟩,
        fun ⟨⟨hw, hw0, hwy⟩, hne'⟩ ↦ ⟨hw, hw0, lt_of_le_of_ne
          (G.le_max' w (hfin_y.mem_toFinset.mpr ⟨hw, hw0, hwy⟩)) hne'⟩⟩
    have hz_cnt : n ≤ ((D : Set ℝ) ∩ Set.Ico 0 z).ncard := by
      rw [hIco_z, Set.ncard_sdiff_singleton_of_mem (Finset.mem_coe.mpr hzG),
        Set.ncard_coe_finset]
      omega
    have hzF' : z ∈ F' := Finset.mem_filter.mpr ⟨hzF, hz_cnt⟩
    exact (F'.min'_le z hzF').not_gt hz_mem.2.2
  refine ⟨⟨y, hy_mem.1⟩, ?_⟩
  simp only [deloneRank, hy_mem.2.1, ↓reduceIte, hy_eq]

private lemma deloneRank_surjective_neg (D : DeloneSet ℝ)
    (hgrow : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ n ≤ ((D : Set ℝ) ∩ Set.Ico (-R) 0).ncard)
    {n : ℕ} (hn : 1 ≤ n) : ∃ y : ↥(D : Set ℝ), deloneRank D y = -(n : ℤ) := by
  classical
  obtain ⟨R, _, hR⟩ := hgrow n
  have hfinR := finite_deloneSet_inter_Ico D (-R) 0
  let F : Finset ℝ := hfinR.toFinset
  have hFcard : n ≤ F.card := by simpa [F, Set.ncard_eq_toFinset_card _ hfinR] using hR
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let y₀ : ℝ := F.min' hFne
  have hy₀F : y₀ ∈ F := Finset.min'_mem F hFne
  have hy₀_mem : y₀ ∈ (D : Set ℝ) ∩ Set.Ico (-R) 0 := hfinR.mem_toFinset.mp hy₀F
  have hIco_y₀ : (D : Set ℝ) ∩ Set.Ico y₀ 0 = (F : Set ℝ) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ico, Finset.mem_coe, F, hfinR.mem_toFinset]
    exact ⟨fun ⟨hz, hzy, hz0⟩ ↦ ⟨hz, hy₀_mem.2.1.trans hzy, hz0⟩,
      fun ⟨hz, hzR, hz0⟩ ↦ ⟨hz, F.min'_le z (hfinR.mem_toFinset.mpr ⟨hz, hzR, hz0⟩), hz0⟩⟩
  have hy₀_cnt : n ≤ ((D : Set ℝ) ∩ Set.Ico y₀ 0).ncard := by
    rw [hIco_y₀, Set.ncard_coe_finset]; exact hFcard
  let F' : Finset ℝ := F.filter fun y ↦ n ≤ ((D : Set ℝ) ∩ Set.Ico y 0).ncard
  have hF'ne : F'.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀F, hy₀_cnt⟩⟩
  let y : ℝ := F'.max' hF'ne
  have hyF' : y ∈ F' := Finset.max'_mem F' hF'ne
  have hyF : y ∈ F := (Finset.mem_filter.mp hyF').1
  have hy_cnt : n ≤ ((D : Set ℝ) ∩ Set.Ico y 0).ncard := (Finset.mem_filter.mp hyF').2
  have hy_mem : y ∈ (D : Set ℝ) ∩ Set.Ico (-R) 0 := hfinR.mem_toFinset.mp hyF
  have hy_eq : ((D : Set ℝ) ∩ Set.Ico y 0).ncard = n := by
    by_contra hne
    have hlt : n + 1 ≤ ((D : Set ℝ) ∩ Set.Ico y 0).ncard := by omega
    have hfin_y := finite_deloneSet_inter_Ico D y 0
    let G : Finset ℝ := hfin_y.toFinset
    have hGcard : n + 1 ≤ G.card := by simpa [G, Set.ncard_eq_toFinset_card _ hfin_y] using hlt
    have hyG : y ∈ G := hfin_y.mem_toFinset.mpr ⟨hy_mem.1, le_rfl, hy_mem.2.2⟩
    let Ge : Finset ℝ := G.erase y
    have hGecard : Ge.card = G.card - 1 := Finset.card_erase_of_mem hyG
    have hGene : Ge.Nonempty := Finset.card_pos.mp (by omega)
    let z : ℝ := Ge.min' hGene
    have hzGe : z ∈ Ge := Finset.min'_mem Ge hGene
    have hzG : z ∈ G := Finset.mem_of_mem_erase hzGe
    have hzy : z ≠ y := Finset.ne_of_mem_erase hzGe
    have hz_mem : z ∈ (D : Set ℝ) ∩ Set.Ico y 0 := hfin_y.mem_toFinset.mp hzG
    have hy_lt_z : y < z := lt_of_le_of_ne hz_mem.2.1 hzy.symm
    have hzF : z ∈ F :=
      hfinR.mem_toFinset.mpr ⟨hz_mem.1, hy_mem.2.1.trans hy_lt_z.le, hz_mem.2.2⟩
    have hIco_z : (D : Set ℝ) ∩ Set.Ico z 0 = (Ge : Set ℝ) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Ico, Finset.mem_coe, Finset.mem_erase, Ge, G,
        hfin_y.mem_toFinset]
      exact ⟨fun ⟨hw, hwz, hw0⟩ ↦ ⟨(hy_lt_z.trans_le hwz).ne', hw, hy_lt_z.le.trans hwz, hw0⟩,
        fun ⟨hne', hw, hwy, hw0⟩ ↦ ⟨hw, Ge.min'_le w (Finset.mem_erase.mpr
          ⟨hne', hfin_y.mem_toFinset.mpr ⟨hw, hwy, hw0⟩⟩), hw0⟩⟩
    have hz_cnt : n ≤ ((D : Set ℝ) ∩ Set.Ico z 0).ncard := by
      rw [hIco_z, Set.ncard_coe_finset]; omega
    have hzF' : z ∈ F' := Finset.mem_filter.mpr ⟨hzF, hz_cnt⟩
    exact (F'.le_max' z hzF').not_gt hy_lt_z
  refine ⟨⟨y, hy_mem.1⟩, ?_⟩
  simp only [deloneRank, hy_mem.2.2.not_ge, ↓reduceIte, hy_eq]

private noncomputable def intEquivScaledIntLattice {α : ℝ} (hα : 0 < α) :
    ℤ ≃ ↥(scaledIntLattice α) where
  toFun k := ⟨α * (k : ℝ), mem_scaledIntLattice_iff.mpr ⟨k, rfl⟩⟩
  invFun x := Classical.choose (mem_scaledIntLattice_iff.mp x.2)
  left_inv k := by
    have h := (⟨k, rfl⟩ : ∃ m : ℤ, α * (m : ℝ) = α * k).choose_spec
    exact Int.cast_injective (mul_left_cancel₀ hα.ne' h)
  right_inv x := Subtype.ext (Classical.choose_spec (mem_scaledIntLattice_iff.mp x.2))

/-- **Sufficiency**: if $D$ is a Delone set in $\mathbb{R}$ and $\alpha > 0$ satisfies a uniform
closed-interval discrepancy bound $|\#(D \cap [x, x + r]) - r/\alpha| \le B$ for all
$x \in \mathbb{R}$ and $r \ge 0$, then $D$ is bounded-distance equivalent to
$\alpha\mathbb{Z}$. -/
theorem boundedDistanceEquiv_scaledIntLattice_of_inter_Icc_discrepancy_le
    {D : DeloneSet ℝ} {α : ℝ} (hα : 0 < α)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x r : ℝ, 0 ≤ r →
      |(((D : Set ℝ) ∩ Set.Icc x (x + r)).ncard : ℝ) - r / α| ≤ B) :
    BoundedDistanceEquiv (D : Set ℝ) (scaledIntLattice α) := by
  obtain ⟨B, hB_nonneg, hbound⟩ := hB
  have hgrow_pos : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ n < ((D : Set ℝ) ∩ Set.Ico 0 R).ncard := by
    intro n
    let r : ℝ := α * (B + (n : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    refine ⟨r + 1, by linarith, ?_⟩
    have hIcc := (abs_le.mp (hbound 0 r hr_pos.le)).1
    rw [zero_add] at hIcc
    have hdiv : r / α = B + (n : ℝ) + 1 := by
      dsimp [r]; field_simp [hα.ne']
    have hn1 : (n : ℝ) + 1 ≤ (((D : Set ℝ) ∩ Set.Icc 0 r).ncard : ℝ) := by linarith
    have hn1' : n + 1 ≤ ((D : Set ℝ) ∩ Set.Icc 0 r).ncard := by exact_mod_cast hn1
    have hsub : (D : Set ℝ) ∩ Set.Icc 0 r ⊆ (D : Set ℝ) ∩ Set.Ico 0 (r + 1) :=
      Set.inter_subset_inter_right _ (Set.Icc_subset_Ico_right (by linarith))
    have hle := Set.ncard_le_ncard hsub (finite_deloneSet_inter_Ico D 0 (r + 1))
    omega
  have hgrow_neg : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ n ≤ ((D : Set ℝ) ∩ Set.Ico (-R) 0).ncard := by
    intro n
    let r : ℝ := α * (B + (n : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    refine ⟨r + 1, by linarith, ?_⟩
    have hIcc := (abs_le.mp (hbound (-(r + 1)) r hr_pos.le)).1
    have hdiv : r / α = B + (n : ℝ) + 1 := by
      dsimp [r]; field_simp [hα.ne']
    have hn1 : (n : ℝ) + 1 ≤ (((D : Set ℝ) ∩ Set.Icc (-(r + 1)) (-(r + 1) + r)).ncard : ℝ) := by
      linarith
    have hn1' : n + 1 ≤ ((D : Set ℝ) ∩ Set.Icc (-(r + 1)) (-(r + 1) + r)).ncard := by
      exact_mod_cast hn1
    have hsub : (D : Set ℝ) ∩ Set.Icc (-(r + 1)) (-(r + 1) + r) ⊆
        (D : Set ℝ) ∩ Set.Ico (-(r + 1)) 0 :=
      Set.inter_subset_inter_right _ fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, by linarith⟩
    have hle := Set.ncard_le_ncard hsub (finite_deloneSet_inter_Ico D (-(r + 1)) 0)
    omega
  have hsurj : Function.Surjective (deloneRank D) := by
    intro m
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨y, hy⟩ := deloneRank_surjective_nonneg D hgrow_pos m.toNat
      exact ⟨y, by simpa [Int.toNat_of_nonneg hm] using hy⟩
    · have h1 : 1 ≤ (-m).toNat := by omega
      obtain ⟨y, hy⟩ := deloneRank_surjective_neg D hgrow_neg h1
      refine ⟨y, ?_⟩
      rw [hy]
      omega
  have hinj : Function.Injective (deloneRank D) := by
    intro x y hxy
    rcases lt_trichotomy (x : ℝ) (y : ℝ) with hlt | heq | hgt
    · exact absurd hxy (deloneRank_strictMono D x y hlt).ne
    · exact Subtype.ext heq
    · exact absurd hxy.symm (deloneRank_strictMono D y x hgt).ne
  let e : ↥(D : Set ℝ) ≃ ↥(scaledIntLattice α) :=
    (Equiv.ofBijective (deloneRank D) ⟨hinj, hsurj⟩).trans (intEquivScaledIntLattice hα)
  rw [boundedDistanceEquiv_iff]
  refine ⟨e, α * (B + 2), by positivity, fun y ↦ ?_⟩
  change |α * ((deloneRank D y : ℤ) : ℝ) - (y : ℝ)| < α * (B + 2)
  have hrank_bound : |((deloneRank D y : ℤ) : ℝ) - (y : ℝ) / α| ≤ B + 1 := by
    by_cases hy0 : 0 ≤ (y : ℝ)
    · have hIco_Icc := ncard_inter_Ico_le_Icc (D : Set ℝ) (x := 0) (r := (y : ℝ))
        (finite_deloneSet_inter_Icc D 0 (0 + (y : ℝ)))
      rw [zero_add] at hIco_Icc
      have hIcc := abs_le.mp (hbound 0 (y : ℝ) hy0)
      rw [zero_add] at hIcc
      have hrank :
          ((deloneRank D y : ℤ) : ℝ) = (((D : Set ℝ) ∩ Set.Ico 0 (y : ℝ)).ncard : ℝ) := by
        simp only [deloneRank, hy0, ↓reduceIte, Int.cast_natCast]
      have hle1 : (((D : Set ℝ) ∩ Set.Ico 0 (y : ℝ)).ncard : ℝ) ≤
          (((D : Set ℝ) ∩ Set.Icc 0 (y : ℝ)).ncard : ℝ) := by exact_mod_cast hIco_Icc.2.1
      have hle2 : (((D : Set ℝ) ∩ Set.Icc 0 (y : ℝ)).ncard : ℝ) ≤
          (((D : Set ℝ) ∩ Set.Ico 0 (y : ℝ)).ncard : ℝ) + 1 := by exact_mod_cast hIco_Icc.2.2
      rw [hrank]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hIco_Icc := ncard_inter_Ico_le_Icc (D : Set ℝ) (x := (y : ℝ)) (r := -(y : ℝ))
        (finite_deloneSet_inter_Icc D (y : ℝ) ((y : ℝ) + -(y : ℝ)))
      rw [add_neg_cancel] at hIco_Icc
      have hIcc := abs_le.mp (hbound (y : ℝ) (-(y : ℝ)) (by linarith))
      rw [add_neg_cancel] at hIcc
      have hrank : -((deloneRank D y : ℤ) : ℝ) =
          (((D : Set ℝ) ∩ Set.Ico (y : ℝ) 0).ncard : ℝ) := by
        simp only [deloneRank, hy0, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_neg]
      have hle1 : (((D : Set ℝ) ∩ Set.Ico (y : ℝ) 0).ncard : ℝ) ≤
          (((D : Set ℝ) ∩ Set.Icc (y : ℝ) 0).ncard : ℝ) := by exact_mod_cast hIco_Icc.2.1
      have hle2 : (((D : Set ℝ) ∩ Set.Icc (y : ℝ) 0).ncard : ℝ) ≤
          (((D : Set ℝ) ∩ Set.Ico (y : ℝ) 0).ncard : ℝ) + 1 := by exact_mod_cast hIco_Icc.2.2
      have hneg_div : (-(y : ℝ)) / α = -((y : ℝ) / α) := by ring
      rw [hneg_div] at hIcc
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : α * ((deloneRank D y : ℤ) : ℝ) - (y : ℝ) =
      α * (((deloneRank D y : ℤ) : ℝ) - (y : ℝ) / α) := by
    field_simp [hα.ne']
  rw [hmul, abs_mul, abs_of_pos hα]
  nlinarith

/-- **One-dimensional bounded-discrepancy characterization**: a Delone set $D \subset \mathbb{R}$
is bounded-distance equivalent to $\alpha\mathbb{Z}$ ($\alpha > 0$) if and only if its
closed-interval discrepancy $|\#(D \cap [x, x + r]) - r/\alpha|$ is uniformly bounded over all
$x \in \mathbb{R}$ and $r \ge 0$. -/
theorem boundedDistanceEquiv_scaledIntLattice_iff (D : DeloneSet ℝ) {α : ℝ} (hα : 0 < α) :
    BoundedDistanceEquiv (D : Set ℝ) (scaledIntLattice α) ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x r : ℝ, 0 ≤ r →
        |(((D : Set ℝ) ∩ Set.Icc x (x + r)).ncard : ℝ) - r / α| ≤ B :=
  ⟨fun h ↦ let ⟨B, hB, hbound⟩ := h.exists_inter_Icc_discrepancy_le hα
    ⟨B, hB, fun x r hr ↦ (hbound x r hr).2⟩,
    boundedDistanceEquiv_scaledIntLattice_of_inter_Icc_discrepancy_le hα⟩

end Sufficiency

/-! ### 3. Concrete Delone-Set Witnesses -/

section Witnesses

/-- Positive witness: `scaledIntDeloneSet α hα` satisfies the bounded-discrepancy criterion with
bound `1` and is bounded-distance equivalent to `scaledIntLattice α`. -/
theorem boundedDistanceEquiv_scaledIntDeloneSet_self {α : ℝ} (hα : 0 < α) :
    BoundedDistanceEquiv (scaledIntDeloneSet α hα : Set ℝ) (scaledIntLattice α) := by
  rw [boundedDistanceEquiv_scaledIntLattice_iff _ hα]
  refine ⟨1, zero_le_one, fun x r hr ↦ ?_⟩
  rw [coe_scaledIntDeloneSet]
  simpa [add_sub_cancel_left] using
    abs_ncard_scaledIntLattice_inter_Icc_sub_le hα (a := x) (b := x + r) (by linarith)

/-- Negative witness: the unit lattice Delone set `scaledIntDeloneSet 1 zero_lt_one` has unbounded
closed-interval discrepancy against `2 * ℤ` and is not bounded-distance equivalent to
`scaledIntLattice 2`. -/
theorem not_boundedDistanceEquiv_scaledIntDeloneSet_one_two :
    ¬ BoundedDistanceEquiv (scaledIntDeloneSet 1 zero_lt_one : Set ℝ) (scaledIntLattice 2) := by
  rw [coe_scaledIntDeloneSet]
  exact not_boundedDistanceEquiv_scaledIntLattice_one_two

end Witnesses

end Delone
