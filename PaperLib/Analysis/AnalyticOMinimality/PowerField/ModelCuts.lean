module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.ModelField

/-!
# Cut, Standard-Part, and Monotonicity-Interval Lemmas for O-Minimal Real Expansions

In an o-minimal model `N ⊨ realExpansionTheory F` with an elementary substructure `B ≼ N`,
this module establishes:
- `not_isPosUnitVal_div_over_iff_same_cut`: `v(b) ∉ v(B)` iff every `t * b` (`t > 0`) realizes
  the same order cut over `B` as `b`;
- `stdPart_eq_on_cut_of_definableFun`: zero-IVT constant standard part along a `B`-cut;
- `exists_open_interval_constOrStrictMono_of_definableFun`: existence of an open `B`-definable
  interval/ray `I ∋ b` with `frontier I ⊆ B` on which a `B`-definable function is continuous and
  constant or strictly monotone;
- `mem_openIntervalOrRay_of_same_cut`: preservation of membership in such intervals along a cut.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

section ModelCuts

variable {F : FunctionFamily} {N : Type*}
  [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
  [hN : N ⊨ realExpansionTheory F]

/-- Characterization of `v(b) ∉ v(B)`: `b > 0` has valuation outside the valuation group of an
elementary substructure `B ≼ N` if and only if every positive real scalar multiple `r * b`
realizes the same order cut over `B` as `b`. -/
theorem not_isPosUnitVal_div_over_iff_same_cut
    (B : (realExpansion F).ElementarySubstructure N) {b : N} (hb : 0 < b) :
    (∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a)) ↔
      ∀ t : ℝ, 0 < t → ∀ a ∈ (B : Set N), (a < realEmbed F N t * b ↔ a < b) := by
  constructor
  · intro hval t ht a ha
    have ht_pos : (0 : N) < realEmbed F N t := realEmbed_pos_iff.mpr ht
    by_cases ha0 : a ≤ 0
    · exact iff_of_true (lt_of_le_of_lt ha0 (mul_pos ht_pos hb)) (lt_of_le_of_lt ha0 hb)
    · push Not at ha0
      constructor
      · intro hlt
        by_contra hge
        have hba : b ≤ a := le_of_not_gt hge
        have hunit : isPosUnitVal (b / a) :=
          isPosUnitVal_of_le_of_le (isPosUnitVal_realEmbed (inv_pos.mpr ht)) isPosUnitVal_one
            (by
              rw [map_inv₀, le_div_iff₀ ha0, inv_mul_le_iff₀ ht_pos]
              linarith)
            ((div_le_one ha0).mpr hba)
        exact hval a ha ha0 hunit
      · intro hlt
        by_contra hge
        have hle : realEmbed F N t * b ≤ a := le_of_not_gt hge
        have hunit : isPosUnitVal (b / a) :=
          isPosUnitVal_of_le_of_le isPosUnitVal_one (isPosUnitVal_realEmbed (inv_pos.mpr ht))
            ((one_le_div ha0).mpr hlt.le)
            (by
              rw [map_inv₀, div_le_iff₀ ha0, le_inv_mul_iff₀ ht_pos]
              linarith)
        exact hval a ha ha0 hunit
  · intro hcut a ha ha0 hunit
    rcases hunit with ⟨n, hn, hlo, hhi⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have h1 : a < realEmbed F N (2 * n : ℝ) * b := by
      have hlo' : a ≤ (n : N) * b := by
        have h1' := (le_div_iff₀ ha0).mp hlo
        exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mp h1'
      have hcast : realEmbed F N (2 * n : ℝ) = (2 : N) * (n : N) := by
        rw [map_mul, map_ofNat, map_natCast]
      rw [hcast]
      have hnb : (0 : N) < (n : N) * b := mul_pos (Nat.cast_pos.mpr hn) hb
      linarith
    have h2 : a < b := (hcut (2 * n : ℝ) h2n a ha).mp h1
    have h3 : a < realEmbed F N ((2 * n : ℝ)⁻¹) * b :=
      (hcut (2 * n : ℝ)⁻¹ (inv_pos.mpr h2n) a ha).mpr h2
    have hhi' : b ≤ (n : N) * a := (div_le_iff₀ ha0).mp hhi
    have hcast : realEmbed F N (2 * n : ℝ)⁻¹ = ((2 : N) * (n : N))⁻¹ := by
      rw [map_inv₀, map_mul, map_ofNat, map_natCast]
    rw [hcast] at h3
    have h2n_pos : (0 : N) < (2 : N) * (n : N) := by
      have := Nat.cast_pos (α := N).mpr hn; positivity
    have h4 : (2 : N) * (n : N) * a < b := by
      have := mul_lt_mul_of_pos_left h3 h2n_pos
      rwa [← mul_assoc, mul_inv_cancel₀ h2n_pos.ne', one_mul] at this
    have hna : (0 : N) < (n : N) * a := mul_pos (Nat.cast_pos.mpr hn) ha0
    linarith

/-- **Zero-IVT Constant-Standard-Part Lemma**: if `B ≼ N` is an elementary substructure of an
o-minimal model `N ⊨ realExpansionTheory F`, `b > 0` has valuation outside `v(B)`, and
`ψ : N → N` is `B`-definable with `ψ b` and `ψ (realEmbed t * b)` finite (`t > 0`), then
`stdPart (ψ (realEmbed t * b)) = stdPart (ψ b)`. -/
theorem stdPart_eq_on_cut_of_definableFun [(realExpansion F).IsOMinimal N]
    (B : (realExpansion F).ElementarySubstructure N) {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {ψ : N → N}
    (hψ : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ ψ (v 0)))
    {t : ℝ} (ht : 0 < t)
    (hfin1 : isFiniteVal (ψ b)) (hfin2 : isFiniteVal (ψ (realEmbed F N t * b))) :
    stdPart F (ψ (realEmbed F N t * b)) = stdPart F (ψ b) := by
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ : TopologicalSpace N := Preorder.topology N
  have _ : OrderTopology N := ⟨rfl⟩
  by_contra hne
  have hbt_ne : realEmbed F N t * b ≠ b := fun heq ↦ hne (by rw [heq])
  have haux : ∀ u v : N, isFiniteVal (ψ u) → isFiniteVal (ψ v) →
      (u = b ∧ v = realEmbed F N t * b ∨ u = realEmbed F N t * b ∧ v = b) →
      stdPart F (ψ u) < stdPart F (ψ v) → False := by
    intro u v hfu hfv huv hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hψu : ψ u < realEmbed F N r := lt_realEmbed_of_stdPart_lt hfu hr1
    have hψv : realEmbed F N r ≤ ψ v := realEmbed_le_of_lt_stdPart hfv hr2
    let S : Set N := {x : N | ψ x < realEmbed F N r}
    have hS_def : (B : Set N).Definable₁ (realExpansion F) S := by
      rw [Set.Definable₁]
      have hcr : (B : Set N).DefinableFun (realExpansion F)
          (fun _ : Fin 1 → N ↦ realEmbed F N r) :=
        (realExpansion F).definableFun_const (Fin 1) (realEmbed_mem_elementarySubstructure B r)
      exact hψ.definable_lt hcr
    have hS_omin : S.IsFiniteUnionOfPointsAndIntervals :=
      IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := realExpansion F)
        (hS_def.mono (subset_univ _))
    have hFr_def : (B : Set N).Definable₁ (realExpansion F) (frontier S) :=
      definable₁_frontier hS_def
    have hFr_fin : (frontier S).Finite := hS_omin.finite_frontier
    have hex_x₀ : ∃ x₀ ∈ frontier S, min u v ≤ x₀ ∧ x₀ ≤ max u v := by
      have huv_ne : u ≠ v := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hbt_ne.symm
        · exact hbt_ne
      rcases lt_or_gt_of_ne huv_ne with huv_lt | huv_gt
      · obtain ⟨x₀, hx₀, h1, h2⟩ :=
          exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
            hS_omin hψu (not_lt_of_ge hψv) huv_lt
        exact ⟨x₀, hx₀, by rwa [min_eq_left huv_lt.le], by rwa [max_eq_right huv_lt.le]⟩
      · obtain ⟨x₀, hx₀, h1, h2⟩ :=
          exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
            hS_omin.compl (not_lt_of_ge hψv) (not_not.mpr hψu) huv_gt
        rw [frontier_compl] at hx₀
        exact ⟨x₀, hx₀, by rwa [min_eq_right huv_gt.le], by rwa [max_eq_left huv_gt.le]⟩
    obtain ⟨x₀, hx₀Fr, hlo, hhi⟩ := hex_x₀
    have hx₀B : x₀ ∈ (B : Set N) := by
      rw [← B.dcl_eq, mem_dcl_iff]
      exact definable₁_singleton_of_finite_definable₁ hFr_fin hFr_def hx₀Fr
    have hbounds :
        realEmbed F N (min 1 t) * b ≤ x₀ ∧ x₀ ≤ realEmbed F N (max 1 t) * b := by
      have h1 :
          min (realEmbed F N 1 * b) (realEmbed F N t * b) = realEmbed F N (min 1 t) * b := by
        rcases le_total (1 : ℝ) t with h | h
        · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right (realEmbed_le_of_le h) hb.le)]
        · rw [min_eq_right h,
            min_eq_right (mul_le_mul_of_nonneg_right (realEmbed_le_of_le h) hb.le)]
      have h2 :
          max (realEmbed F N 1 * b) (realEmbed F N t * b) = realEmbed F N (max 1 t) * b := by
        rcases le_total (1 : ℝ) t with h | h
        · rw [max_eq_right h,
            max_eq_right (mul_le_mul_of_nonneg_right (realEmbed_le_of_le h) hb.le)]
        · rw [max_eq_left h,
            max_eq_left (mul_le_mul_of_nonneg_right (realEmbed_le_of_le h) hb.le)]
      rw [map_one, one_mul] at h1 h2
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩
      · rw [min_comm] at hlo; rw [max_comm] at hhi
        exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩
    have hmin_pos : 0 < min (1 : ℝ) t := lt_min one_pos ht
    have hmax_pos : 0 < max (1 : ℝ) t := lt_of_lt_of_le one_pos (le_max_left 1 t)
    have hx₀_pos : 0 < x₀ :=
      lt_of_lt_of_le (mul_pos (realEmbed_pos_iff.mpr hmin_pos) hb) hbounds.1
    have hunit : isPosUnitVal (b / x₀) :=
      isPosUnitVal_of_le_of_le (isPosUnitVal_realEmbed (inv_pos.mpr hmax_pos))
        (isPosUnitVal_realEmbed (inv_pos.mpr hmin_pos))
        (by
          rw [map_inv₀, le_div_iff₀ hx₀_pos,
            inv_mul_le_iff₀ ((realEmbed_pos_iff (F := F) (N := N)).mpr hmax_pos)]
          linarith [hbounds.2])
        (by
          rw [map_inv₀, div_le_iff₀ hx₀_pos,
            le_inv_mul_iff₀ ((realEmbed_pos_iff (F := F) (N := N)).mpr hmin_pos)]
          linarith [hbounds.1])
    exact hval x₀ hx₀B hx₀_pos hunit
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux _ _ hfin2 hfin1 (Or.inr ⟨rfl, rfl⟩) hlt
  · exact haux _ _ hfin1 hfin2 (Or.inl ⟨rfl, rfl⟩) hgt

/-- In an o-minimal model `N ⊨ realExpansionTheory F`, for any elementary substructure `B ≼ N`,
any `b ∉ B`, and any `B`-definable function `f : N → N`, there exists an open interval or ray
`I ∋ b` with `frontier I ⊆ B` on which `f` is continuous and `IsConstOrStrictMonoOn f I`. -/
theorem exists_open_interval_constOrStrictMono_of_definableFun
    [(realExpansion F).IsOMinimal N] [TopologicalSpace N] [OrderTopology N]
    (B : (realExpansion F).ElementarySubstructure N) {b : N} (hbB : b ∉ (B : Set N))
    {f : N → N}
    (hf : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ f (v 0))) :
    ∃ I : Set N, I.IsOpenIntervalOrRay ∧ b ∈ I ∧ frontier I ⊆ (B : Set N) ∧
      (B : Set N).Definable₁ (realExpansion F) I ∧
      ContinuousOn f I ∧
      Set.IsConstOrStrictMonoOn f I := by
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  have hf_graph : (B : Set N).Definable₂ (realExpansion F) f.graph :=
    definable₂_graph_iff_definableFun.mpr hf
  obtain ⟨P, 𝒥, hpart⟩ := exists_isContinuousMonotonicityPartition_univ hf_graph
  -- Helper: existential and universal quantification of the last coordinate of a definable set
  have hex_snoc : ∀ {k : ℕ} {Q : Set (Fin (k + 1) → N)},
      (B : Set N).Definable (realExpansion F) Q →
      (B : Set N).Definable (realExpansion F)
        {w : Fin k → N | ∃ z : N, Fin.snoc w z ∈ Q} := by
    intro k Q hQ
    have hmap : (B : Set N).DefinableMap (realExpansion F)
        (fun v : Fin k ⊕ Fin 1 → N ↦
          Fin.snoc (fun i : Fin k ↦ v (Sum.inl i)) (v (Sum.inr 0))) := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using Set.DefinableFun.proj (realExpansion F) (i := Sum.inr (0 : Fin 1))
      · simpa using Set.DefinableFun.proj (realExpansion F) (i := Sum.inl j)
    convert (hQ.preimage_map hmap).exists_of_finite using 1
    ext w
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
  have hall_snoc : ∀ {k : ℕ} {Q : Set (Fin (k + 1) → N)},
      (B : Set N).Definable (realExpansion F) Q →
      (B : Set N).Definable (realExpansion F)
        {w : Fin k → N | ∀ z : N, Fin.snoc w z ∈ Q} := by
    intro k Q hQ
    convert (hex_snoc hQ.compl).compl using 1
    ext w; simp
  -- Define the three `B`-definable local behavior sets
  have hdef_local : ∀ mode : Fin 3, (B : Set N).Definable₁ (realExpansion F)
      {x : N | ∃ u v : N, u < x ∧ x < v ∧
        (∀ y : N, u < y → y < v → ∀ ε : N, 0 < ε → ∃ δ : N, 0 < δ ∧
          ∀ z : N, y - δ < z → z < y + δ → f y - ε < f z ∧ f z < f y + ε) ∧
        ∀ y z : N, u < y → y < z → z < v →
          match mode with
          | 0 => f y = f z
          | 1 => f y < f z
          | 2 => f z < f y} := fun mode ↦ by
    have hadd : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 2 → N ↦ v 0 + v 1) := by
      have hsym := (Set.DefinableFun.fun_symbol (L := realExpansion F) (M := N)
        (RealExpansionFunc.addSym (F := F))).mono (empty_subset (B : Set N))
      convert hsym using 1
      funext v; exact (CompatibleRealExpansion.funMap_add v).symm
    have hmul : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 2 → N ↦ v 0 * v 1) := by
      have hsym := (Set.DefinableFun.fun_symbol (L := realExpansion F) (M := N)
        (RealExpansionFunc.mulSym (F := F))).mono (empty_subset (B : Set N))
      convert hsym using 1
      funext v; exact (CompatibleRealExpansion.funMap_mul v).symm
    have hsub : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 2 → N ↦ v 0 - v 1) := by
      have hm1 := realEmbed_mem_elementarySubstructure (F := F) B (-1)
      rw [map_neg, map_one] at hm1
      have hneg_args : (B : Set N).DefinableMap (realExpansion F)
          (fun v : Fin 2 → N ↦ ![(-1 : N), v 1]) := fun i ↦ by
        fin_cases i
        · exact (realExpansion F).definableFun_const (Fin 2) hm1
        · exact Set.DefinableFun.proj (realExpansion F)
      have hneg : (B : Set N).DefinableFun (realExpansion F)
          (fun v : Fin 2 → N ↦ (-1 : N) * v 1) := hmul.comp hneg_args
      have hsub_args : (B : Set N).DefinableMap (realExpansion F)
          (fun v : Fin 2 → N ↦ ![v 0, (-1 : N) * v 1]) := fun i ↦ by
        fin_cases i
        · exact Set.DefinableFun.proj (realExpansion F)
        · exact hneg
      convert hadd.comp hsub_args using 1
      funext v
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hconst0 :
        (B : Set N).DefinableFun (realExpansion F) (fun _ : Fin 1 → N ↦ (0 : N)) := by
      have h0 := realEmbed_mem_elementarySubstructure (F := F) B 0
      rw [map_zero] at h0
      exact (realExpansion F).definableFun_const (Fin 1) h0
    have hf_coord : ∀ {k : ℕ} (i : Fin k),
        (B : Set N).DefinableFun (realExpansion F) (fun v : Fin k → N ↦ f (v i)) := fun i ↦
      hf.comp (g := fun v ↦ ![v i]) fun j ↦ by
        fin_cases j
        exact Set.DefinableFun.proj (realExpansion F) (i := i)
    have hadd_coord : ∀ {k : ℕ} (g₁ g₂ : (Fin k → N) → N),
        (B : Set N).DefinableFun (realExpansion F) g₁ →
        (B : Set N).DefinableFun (realExpansion F) g₂ →
        (B : Set N).DefinableFun (realExpansion F) (fun v ↦ g₁ v + g₂ v) :=
      fun g₁ g₂ h₁ h₂ ↦
        hadd.comp (g := fun v ↦ ![g₁ v, g₂ v]) fun i ↦ by fin_cases i; exacts [h₁, h₂]
    have hsub_coord : ∀ {k : ℕ} (g₁ g₂ : (Fin k → N) → N),
        (B : Set N).DefinableFun (realExpansion F) g₁ →
        (B : Set N).DefinableFun (realExpansion F) g₂ →
        (B : Set N).DefinableFun (realExpansion F) (fun v ↦ g₁ v - g₂ v) :=
      fun g₁ g₂ h₁ h₂ ↦
        hsub.comp (g := fun v ↦ ![g₁ v, g₂ v]) fun i ↦ by fin_cases i; exacts [h₁, h₂]
    let P6 : Set (Fin 6 → N) :=
      {w | (w 2 - w 4 < w 5 ∧ w 5 < w 2 + w 4) →
        (f (w 2) - w 3 < f (w 5) ∧ f (w 5) < f (w 2) + w 3)}
    have hP6 : (B : Set N).Definable (realExpansion F) P6 := by
      have h1 := (hsub_coord _ _ (Set.DefinableFun.proj _ (i := (2 : Fin 6)))
        (Set.DefinableFun.proj _ (i := (4 : Fin 6)))).definable_lt
          (Set.DefinableFun.proj _ (i := (5 : Fin 6)))
      have h2 := (Set.DefinableFun.proj (realExpansion F) (i := (5 : Fin 6))).definable_lt
        (hadd_coord _ _ (Set.DefinableFun.proj _ (i := (2 : Fin 6)))
          (Set.DefinableFun.proj _ (i := (4 : Fin 6))))
      have h3 := (hsub_coord _ _ (hf_coord (k := 6) 2)
        (Set.DefinableFun.proj _ (i := (3 : Fin 6)))).definable_lt (hf_coord (k := 6) 5)
      have h4 := (hf_coord (k := 6) 5).definable_lt
        (hadd_coord _ _ (hf_coord (k := 6) 2) (Set.DefinableFun.proj _ (i := (3 : Fin 6))))
      have hEq : P6 = (({w : Fin 6 → N | w 2 - w 4 < w 5} ∩ {w | w 5 < w 2 + w 4})ᶜ) ∪
          ({w | f (w 2) - w 3 < f (w 5)} ∩ {w | f (w 5) < f (w 2) + w 3}) := by
        ext w; simp only [P6, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
      rw [hEq]; exact (h1.inter h2).compl.union (h3.inter h4)
    have hP5 : (B : Set N).Definable (realExpansion F)
        {w : Fin 5 → N | 0 < w 4 ∧ ∀ z : N,
          (w 2 - w 4 < z ∧ z < w 2 + w 4) →
            (f (w 2) - w 3 < f z ∧ f z < f (w 2) + w 3)} := by
      have hpos : (B : Set N).Definable (realExpansion F) {w : Fin 5 → N | 0 < w 4} :=
        (hconst0.comp fun _ ↦ Set.DefinableFun.proj _ (i := (0 : Fin 5))).definable_lt
          (Set.DefinableFun.proj _ (i := (4 : Fin 5)))
      convert hpos.inter (hall_snoc hP6) using 1
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff]
      exact and_congr_right fun _ ↦ forall_congr' fun z ↦ by simp [P6, Fin.snoc]; rfl
    have hP4 : (B : Set N).Definable (realExpansion F)
        {w : Fin 4 → N | 0 < w 3 → ∃ δ : N, 0 < δ ∧ ∀ z : N,
          (w 2 - δ < z ∧ z < w 2 + δ) →
            (f (w 2) - w 3 < f z ∧ f z < f (w 2) + w 3)} := by
      have hex : (B : Set N).Definable (realExpansion F)
          {w : Fin 4 → N | ∃ δ : N, 0 < δ ∧ ∀ z : N,
            (w 2 - δ < z ∧ z < w 2 + δ) →
              (f (w 2) - w 3 < f z ∧ f z < f (w 2) + w 3)} := by
        convert hex_snoc hP5 using 1; ext w; simp [Fin.snoc]; rfl
      have hpos : (B : Set N).Definable (realExpansion F) {w : Fin 4 → N | 0 < w 3} :=
        (hconst0.comp fun _ ↦ Set.DefinableFun.proj _ (i := (0 : Fin 4))).definable_lt
          (Set.DefinableFun.proj _ (i := (3 : Fin 4)))
      convert hpos.compl.union hex using 1
      ext w; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    have hP3 : (B : Set N).Definable (realExpansion F)
        {w : Fin 3 → N | (w 0 < w 2 ∧ w 2 < w 1) → ∀ ε : N, 0 < ε →
          ∃ δ : N, 0 < δ ∧ ∀ z : N, (w 2 - δ < z ∧ z < w 2 + δ) →
            (f (w 2) - ε < f z ∧ f z < f (w 2) + ε)} := by
      have hall : (B : Set N).Definable (realExpansion F)
          {w : Fin 3 → N | ∀ ε : N, 0 < ε → ∃ δ : N, 0 < δ ∧ ∀ z : N,
            (w 2 - δ < z ∧ z < w 2 + δ) →
              (f (w 2) - ε < f z ∧ f z < f (w 2) + ε)} := by
        convert hall_snoc hP4 using 1; ext w; simp [Fin.snoc]; rfl
      have h1 : (B : Set N).Definable (realExpansion F) {w : Fin 3 → N | w 0 < w 2} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 3))).definable_lt
          (Set.DefinableFun.proj _ (i := (2 : Fin 3)))
      have h2 : (B : Set N).Definable (realExpansion F) {w : Fin 3 → N | w 2 < w 1} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (2 : Fin 3))).definable_lt
          (Set.DefinableFun.proj _ (i := (1 : Fin 3)))
      convert (h1.inter h2).compl.union hall using 1
      ext w; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
    have hCont2 : (B : Set N).Definable (realExpansion F)
        {w : Fin 2 → N | ∀ y : N, w 0 < y → y < w 1 → ∀ ε : N, 0 < ε →
          ∃ δ : N, 0 < δ ∧ ∀ z : N, y - δ < z → z < y + δ →
            f y - ε < f z ∧ f z < f y + ε} := by
      convert hall_snoc hP3 using 1; ext w; simp [Fin.snoc]
    let Rloc (y z : N) : Prop :=
      match mode with
      | 0 => f y = f z
      | 1 => f y < f z
      | 2 => f z < f y
    let M4 : Set (Fin 4 → N) :=
      {w | (w 0 < w 2 ∧ w 2 < w 3 ∧ w 3 < w 1) → Rloc (w 2) (w 3)}
    have hM4 : (B : Set N).Definable (realExpansion F) M4 := by
      have ha : (B : Set N).Definable (realExpansion F) {w : Fin 4 → N | w 0 < w 2} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 4))).definable_lt
          (Set.DefinableFun.proj _ (i := (2 : Fin 4)))
      have hb : (B : Set N).Definable (realExpansion F) {w : Fin 4 → N | w 2 < w 3} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (2 : Fin 4))).definable_lt
          (Set.DefinableFun.proj _ (i := (3 : Fin 4)))
      have hc : (B : Set N).Definable (realExpansion F) {w : Fin 4 → N | w 3 < w 1} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (3 : Fin 4))).definable_lt
          (Set.DefinableFun.proj _ (i := (1 : Fin 4)))
      have hconcl : (B : Set N).Definable (realExpansion F)
          {w : Fin 4 → N | Rloc (w 2) (w 3)} := by
        dsimp only [Rloc]
        fin_cases mode
        · exact (hf_coord (k := 4) 2).ofPred_eq (hf_coord (k := 4) 3)
        · exact (hf_coord (k := 4) 2).definable_lt (hf_coord (k := 4) 3)
        · exact (hf_coord (k := 4) 3).definable_lt (hf_coord (k := 4) 2)
      convert (ha.inter (hb.inter hc)).compl.union hconcl using 1
      ext w; simp only [M4, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
    have hM2 : (B : Set N).Definable (realExpansion F)
        {w : Fin 2 → N | ∀ y z : N, w 0 < y → y < z → z < w 1 → Rloc y z} := by
      convert hall_snoc (hall_snoc hM4) using 1
      ext w; simp [M4, Fin.snoc]
    let Q3 : Set (Fin 3 → N) :=
      {w | w 1 < w 0 ∧ w 0 < w 2 ∧ ![w 1, w 2] ∈
        {p : Fin 2 → N | ∀ y : N, p 0 < y → y < p 1 → ∀ ε : N, 0 < ε →
          ∃ δ : N, 0 < δ ∧ ∀ z : N, y - δ < z → z < y + δ →
            f y - ε < f z ∧ f z < f y + ε} ∧
        ![w 1, w 2] ∈
        {p : Fin 2 → N | ∀ y z : N, p 0 < y → y < z → z < p 1 → Rloc y z}}
    have hQ3 : (B : Set N).Definable (realExpansion F) Q3 := by
      have h1 : (B : Set N).Definable (realExpansion F) {w : Fin 3 → N | w 1 < w 0} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 3))).definable_lt
          (Set.DefinableFun.proj _ (i := (0 : Fin 3)))
      have h2 : (B : Set N).Definable (realExpansion F) {w : Fin 3 → N | w 0 < w 2} :=
        (Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 3))).definable_lt
          (Set.DefinableFun.proj _ (i := (2 : Fin 3)))
      have hpair : (B : Set N).DefinableMap (realExpansion F)
          (fun w : Fin 3 → N ↦ ![w 1, w 2]) := fun i ↦ by
        fin_cases i
        · exact Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 3))
        · exact Set.DefinableFun.proj (realExpansion F) (i := (2 : Fin 3))
      convert (h1.inter h2).inter ((hCont2.preimage_map hpair).inter (hM2.preimage_map hpair))
        using 1
      ext w
      simp only [Q3, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      tauto
    rw [Set.Definable₁]
    convert hex_snoc (hex_snoc hQ3) using 1
    ext w
    simp [Q3, Rloc, Fin.snoc]
  let S : Fin 3 → Set N := fun mode ↦
    {x : N | ∃ u v : N, u < x ∧ x < v ∧
      (∀ y : N, u < y → y < v → ∀ ε : N, 0 < ε → ∃ δ : N, 0 < δ ∧
        ∀ z : N, y - δ < z → z < y + δ → f y - ε < f z ∧ f z < f y + ε) ∧
      ∀ y z : N, u < y → y < z → z < v →
        match mode with
        | 0 => f y = f z
        | 1 => f y < f z
        | 2 => f z < f y}
  have hcover : (S 0 ∪ S 1 ∪ S 2)ᶜ ⊆ P := by
    intro x hx
    rcases (hpart.isMonotonicityPartition.eq_union ▸ mem_univ x : x ∈ P ∪ ⋃₀ 𝒥) with
      hxP | ⟨J, hJ, hxJ⟩
    · exact hxP
    · exfalso
      apply hx
      have hJopen := (hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ).isOpen
      obtain ⟨u, v, ⟨hux, hxv⟩, huvJ⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' ⟨x - 1, by linarith⟩ ⟨x + 1, by linarith⟩).mp
          (hJopen.mem_nhds hxJ)
      have hcont_uv : ∀ y : N, u < y → y < v → ∀ ε : N, 0 < ε → ∃ δ : N, 0 < δ ∧
          ∀ z : N, y - δ < z → z < y + δ → f y - ε < f z ∧ f z < f y + ε := by
        intro y huy hyv ε hε
        have hcy : ContinuousAt f y :=
          (hpart.continuousOn_of_mem hJ).continuousAt (hJopen.mem_nhds (huvJ ⟨huy, hyv⟩))
        have hpre : f ⁻¹' Set.Ioo (f y - ε) (f y + ε) ∈ 𝓝 y :=
          hcy.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
        obtain ⟨a, c, hyac, hac⟩ :=
          (mem_nhds_iff_exists_Ioo_subset'
            ⟨y - 1, by linarith⟩ ⟨y + 1, by linarith⟩).mp hpre
        refine ⟨min (y - a) (c - y), lt_min (by linarith [hyac.1]) (by linarith [hyac.2]),
          fun z hz1 hz2 ↦ ?_⟩
        have hza : a < z := by linarith [min_le_left (y - a) (c - y)]
        have hzc : z < c := by linarith [min_le_right (y - a) (c - y)]
        exact hac ⟨hza, hzc⟩
      rcases hpart.isMonotonicityPartition.isConstOrStrictMonoOn_of_mem hJ with
        ⟨c₀, hc₀⟩ | hmono | hanti
      · exact Or.inl (Or.inl ⟨u, v, hux, hxv, hcont_uv, fun y z huy hyz hzv ↦
          (hc₀ y (huvJ ⟨huy, hyz.trans hzv⟩)).trans
            (hc₀ z (huvJ ⟨huy.trans hyz, hzv⟩)).symm⟩)
      · exact Or.inl (Or.inr ⟨u, v, hux, hxv, hcont_uv, fun y z huy hyz hzv ↦
          hmono (huvJ ⟨huy, hyz.trans hzv⟩) (huvJ ⟨huy.trans hyz, hzv⟩) hyz⟩)
      · exact Or.inr ⟨u, v, hux, hxv, hcont_uv, fun y z huy hyz hzv ↦
          hanti (huvJ ⟨huy, hyz.trans hzv⟩) (huvJ ⟨huy.trans hyz, hzv⟩) hyz⟩
  have hbad_fin : (S 0 ∪ S 1 ∪ S 2)ᶜ.Finite :=
    hpart.isMonotonicityPartition.finite_points.subset hcover
  have hbad_def : (B : Set N).Definable₁ (realExpansion F) (S 0 ∪ S 1 ∪ S 2)ᶜ :=
    (((hdef_local 0).union (hdef_local 1)).union (hdef_local 2)).compl
  have hb_good : b ∈ S 0 ∪ S 1 ∪ S 2 := by
    by_contra hnot
    apply hbB
    rw [← B.dcl_eq, mem_dcl_iff]
    exact definable₁_singleton_of_finite_definable₁ hbad_fin hbad_def hnot
  obtain ⟨mode, hb_mode⟩ : ∃ mode : Fin 3, b ∈ S mode := by
    rcases hb_good with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  have hSm_def : (B : Set N).Definable₁ (realExpansion F) (S mode) := hdef_local mode
  have hSm_omin : (S mode).IsFiniteUnionOfPointsAndIntervals :=
    IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := realExpansion F)
      (hSm_def.mono (subset_univ _))
  have hFr_def : (B : Set N).Definable₁ (realExpansion F) (frontier (S mode)) :=
    definable₁_frontier hSm_def
  have hFr_fin : (frontier (S mode)).Finite := hSm_omin.finite_frontier
  have hFr_sub_B : frontier (S mode) ⊆ (B : Set N) := fun x hx ↦ by
    rw [← B.dcl_eq, mem_dcl_iff]
    exact definable₁_singleton_of_finite_definable₁ hFr_fin hFr_def hx
  classical
  let FrL : Finset N := hFr_fin.toFinset.filter fun x ↦ x < b
  let FrR : Finset N := hFr_fin.toFinset.filter fun x ↦ b < x
  have hex_I : ∃ I : Set N, I.IsOpenIntervalOrRay ∧ b ∈ I ∧ I ⊆ S mode ∧
      frontier I ⊆ (B : Set N) ∧ (B : Set N).Definable₁ (realExpansion F) I := by
    have hI_sub_Sm : ∀ (I : Set N), I.IsOpenIntervalOrRay → b ∈ I →
        (∀ x ∈ I, x ∉ frontier (S mode)) → I ⊆ S mode := by
      intro I hI hbI hno x hxI
      by_contra hxnot
      rcases lt_or_gt_of_ne (show x ≠ b from fun h ↦ hxnot (h ▸ hb_mode)) with hxb | hbx
      · obtain ⟨x₀, hx₀, h1, h2⟩ :=
          exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
            hSm_omin.compl hxnot (not_not.mpr hb_mode) hxb
        rw [frontier_compl] at hx₀
        exact hno x₀ (hI.ordConnected.out hxI hbI ⟨h1, h2⟩) hx₀
      · obtain ⟨x₀, hx₀, h1, h2⟩ :=
          exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
            hSm_omin hb_mode hxnot hbx
        exact hno x₀ (hI.ordConnected.out hbI hxI ⟨h1, h2⟩) hx₀
    have hFr_not_b : b ∉ frontier (S mode) := fun hbFr ↦ hbB (hFr_sub_B hbFr)
    by_cases hL : FrL.Nonempty
    · let a : N := FrL.max' hL
      have ha_mem : a ∈ FrL := Finset.max'_mem FrL hL
      have ha_Fr : a ∈ frontier (S mode) :=
        hFr_fin.mem_toFinset.mp (Finset.mem_filter.mp ha_mem).1
      have ha_lt : a < b := (Finset.mem_filter.mp ha_mem).2
      have ha_B : a ∈ (B : Set N) := hFr_sub_B ha_Fr
      by_cases hR : FrR.Nonempty
      · let c : N := FrR.min' hR
        have hc_mem : c ∈ FrR := Finset.min'_mem FrR hR
        have hc_Fr : c ∈ frontier (S mode) :=
          hFr_fin.mem_toFinset.mp (Finset.mem_filter.mp hc_mem).1
        have hc_gt : b < c := (Finset.mem_filter.mp hc_mem).2
        have hc_B : c ∈ (B : Set N) := hFr_sub_B hc_Fr
        refine ⟨Set.Ioo a c, .Ioo a c, ⟨ha_lt, hc_gt⟩,
          hI_sub_Sm _ (.Ioo a c) ⟨ha_lt, hc_gt⟩ fun x ⟨hax, hxc⟩ hxFr ↦ ?_, ?_, ?_⟩
        · rcases lt_trichotomy x b with hxb | rfl | hbx
          · exact not_lt_of_ge (Finset.le_max' FrL x
              (Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hxb⟩)) hax
          · exact hFr_not_b hxFr
          · exact not_lt_of_ge (Finset.min'_le FrR x
              (Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hbx⟩)) hxc
        · intro x hx
          have hsub : frontier (Set.Ioo a c) ⊆ {a, c} := by
            rw [frontier_Ioo (ha_lt.trans hc_gt)]
          rcases hsub hx with rfl | rfl <;> assumption
        · exact (((realExpansion F).definableFun_const (Fin 1) ha_B).definable_lt
            (Set.DefinableFun.proj _ (i := 0))).inter
            ((Set.DefinableFun.proj (realExpansion F) (i := 0)).definable_lt
              ((realExpansion F).definableFun_const (Fin 1) hc_B))
      · refine ⟨Set.Ioi a, .Ioi a, ha_lt,
          hI_sub_Sm _ (.Ioi a) ha_lt fun x hax hxFr ↦ ?_, ?_, ?_⟩
        · rcases lt_trichotomy x b with hxb | rfl | hbx
          · exact not_lt_of_ge (Finset.le_max' FrL x
              (Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hxb⟩)) hax
          · exact hFr_not_b hxFr
          · exact hR ⟨x, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hbx⟩⟩
        · intro x hx
          rw [frontier_Ioi] at hx
          exact hx ▸ ha_B
        · exact ((realExpansion F).definableFun_const (Fin 1) ha_B).definable_lt
            (Set.DefinableFun.proj _ (i := 0))
    · by_cases hR : FrR.Nonempty
      · let c : N := FrR.min' hR
        have hc_mem : c ∈ FrR := Finset.min'_mem FrR hR
        have hc_Fr : c ∈ frontier (S mode) :=
          hFr_fin.mem_toFinset.mp (Finset.mem_filter.mp hc_mem).1
        have hc_gt : b < c := (Finset.mem_filter.mp hc_mem).2
        have hc_B : c ∈ (B : Set N) := hFr_sub_B hc_Fr
        refine ⟨Set.Iio c, .Iio c, hc_gt,
          hI_sub_Sm _ (.Iio c) hc_gt fun x hxc hxFr ↦ ?_, ?_, ?_⟩
        · rcases lt_trichotomy x b with hxb | rfl | hbx
          · exact hL ⟨x, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hxb⟩⟩
          · exact hFr_not_b hxFr
          · exact not_lt_of_ge (Finset.min'_le FrR x
              (Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hbx⟩)) hxc
        · intro x hx
          rw [frontier_Iio] at hx
          exact hx ▸ hc_B
        · exact (Set.DefinableFun.proj (realExpansion F) (i := 0)).definable_lt
            ((realExpansion F).definableFun_const (Fin 1) hc_B)
      · refine ⟨Set.univ, .univ, trivial,
          hI_sub_Sm _ .univ trivial fun x _ hxFr ↦ ?_, ?_, ?_⟩
        · rcases lt_trichotomy x b with hxb | rfl | hbx
          · exact hL ⟨x, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hxb⟩⟩
          · exact hFr_not_b hxFr
          · exact hR ⟨x, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr hxFr, hbx⟩⟩
        · simp [frontier_univ]
        · exact Set.definable_univ
  obtain ⟨I, hI_open, hbI, hI_sub, hI_fr, hI_def⟩ := hex_I
  have hcont_I : ContinuousOn f I := fun x hxI ↦ by
    obtain ⟨u, v, hux, hxv, hcont_uv, _⟩ := hI_sub hxI
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_order]
    constructor
    · intro a hfa
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont_uv x hux hxv (f x - a) (sub_pos.mpr hfa)
      exact Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ⟨sub_lt_self x hδ, lt_add_of_pos_right x hδ⟩)
        fun z ⟨hz1, hz2⟩ ↦ by linarith [(hδ_prop z hz1 hz2).1]
    · intro c hfc
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont_uv x hux hxv (c - f x) (sub_pos.mpr hfc)
      exact Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ⟨sub_lt_self x hδ, lt_add_of_pos_right x hδ⟩)
        fun z ⟨hz1, hz2⟩ ↦ by linarith [(hδ_prop z hz1 hz2).2]
  let R (x y : N) : Prop :=
    match mode with
    | 0 => f x = f y
    | 1 => f x < f y
    | 2 => f y < f x
  have hrel_step : ∀ x y : N, x ∈ I → y ∈ I → x < y →
      (∀ p ∈ P, ¬ (x < p ∧ p < y)) → R x y := by
    intro x y hxI hyI hxy hnoP
    obtain ⟨m, hxm, hmy⟩ := exists_between hxy
    have hm_notP : m ∉ P := fun hmP ↦ hnoP m hmP ⟨hxm, hmy⟩
    obtain ⟨J, hJ, hmJ⟩ : ∃ J ∈ 𝒥, m ∈ J :=
      (hpart.isMonotonicityPartition.eq_union ▸ mem_univ m :
        m ∈ P ∪ ⋃₀ 𝒥).resolve_left hm_notP
    have hIoo_sub_J : Set.Ioo x y ⊆ J := by
      intro q hq
      by_contra hqJ
      have hJ_omin : J.IsFiniteUnionOfPointsAndIntervals :=
        isFiniteUnionOfPointsAndIntervals_iff.mpr
          ⟨∅, {J}, finite_empty, finite_singleton J, fun _ h ↦ h ▸
            hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ, by simp⟩
      have hex_fr : ∃ z ∈ frontier J, x < z ∧ z < y := by
        rcases lt_or_gt_of_ne (show q ≠ m from fun h ↦ hqJ (h ▸ hmJ)) with hqm | hmq
        · obtain ⟨z, hz, h1, h2⟩ :=
            exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
              hJ_omin.compl hqJ (not_not.mpr hmJ) hqm
          rw [frontier_compl] at hz
          exact ⟨z, hz, lt_of_lt_of_le hq.1 h1, lt_of_le_of_lt h2 hmy⟩
        · obtain ⟨z, hz, h1, h2⟩ :=
            exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
              hJ_omin hmJ hqJ hmq
          exact ⟨z, hz, lt_of_lt_of_le hxm h1, lt_of_le_of_lt h2 hq.2⟩
      obtain ⟨z, hzFr, hxz, hzy⟩ := hex_fr
      have hz_notJ : z ∉ J := fun hzJ ↦
        hzFr.2 (interior_maximal subset_rfl
          (hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ).isOpen hzJ)
      have hz_notP : z ∉ P := fun hzP ↦ hnoP z hzP ⟨hxz, hzy⟩
      obtain ⟨J', hJ', hzJ'⟩ : ∃ J' ∈ 𝒥, z ∈ J' :=
        (hpart.isMonotonicityPartition.eq_union ▸ mem_univ z :
          z ∈ P ∪ ⋃₀ 𝒥).resolve_left hz_notP
      have hJ'_ne : J' ≠ J := fun h ↦ hz_notJ (h ▸ hzJ')
      have hJ'open := (hpart.isMonotonicityPartition.isOpenIntervalOrRay_of_mem hJ').isOpen
      obtain ⟨w, hwJ', hwJ⟩ := _root_.mem_closure_iff.mp hzFr.1 J' hJ'open hzJ'
      exact Set.disjoint_left.mp
        (hpart.isMonotonicityPartition.pairwiseDisjoint hJ' hJ hJ'_ne) hwJ' hwJ
    obtain ⟨ux, vx, hux, hxv, _, hloc_x⟩ := hI_sub hxI
    obtain ⟨uy, vy, huy, hyv, _, hloc_y⟩ := hI_sub hyI
    obtain ⟨x', hxx', hx'lt⟩ := exists_between (lt_min hxv hxy)
    have hx'y : x' < y := lt_of_lt_of_le hx'lt (min_le_right _ _)
    have hx'vx : x' < vx := lt_of_lt_of_le hx'lt (min_le_left _ _)
    obtain ⟨y', hy'gt, hy'y⟩ := exists_between (max_lt huy hx'y)
    have hx'y' : x' < y' := lt_of_le_of_lt (le_max_right _ _) hy'gt
    have huy' : uy < y' := lt_of_le_of_lt (le_max_left _ _) hy'gt
    have hx'J : x' ∈ J := hIoo_sub_J ⟨hxx', hx'y⟩
    have hy'J : y' ∈ J := hIoo_sub_J ⟨hxx'.trans hx'y', hy'y⟩
    obtain ⟨x'', hx'x'', hx''lt⟩ := exists_between (lt_min hx'vx hx'y')
    have hx''y' : x'' < y' := lt_of_lt_of_le hx''lt (min_le_right _ _)
    have hx''vx : x'' < vx := lt_of_lt_of_le hx''lt (min_le_left _ _)
    have hx''J : x'' ∈ J := hIoo_sub_J ⟨hxx'.trans hx'x'', hx''y'.trans hy'y⟩
    have hstep1 := hloc_x x x' hux hxx' hx'vx
    have hstep_mid := hloc_x x' x'' (hux.trans hxx') hx'x'' hx''vx
    have hstep3 := hloc_y y' y huy' hy'y hyv
    rcases hpart.isMonotonicityPartition.isConstOrStrictMonoOn_of_mem hJ with
      ⟨c₀, hc₀⟩ | hmonoJ | hantiJ
    · have hJx'x'' : f x' = f x'' := (hc₀ x' hx'J).trans (hc₀ x'' hx''J).symm
      have hJx'y' : f x' = f y' := (hc₀ x' hx'J).trans (hc₀ y' hy'J).symm
      fin_cases mode
      · exact hstep1.trans (hJx'y'.trans hstep3)
      · exact absurd hJx'x'' (ne_of_lt hstep_mid)
      · exact absurd hJx'x'' (ne_of_gt hstep_mid)
    · have hJx'x'' : f x' < f x'' := hmonoJ hx'J hx''J hx'x''
      have hJx'y' : f x' < f y' := hmonoJ hx'J hy'J hx'y'
      fin_cases mode
      · exact absurd hstep_mid (ne_of_lt hJx'x'')
      · exact hstep1.trans (hJx'y'.trans hstep3)
      · exact absurd (hstep_mid.trans hJx'x'') (lt_irrefl _)
    · have hJx'x'' : f x'' < f x' := hantiJ hx'J hx''J hx'x''
      have hJx'y' : f y' < f x' := hantiJ hx'J hy'J hx'y'
      fin_cases mode
      · exact absurd hstep_mid (ne_of_gt hJx'x'')
      · exact absurd (hstep_mid.trans hJx'x'') (lt_irrefl _)
      · exact hstep3.trans (hJx'y'.trans hstep1)
  have hrel_all : ∀ k : ℕ, ∀ x y : N, x ∈ I → y ∈ I → x < y →
      (hpart.isMonotonicityPartition.finite_points.toFinset.filter
        fun p ↦ x < p ∧ p < y).card ≤ k → R x y := by
    intro k
    induction k with
    | zero =>
      intro x y hxI hyI hxy hcard
      refine hrel_step x y hxI hyI hxy fun p hp hpxy ↦ ?_
      have hmem : p ∈ hpart.isMonotonicityPartition.finite_points.toFinset.filter
          fun p ↦ x < p ∧ p < y :=
        Finset.mem_filter.mpr
          ⟨hpart.isMonotonicityPartition.finite_points.mem_toFinset.mpr hp, hpxy⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    | succ k ih =>
      intro x y hxI hyI hxy hcard
      let Fset := hpart.isMonotonicityPartition.finite_points.toFinset.filter
        fun p ↦ x < p ∧ p < y
      change Fset.card ≤ k + 1 at hcard
      by_cases hne : Fset.Nonempty
      · let p : N := Fset.min' hne
        have hp_mem : p ∈ Fset := Finset.min'_mem Fset hne
        have hxp : x < p := (Finset.mem_filter.mp hp_mem).2.1
        have hpy : p < y := (Finset.mem_filter.mp hp_mem).2.2
        have hpI : p ∈ I := hI_open.ordConnected.out hxI hyI ⟨hxp.le, hpy.le⟩
        have h1 := hrel_step x p hxI hpI hxp fun q hq ⟨hxq, hqp⟩ ↦ by
          have hqF : q ∈ Fset := Finset.mem_filter.mpr
            ⟨hpart.isMonotonicityPartition.finite_points.mem_toFinset.mpr hq,
              hxq, hqp.trans hpy⟩
          exact not_lt_of_ge (Finset.min'_le Fset q hqF) hqp
        have hsub : (hpart.isMonotonicityPartition.finite_points.toFinset.filter
            fun q ↦ p < q ∧ q < y) ⊆ Fset.erase p := fun q hq ↦ by
          have hq' := Finset.mem_filter.mp hq
          exact Finset.mem_erase.mpr ⟨ne_of_gt hq'.2.1,
            Finset.mem_filter.mpr ⟨hq'.1, hxp.trans hq'.2.1, hq'.2.2⟩⟩
        have hcard' : (hpart.isMonotonicityPartition.finite_points.toFinset.filter
            fun q ↦ p < q ∧ q < y).card ≤ k := by
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hp_mem] at hle
          omega
        have h2 := ih p y hpI hyI hpy hcard'
        fin_cases mode
        · exact h1.trans h2
        · exact h1.trans h2
        · exact h2.trans h1
      · refine hrel_step x y hxI hyI hxy fun p hp hpxy ↦ hne ⟨p, Finset.mem_filter.mpr
          ⟨hpart.isMonotonicityPartition.finite_points.mem_toFinset.mpr hp, hpxy⟩⟩
  refine ⟨I, hI_open, hbI, hI_fr, hI_def, hcont_I, ?_⟩
  fin_cases mode
  · refine .const (c := f b) fun x hxI ↦ ?_
    rcases lt_trichotomy x b with hxb | rfl | hbx
    · exact hrel_all _ x b hxI hbI hxb le_rfl
    · rfl
    · exact (hrel_all _ b x hbI hxI hbx le_rfl).symm
  · exact .strictMonoOn fun x hxI y hyI hxy ↦ hrel_all _ x y hxI hyI hxy le_rfl
  · exact .strictAntiOn fun x hxI y hyI hxy ↦ hrel_all _ x y hxI hyI hxy le_rfl

/-- If `I.IsOpenIntervalOrRay`, `b ∈ I`, `frontier I ⊆ B`, and `b'` has the same order cut over
`B` as `b`, then `b' ∈ I`. -/
lemma mem_openIntervalOrRay_of_same_cut [TopologicalSpace N] [OrderTopology N] {I B : Set N}
    (hI : I.IsOpenIntervalOrRay) {b b' : N} (hbI : b ∈ I) (hFr : frontier I ⊆ B)
    (hcut : ∀ a ∈ B, (a < b' ↔ a < b) ∧ (b' < a ↔ b < a)) : b' ∈ I := by
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  rcases isOpenIntervalOrRay_iff.mp hI with
    rfl | rfl | ⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨a, c, rfl⟩
  · exact hbI.elim
  · trivial
  · have hcB : c ∈ B := hFr (by rw [frontier_Iio]; exact mem_singleton c)
    exact (hcut c hcB).2.mpr hbI
  · have haB : a ∈ B := hFr (by rw [frontier_Ioi]; exact mem_singleton a)
    exact (hcut a haB).1.mpr hbI
  · have hac : a < c := hbI.1.trans hbI.2
    have haB : a ∈ B := hFr (by rw [frontier_Ioo hac]; exact Or.inl rfl)
    have hcB : c ∈ B := hFr (by rw [frontier_Ioo hac]; exact Or.inr rfl)
    exact ⟨(hcut a haB).1.mpr hbI.1, (hcut c hcB).2.mpr hbI.2⟩

end ModelCuts

end Real
