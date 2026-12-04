module

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.AlgebraicTopology.Cohomology.SimplicialCellVanishing
public import PaperLib.AlgebraicTopology.SimplicialComplex.RealizationMetric
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing

/-!
# Metric-Free Homotopy Invariance, Compactification Skeleton Vanishing, and One-Ended Boundaries

This module develops three results under standard Lean axioms linking Alexander–Spanier
cohomology, piecewise-$\ell^1$ simplicial realizations, and Gromov boundaries of hyperbolic graphs:

1. **Metric-free homotopy invariance and contractible vanishing on compact spaces**:
   - `AlgebraicTopology.reducedASCohomologyMap_eq_of_homotopy_of_compactSpace`:
     homotopic maps $f, g : C(W, Z)$ from a compact space $W$ into an arbitrary topological space
     $Z$ induce the same homomorphism on reduced Alexander–Spanier cohomology in every degree.
   - `AlgebraicTopology.subsingleton_reducedASCohomology_of_contractibleSpace_of_compactSpace`:
     every compact contractible topological space has vanishing reduced Alexander–Spanier
     cohomology in all degrees.
2. **Relative Alexander–Spanier cohomology vanishing for compactifications modulo skeleta**:
   - `AlgebraicTopology.subsingleton_relASCohomology_gromovCompactification_skeleton`:
     for a locally finite connected Gromov hyperbolic simplicial complex $R$ and $m \ge 1$, the
     pair $(\overline{R}, \overline{R^{(m)}})$ has vanishing $m$-th relative Alexander–Spanier
     cohomology.
3. **Gromov boundary connectedness from one-endedness and Bestvina–Mess dimension bound**:
   - `Metric.connectedSpace_gromovBoundary_of_endCount_eq_one`:
     every one-ended locally finite connected Gromov hyperbolic graph has a connected Gromov
     boundary.
   - `Metric.two_le_of_hasBestvinaMessBoundaryCohomology_of_endCount_eq_one`:
     for such a graph satisfying `Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`,
     necessarily $2 \le m$.
4. **Unconditional witnesses**:
   - `AlgebraicTopology.subsingleton_relASCohomology_gromovCompactification_skeleton_fin_three`:
     instantiation on `⊤ : AbstractSimplicialComplex (Fin 3)` at $m = 1$.
   - `AlgebraicTopology.subsingleton_reducedASCohomology_unitInterval_metricFree`:
     contractible compact vanishing on `unitInterval`.

## Main declarations

- `AlgebraicTopology.reducedASCohomologyMap_eq_of_homotopy_of_compactSpace`
- `AlgebraicTopology.subsingleton_reducedASCohomology_of_contractibleSpace_of_compactSpace`
- `AlgebraicTopology.subsingleton_relASCohomology_gromovCompactification_skeleton`
- `Metric.connectedSpace_gromovBoundary_of_endCount_eq_one`
- `Metric.two_le_of_hasBestvinaMessBoundaryCohomology_of_endCount_eq_one`
- `AlgebraicTopology.subsingleton_relASCohomology_gromovCompactification_skeleton_fin_three`
- `AlgebraicTopology.subsingleton_reducedASCohomology_unitInterval_metricFree`
-/

@[expose] public section

open Filter Set Topology Metric TauCeti TauCeti.SetLike

private lemma isRoughlyGeodesicFrom_of_isRoughlyGeodesic {X : Type*} [PseudoMetricSpace X]
    [IsRoughlyGeodesic X] (o : X) : IsRoughlyGeodesicFrom o := by
  obtain ⟨c, hc⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  refine ⟨2 * (3 * c + 1), IsRoughlyGeodesicFromWith.of_rough_between (by linarith [hc.nonneg])
    fun x r hr hrx ↦ ?_⟩
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hc.2 o x
  let k : ℕ := min ⌊r⌋₊ N; have hk_le : k ≤ N := min_le_right _ _
  have h0N := abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)
  rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h0N
  have h0k := abs_sub_le_iff.mp (hγ (Nat.zero_le k) hk_le)
  rw [hγ0, Nat.cast_zero, sub_zero] at h0k
  have hkN := abs_sub_le_iff.mp (hγ hk_le le_rfl); rw [hγN] at hkN
  have hk_hi : (k : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hk_lo : r - (c + 1) ≤ (k : ℝ) := by
    rcases le_total ⌊r⌋₊ N with hle | hle
    · rw [show k = ⌊r⌋₊ from min_eq_left hle]; linarith [Nat.lt_floor_add_one r, hc.nonneg]
    · rw [show k = N from min_eq_right hle]; linarith
  exact ⟨γ k, by linarith, by linarith [hc.nonneg], by linarith⟩

namespace AlgebraicTopology

universe u v

/-! ### 1. Metric-Free Homotopy Invariance and Contractible Vanishing on Compact Spaces -/

section MetricFreeHomotopy

private def compactPrismTuple {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (p : Fin (k + 1)) (x : Fin (k + 1) → W) : Fin (k + 2) → Z :=
  fun j ↦ if h : (j : ℕ) ≤ (p : ℕ) then f (x ⟨j, lt_of_le_of_lt h p.isLt⟩)
    else g (x ⟨(j : ℕ) - 1, by omega⟩)

private lemma reducedASCohomologyMap_apply_eq_of_prism_locallyZero {W : Type v} {Z : Type u}
    [TopologicalSpace W] [TopologicalSpace Z] {f₁ g₁ : C(W, Z)} (k : ℕ)
    (c : asCocycleSubgroup Z k) {φ : (Fin (k + 1) → Z) → ℤ} (hcφ : asCochainMk φ = c.1)
    (hP_loc : IsLocallyZeroASCochain k (rawASPrism k f₁ g₁ (rawASCoboundary k φ))) :
    reducedASCohomologyMap f₁ k (toReducedASCohomology Z k
      (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) =
    reducedASCohomologyMap g₁ k (toReducedASCohomology Z k
      (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) := by
  cases k with
  | zero =>
    have hdiff : asCochainMk (fun z : Fin 1 → W ↦ φ (g₁ ∘ z)) -
        asCochainMk (fun z : Fin 1 → W ↦ φ (f₁ ∘ z)) = 0 := by
      rw [← map_sub, asCochainMk_eq_zero_iff]
      convert hP_loc using 1
      ext z; exact (rawASPrism_zero_rawASCoboundary f₁ g₁ φ z).symm
    have hsub : asCohomologyMap f₁ 0 (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) c) =
        asCohomologyMap g₁ 0 (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) c) := by
      simp only [asCohomologyMap_mk]; congr 1; apply Subtype.ext
      change asCochainMap f₁ 0 c.1 = asCochainMap g₁ 0 c.1
      rw [← hcφ, asCochainMap_asCochainMk, asCochainMap_asCochainMk]
      exact (sub_eq_zero.mp hdiff).symm
    rw [reducedASCohomologyMap_toReduced, reducedASCohomologyMap_toReduced, hsub]
  | succ k =>
    change asCohomologyMap f₁ (k + 1) (QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) c) =
      asCohomologyMap g₁ (k + 1) (QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) c)
    simp only [asCohomologyMap_mk]
    symm; rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_asCoboundarySubgroup_succ_iff k).mpr ?_)
    refine ⟨asCochainMk (rawASPrism k f₁ g₁ φ), ?_⟩
    change asCoboundary W k (asCochainMk (rawASPrism k f₁ g₁ φ)) =
      asCochainMap g₁ (k + 1) c.1 - asCochainMap f₁ (k + 1) c.1
    rw [← hcφ, asCoboundary_asCochainMk, asCochainMap_asCochainMk, asCochainMap_asCochainMk,
      ← map_sub, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    convert hP_loc.neg using 1
    ext z; have hid := rawASCoboundary_rawASPrism_add k (⇑f₁) (⇑g₁) φ z
    simp only [Pi.sub_apply, Pi.neg_apply]; linarith

/-- Metric-free homotopy invariance of reduced Alexander–Spanier cohomology for homotopic
continuous maps from a compact topological space `W` into an arbitrary topological space `Z`. -/
theorem reducedASCohomologyMap_eq_of_homotopy_of_compactSpace {W : Type v} {Z : Type u}
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace Z] {f g : C(W, Z)}
    (H : ContinuousMap.Homotopy f g) (k : ℕ) :
    reducedASCohomologyMap f k = reducedASCohomologyMap g k := by
  classical
  let slice : unitInterval → C(W, Z) := fun t ↦ H.toContinuousMap.curry t
  ext x
  obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective Z k x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z k) y
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c.1
  change asCochainMk φ = c.1 at hcφ
  have hcocyc : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
    have hc2 : asCoboundary Z k c.1 = 0 := c.2
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hc2]
  choose G hGo hzG hGdφ using isLocallyZeroASCochain_iff_forall.mp hcocyc
  have hpt : ∀ (t₀ : unitInterval) (w₀ : W), ∃ (rI : ℝ) (V : Set W) (g₀ : Z),
      0 < rI ∧ IsOpen V ∧ w₀ ∈ V ∧
      ∀ s ∈ Metric.ball t₀ rI, ∀ w ∈ V, H (s, w) ∈ G g₀ := fun t₀ w₀ ↦ by
    obtain ⟨U₀, V₀, hU₀, hV₀, htU, hwV, hsub⟩ := isOpen_prod_iff.mp
      ((hGo (H (t₀, w₀))).preimage H.continuous) t₀ w₀ (hzG (H (t₀, w₀)))
    obtain ⟨rI, hrI, hrball⟩ := Metric.isOpen_iff.mp hU₀ t₀ htU
    exact ⟨rI, V₀, H (t₀, w₀), hrI, hV₀, hwV, fun s hs w hw ↦ hsub ⟨hrball hs, hw⟩⟩
  have hslice : ∀ t₀ : unitInterval, ∃ rI : ℝ, 0 < rI ∧ ∀ w₀ : W,
      ∃ (V : Set W) (g₀ : Z), IsOpen V ∧ w₀ ∈ V ∧
        ∀ s ∈ Metric.ball t₀ rI, ∀ w ∈ V, H (s, w) ∈ G g₀ := fun t₀ ↦ by
    choose rI V g₀ hrI hVo hwV hsub using hpt t₀
    obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover (fun w₀ ↦ V w₀) hVo
      fun w₀ _ ↦ mem_iUnion.mpr ⟨w₀, hwV w₀⟩
    by_cases hTne : T.Nonempty
    · refine ⟨T.inf' hTne rI, (Finset.lt_inf'_iff hTne).mpr fun w _ ↦ hrI w, fun w₀ ↦ ?_⟩
      obtain ⟨w₁, hw₁T, hw₀V⟩ := mem_iUnion₂.mp (hTcov (mem_univ w₀))
      exact ⟨V w₁, g₀ w₁, hVo w₁, hw₀V, fun s hs w hw ↦
        hsub w₁ s (lt_of_lt_of_le hs (Finset.inf'_le rI hw₁T)) w hw⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      exact ⟨1, one_pos, fun w₀ ↦ by exfalso; have := hTcov (mem_univ w₀); simp [hTne] at this⟩
  choose rt hrt hW_slice using hslice
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t ↦ Metric.isOpen_ball (x := t) (ε := rt t))
    (eq_univ_of_forall fun t ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hrt t)⟩).symm.le
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ
  let N1 := N + 1
  have hN1_pos : 0 < N1 := Nat.succ_pos N
  have hN1_lt : 1 / (N1 : ℝ) < δ := by simpa [N1] using hN_lt
  let pts : ℕ → unitInterval := fun m ↦ ⟨min (max ((m : ℝ) / (N1 : ℝ)) 0) 1,
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  have hpts_val : ∀ m ≤ N1, (pts m : ℝ) = (m : ℝ) / (N1 : ℝ) := fun m hm ↦ by
    have h0 : 0 ≤ (m : ℝ) / (N1 : ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N1)
    have h1 : (m : ℝ) / (N1 : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN1_pos)).mpr
      (Nat.cast_le.mpr hm)
    simp [pts, max_eq_left h0, min_eq_left h1]
  have hstep : ∀ m < N1,
      reducedASCohomologyMap (slice (pts m)) k (toReducedASCohomology Z k
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) =
      reducedASCohomologyMap (slice (pts (m + 1))) k (toReducedASCohomology Z k
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) := fun m hm ↦ by
    let s := pts m; let t := pts (m + 1)
    have hdist_st : dist s t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, hpts_val m hm.le, hpts_val (m + 1) hm]
      have hNpos : (0 : ℝ) < N1 := Nat.cast_pos.mpr hN1_pos
      rw [show ((m : ℝ) / (N1 : ℝ)) - (((m + 1 : ℕ) : ℝ) / (N1 : ℝ)) = -(1 / (N1 : ℝ)) by
        push_cast; ring, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hNpos.le)]
      exact hN1_lt
    obtain ⟨t₀, ht₀⟩ := hleb s (mem_univ _)
    have hs_ball : s ∈ Metric.ball t₀ (rt t₀) := ht₀ (Metric.mem_ball_self hδ)
    have ht_ball : t ∈ Metric.ball t₀ (rt t₀) :=
      ht₀ (by rw [Metric.mem_ball, dist_comm]; exact hdist_st)
    refine reducedASCohomologyMap_apply_eq_of_prism_locallyZero k c hcφ ?_
    rw [isLocallyZeroASCochain_iff_forall]
    intro w₀; obtain ⟨V, g₀, hVo, hw₀V, hsub⟩ := hW_slice t₀ w₀
    refine ⟨V, hVo, hw₀V, fun z hz ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
    have h0 : rawASCoboundary k φ (compactPrismTuple (⇑(slice s)) (⇑(slice t)) p z) = 0 := by
      refine hGdφ g₀ _ ?_; rintro _ ⟨r, rfl⟩; dsimp only [compactPrismTuple]; split_ifs with hr
      · exact hsub s hs_ball _ (hz ⟨⟨r, lt_of_le_of_lt hr p.isLt⟩, rfl⟩)
      · exact hsub t ht_ball _ (hz ⟨⟨(r : ℕ) - 1, by omega⟩, rfl⟩)
    change (-1 : ℤ) ^ (p : ℕ) *
      rawASCoboundary k φ (compactPrismTuple (⇑(slice s)) (⇑(slice t)) p z) = 0
    rw [h0, mul_zero]
  have hind : ∀ m ≤ N1,
      reducedASCohomologyMap (slice (pts 0)) k (toReducedASCohomology Z k
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) =
      reducedASCohomologyMap (slice (pts m)) k (toReducedASCohomology Z k
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c)) := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hstep m hm)
  have h0 : slice (pts 0) = f := by
    ext w; change H (pts 0, w) = f w
    rw [show pts 0 = 0 from Subtype.ext (by simp [pts]), H.apply_zero]
  have h1 : slice (pts N1) = g := by
    ext w; change H (pts N1, w) = g w
    have hpN : pts N1 = 1 := Subtype.ext (by
      have hval := hpts_val N1 le_rfl; rwa [div_self (Nat.cast_ne_zero.mpr hN1_pos.ne')] at hval)
    rw [hpN, H.apply_one]
  simpa only [h0, h1] using hind N1 le_rfl

/-- Every contractible compact topological space has vanishing reduced Alexander–Spanier
cohomology in all degrees (without any metrizability assumption). -/
theorem subsingleton_reducedASCohomology_of_contractibleSpace_of_compactSpace {Z : Type u}
    [TopologicalSpace Z] [CompactSpace Z] [ContractibleSpace Z] (k : ℕ) :
    Subsingleton (ReducedASCohomology Z k) := by
  obtain ⟨z₀, ⟨H⟩⟩ := id_nullhomotopic Z
  have heq := reducedASCohomologyMap_eq_of_homotopy_of_compactSpace H k
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  have h1 : reducedASCohomologyMap (ContinuousMap.id Z) k a = a := by
    rw [reducedASCohomologyMap_id]; rfl
  have h0 : reducedASCohomologyMap (ContinuousMap.const Z z₀) k a = 0 := by
    let p : C(Z, PUnit.{u + 1}) := ContinuousMap.const Z PUnit.unit
    let q : C(PUnit.{u + 1}, Z) := ContinuousMap.const PUnit.{u + 1} z₀
    rw [show ContinuousMap.const Z z₀ = q.comp p from rfl, reducedASCohomologyMap_comp,
      AddMonoidHom.comp_apply,
      (subsingleton_reducedASCohomology_punit k).elim (reducedASCohomologyMap q k a) 0, map_zero]
  rw [← h1, heq, h0]

end MetricFreeHomotopy

/-! ### 2. Relative AS Cohomology Vanishing for Gromov Compactifications Modulo Skeleta -/

section CompactificationSkeletonVanishing

private lemma subsingleton_relASCohomology_of_finite_diff_high_dim {V : Type u}
    (R : AbstractSimplicialComplex V) {m : ℕ} (hm : 1 ≤ m)
    {P : PreAbstractSimplicialComplex V}
    (hPR : P ≤ R.toPreAbstractSimplicialComplex)
    (hfin : (R.faces \ P.faces).Finite)
    (hdim : ∀ σ ∈ R.faces \ P.faces, m + 2 ≤ σ.card) :
    Subsingleton (RelASCohomology
      {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex}
      {y : {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex} |
        y.1.1.support ∈ P} m) := by
  classical
  suffices h : ∀ (n : ℕ) (P : PreAbstractSimplicialComplex V)
      (hPR : P ≤ R.toPreAbstractSimplicialComplex) (hfin : (R.faces \ P.faces).Finite),
      hfin.toFinset.card = n →
      (∀ σ ∈ R.faces \ P.faces, m + 2 ≤ σ.card) →
      Subsingleton (RelASCohomology
        {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex}
        {y : {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex} |
          y.1.1.support ∈ P} m) from h hfin.toFinset.card P hPR hfin rfl hdim
  intro n
  induction n with
  | zero =>
    intro P _ hfin hcard _
    have hdiff_empty : R.faces \ P.faces = ∅ :=
      Set.Finite.toFinset_eq_empty.mp (Finset.card_eq_zero.mp hcard)
    let Z := {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex}
    have huniv : {y : Z | y.1.1.support ∈ P} = univ := eq_univ_of_forall fun y ↦ by
      by_contra hnot
      have hmem : y.1.1.support ∈ R.faces \ P.faces := ⟨y.2, hnot⟩
      rw [hdiff_empty] at hmem; exact hmem
    rw [huniv]
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z univ m) x
    have hu0 : u.1 = 0 := by
      apply Subtype.ext
      obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z m) u.1.1
      have hloc : IsLocallyZeroASCochain m
          (fun y : Fin (m + 1) → (univ : Set Z) ↦ ψ (Subtype.val ∘ y)) :=
        mem_relASCochainSubgroup_iff.mp (hψ ▸ u.1.2)
      change u.1.1 = 0; rw [← hψ]; change asCochainMk ψ = 0; rw [asCochainMk_eq_zero_iff]
      exact hloc.comp (f := ⟨fun z : Z ↦ ⟨z, trivial⟩, Continuous.subtype_mk continuous_id _⟩)
    exact (QuotientAddGroup.eq_zero_iff u).mpr <| by
      cases m with
      | zero => exact Subtype.ext hu0
      | succ k =>
        exact (mem_relASCoboundarySubgroup_succ_iff k).mpr ⟨0, by rw [map_zero]; exact hu0.symm⟩
  | succ n ih =>
    intro P hPR hfin hcard hdim
    obtain ⟨σ, hσ_mem, hσ_min⟩ :=
      hfin.toFinset.exists_min_image Finset.card (Finset.card_pos.mp (by omega))
    have hσ_diff : σ ∈ R.faces \ P.faces := hfin.mem_toFinset.mp hσ_mem
    have hσR : σ ∈ R := hσ_diff.1
    have hcard_ge : m + 2 ≤ σ.card := hdim σ hσ_diff
    obtain ⟨j, hj_card⟩ : ∃ j, σ.card = j + 2 := ⟨σ.card - 2, by omega⟩
    have hbdP : PreAbstractSimplicialComplex.simplexBoundary σ ≤ P := fun τ hτ ↦ by
      obtain ⟨hτne, hτss⟩ := PreAbstractSimplicialComplex.mem_simplexBoundary.mp hτ
      have hτR : τ ∈ R := R.isRelLowerSet_faces.mem_of_le hσR hτss.le hτne
      by_contra hτnotP
      have := hσ_min τ (hfin.mem_toFinset.mpr ⟨hτR, hτnotP⟩)
      have := Finset.card_lt_card hτss; omega
    let Q : PreAbstractSimplicialComplex V := P ⊔ PreAbstractSimplicialComplex.simplex σ
    have hPQ : P ≤ Q := le_sup_left
    have hQR : Q ≤ R.toPreAbstractSimplicialComplex :=
      sup_le hPR fun τ hτ ↦ R.isRelLowerSet_faces.mem_of_le hσR
        (PreAbstractSimplicialComplex.mem_simplex.mp hτ).2
        (PreAbstractSimplicialComplex.mem_simplex.mp hτ).1
    have hdiff_sub : R.faces \ Q.faces ⊆ R.faces \ P.faces :=
      fun _ hτ ↦ ⟨hτ.1, fun hP ↦ hτ.2 (hPQ hP)⟩
    have hfinQ : (R.faces \ Q.faces).Finite := hfin.subset hdiff_sub
    have hfinQ_eq : hfinQ.toFinset = hfin.toFinset.erase σ := by
      ext τ; simp only [Set.Finite.mem_toFinset, Finset.mem_erase, Set.mem_sdiff]
      refine ⟨fun ⟨hτR, hτnotQ⟩ ↦ ⟨fun h ↦ hτnotQ (h ▸ Or.inr
        (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨(R.isRelLowerSet_faces hσR).1,
          Finset.Subset.rfl⟩)), hτR, fun hP ↦ hτnotQ (hPQ hP)⟩, fun ⟨hneτ, hτR, hτnotP⟩ ↦ ⟨hτR,
        fun hQ ↦ hQ.elim hτnotP fun hσ' ↦ hτnotP (hbdP
          (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
            ⟨(PreAbstractSimplicialComplex.mem_simplex.mp hσ').1,
              Finset.ssubset_iff_subset_ne.mpr
                ⟨(PreAbstractSimplicialComplex.mem_simplex.mp hσ').2, hneτ⟩⟩))⟩⟩
    have hcardQ : hfinQ.toFinset.card = n := by
      rw [hfinQ_eq, Finset.card_erase_of_mem hσ_mem, hcard]; simp
    have hRQ := ih Q hQR hfinQ hcardQ (fun τ hτ ↦ hdim τ (hdiff_sub hτ))
    have hQP_raw := subsingleton_relASCohomology_adjoin_simplex hPR hσR hj_card hbdP hm (by omega)
    let Z := {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex}
    let A : Set Z := {y : Z | y.1.1.support ∈ P}; let B : Set Z := {y : Z | y.1.1.support ∈ Q}
    let eB : B ≃ₜ {x : R.Realization // x.1.support ∈ Q} :=
      { toFun := fun y ↦ ⟨y.1.1, y.2⟩, invFun := fun x ↦ ⟨⟨x.1, hQR x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have heB_img : eB '' {b : B | b.1 ∈ A} =
        {y : {x : R.Realization // x.1.support ∈ Q} | y.1.1.support ∈ P} := by
      ext y; simp only [mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨b, hb, hby⟩ ↦ hby ▸ hb, fun hy ↦ ⟨⟨⟨y.1, hQR y.2⟩, y.2⟩, hy, rfl⟩⟩
    have hbij := relASCohomology_bijective_of_homeomorph eB heB_img m
    have hBA : Subsingleton (RelASCohomology B {b : B | b.1 ∈ A} m) :=
      ⟨fun a b ↦ by
        obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b; rw [hQP_raw.elim a' b']⟩
    exact subsingleton_relASCohomology_of_triple (A := A) (B := B) (fun _ hy ↦ hPQ hy) m hRQ hBA

private lemma relASCohomology_eq_zero_of_restrict_eq_zero_and_subsingleton {Z : Type u}
    [TopologicalSpace Z] {A B : Set Z} (hAB : A ⊆ B) (k : ℕ)
    (hZB : Subsingleton (RelASCohomology Z B (k + 1))) (c : RelASCohomology Z A (k + 1))
    (hιB : (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Z)) '' {b : B | b.1 ∈ A} ⊆ A)
    (hcB : relASCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Z)) hιB (k + 1) c = 0) :
    c = 0 := by
  let ιB : C(B, Z) := ⟨Subtype.val, continuous_subtype_val⟩; let A_B : Set B := {b : B | b.1 ∈ A}
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A (k + 1)) c
  rw [relASCohomologyMap_mk] at hcB
  obtain ⟨b, hb⟩ := (mem_relASCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hcB)
  obtain ⟨ψ, hbψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup B k) b.1
  change asCochainMk ψ = b.1 at hbψ
  have hψA : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → A_B ↦ ψ (Subtype.val ∘ y)) :=
    mem_relASCochainSubgroup_iff.mp (hbψ ▸ b.2)
  let bZ_raw := zeroExtendRawCochain B k ψ
  have hbZ_relA : asCochainMk bZ_raw ∈ relASCochainSubgroup Z A k := by
    classical
    rw [mem_relASCochainSubgroup_iff]
    convert hψA.comp (f := (⟨fun a : A ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩ : C(A, A_B)))
      using 1
    ext y; exact zeroExtendRawCochain_restrict B k ψ (fun i ↦ ⟨(y i).1, hAB (y i).2⟩)
  let bZ : RelASCochain Z A k := ⟨asCochainMk bZ_raw, hbZ_relA⟩
  have hbZ_resB : asRestrict Z B k bZ.1 = b.1 := by
    change asRestrict Z B k (asCochainMk (zeroExtendRawCochain B k ψ)) = b.1
    rw [asRestrict_asCochainMk, ← hbψ]
    exact congrArg asCochainMk (funext fun y ↦ zeroExtendRawCochain_restrict B k ψ y)
  let u' : RelASCochain Z A (k + 1) := u.1 - relASCoboundary Z A k bZ
  have hu'_B : u'.1 ∈ relASCochainSubgroup Z B (k + 1) := by
    rw [← asRestrict_eq_zero_iff_mem]
    change asRestrict Z B (k + 1) (u.1.1 - asCoboundary Z k bZ.1) = 0; rw [map_sub]
    change asCochainMap ιB (k + 1) u.1.1 - asCochainMap ιB (k + 1) (asCoboundary Z k bZ.1) = 0
    rw [← asCoboundary_asCochainMap]
    change asCochainMap ιB (k + 1) u.1.1 - asCoboundary B k (asRestrict Z B k bZ.1) = 0
    rw [hbZ_resB, show asCoboundary B k b.1 = asCochainMap ιB (k + 1) u.1.1 from
      congrArg Subtype.val hb, sub_self]
  have hu'_cocyc : asCoboundary Z (k + 1) u'.1 = 0 := by
    change asCoboundary Z (k + 1) (u.1.1 - asCoboundary Z k bZ.1) = 0
    rw [map_sub, show asCoboundary Z (k + 1) u.1.1 = 0 from congrArg Subtype.val u.2,
      asCoboundary_asCoboundary, sub_self]
  let uB : relASCocycleSubgroup Z B (k + 1) := ⟨⟨u'.1, hu'_B⟩, Subtype.ext hu'_cocyc⟩
  obtain ⟨w, hw⟩ := (mem_relASCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff uB).mp (hZB.elim _ 0))
  have hw_relA : w.1 ∈ relASCochainSubgroup Z A k := by
    rw [← asRestrict_eq_zero_iff_mem]
    have hfac : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)) =
        ιB.comp ⟨fun a : A ↦ ⟨a.1, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩ := rfl
    change asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ k w.1 = 0
    rw [hfac, asCochainMap_comp, AddMonoidHom.comp_apply]
    change asCochainMap _ k (asRestrict Z B k w.1) = 0; rw [w.2, map_zero]
  refine (QuotientAddGroup.eq_zero_iff u).mpr
    ((mem_relASCoboundarySubgroup_succ_iff k).mpr ⟨bZ + ⟨w.1, hw_relA⟩, Subtype.ext ?_⟩)
  change asCoboundary Z k (bZ.1 + w.1) = u.1.1
  have hw' : asCoboundary Z k w.1 = u.1.1 - asCoboundary Z k bZ.1 := congrArg Subtype.val hw
  rw [map_add, hw', add_sub_cancel]

private lemma subsingleton_relASCohomology_compactification_of_finite_diff
    {V : Type u} (R : AbstractSimplicialComplex V)
    [Fact R.oneSkeleton.Connected] [R.oneSkeleton.LocallyFinite]
    [Metric.IsGromovHyperbolic R.oneSkeleton.WithGraphDist]
    {m : ℕ} (hm : 1 ≤ m) (oR : R.SimplicialMetric)
    {P : PreAbstractSimplicialComplex V} (hPR : P ≤ R.toPreAbstractSimplicialComplex)
    (hfin : (R.faces \ P.faces).Finite) (hdim : ∀ σ ∈ R.faces \ P.faces, m + 2 ≤ σ.card) :
    Subsingleton (RelASCohomology (Metric.GromovCompactification oR)
      ((Metric.GromovCompactification.inl oR ''
          {x : R.SimplicialMetric | x.toRealization.1.support ∈ P}) ∪
        Set.range (Metric.GromovCompactification.inr oR)) m) := by
  classical
  let _ : ProperSpace R.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite R
  let _ : IsRoughlyGeodesicFrom oR := isRoughlyGeodesicFrom_of_isRoughlyGeodesic oR
  let B : Set (Metric.GromovCompactification oR) :=
    (Metric.GromovCompactification.inl oR ''
      {x : R.SimplicialMetric | x.toRealization.1.support ∈ P}) ∪
      Set.range (Metric.GromovCompactification.inr oR)
  let eWeak : R.Realization ≃ₜ R.SimplicialMetric :=
    R.simplicialMetricHomeomorph fun v ↦
      AbstractSimplicialComplex.finite_faces_closedStar_of_locallyFinite R v
  have hB_closed : IsClosed B := by
    rw [← isOpen_compl_iff]
    have hcompl : Bᶜ = Metric.GromovCompactification.inl oR ''
        {x : R.SimplicialMetric | x.toRealization.1.support ∉ P} := by
      ext z; rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
      · simp only [B, mem_compl_iff, mem_union, mem_image, Set.mem_ofPred_eq, mem_range,
          GromovCompactification.inl_inj, GromovCompactification.inr_ne_inl, exists_false,
          or_false, exists_eq_right]
      · simp [B]
    rw [hcompl]
    exact (Metric.isOpenEmbedding_inl oR).isOpenMap _
      ((AbstractSimplicialComplex.isClosed_setOf_support_mem hPR).isOpen_compl.preimage
        eWeak.symm.continuous)
  let W : Set (Metric.GromovCompactification oR) := Set.range (Metric.GromovCompactification.inr oR)
  have hW_in_intB : closure W ⊆ interior B := by
    rw [(Metric.isClosedEmbedding_inr oR).isClosed_range.closure_eq]
    let K₀ : Set (Metric.GromovCompactification oR) :=
      ⋃ σ ∈ hfin.toFinset, Metric.GromovCompactification.inl oR ''
        {x : R.SimplicialMetric | x.toRealization.1.support ⊆ σ}
    have hK₀_compact : IsCompact K₀ := by
      refine hfin.toFinset.isCompact_biUnion fun σ hσ ↦ ?_
      let eσ := R.simplexRealizationHomeomorph σ (hfin.mem_toFinset.mp hσ).1
      have himg : (fun z : AbstractSimplicialComplex.StandardSimplex σ ↦
            Metric.GromovCompactification.inl oR (eWeak (eσ z).1)) '' univ =
          Metric.GromovCompactification.inl oR ''
            {x : R.SimplicialMetric | x.toRealization.1.support ⊆ σ} := by
        ext z; simp only [mem_image, mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨eWeak (eσ w).1, ?_, rfl⟩, fun ⟨x, hxσ, hxz⟩ ↦ ?_⟩
        · change (eσ w).1.1.support ⊆ σ
          rw [AbstractSimplicialComplex.simplexRealizationHomeomorph_val]
          exact AbstractSimplicialComplex.StandardSimplex.support_subset w
        · have hx_simp : x.toRealization.1.support ∈ PreAbstractSimplicialComplex.simplex σ :=
            PreAbstractSimplicialComplex.mem_simplex.mpr
              ⟨(R.isRelLowerSet_faces (AbstractSimplicialComplex.support_mem R x.toRealization)).1,
                hxσ⟩
          refine ⟨eσ.symm ⟨x.toRealization, hx_simp⟩, hxz ▸ congrArg _ (by
            apply AbstractSimplicialComplex.SimplicialMetric.ext
            exact congrArg Subtype.val (eσ.apply_symm_apply ⟨x.toRealization, hx_simp⟩))⟩
      rw [← himg]
      exact isCompact_univ.image ((Metric.isOpenEmbedding_inl oR).continuous.comp
        (eWeak.continuous.comp (continuous_subtype_val.comp eσ.continuous)))
    have hK₀_compl_sub_B : K₀ᶜ ⊆ B := fun z hz ↦ by
      rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
      · by_cases hxP : x.toRealization.1.support ∈ P
        · exact Or.inl ⟨x, hxP, rfl⟩
        · exfalso; exact hz (mem_iUnion₂.mpr ⟨x.toRealization.1.support,
            hfin.mem_toFinset.mpr ⟨AbstractSimplicialComplex.support_mem R x.toRealization, hxP⟩,
            ⟨x, Finset.Subset.rfl, rfl⟩⟩)
      · exact Or.inr ⟨η, rfl⟩
    refine subset_trans ?_ (interior_maximal hK₀_compl_sub_B hK₀_compact.isClosed.isOpen_compl)
    rintro _ ⟨η, rfl⟩ hmem; obtain ⟨_, _, x, _, hxeq⟩ := mem_iUnion₂.mp hmem
    exact GromovCompactification.inl_ne_inr x η hxeq
  let eInl : R.SimplicialMetric ≃ₜ (Wᶜ : Set (Metric.GromovCompactification oR)) :=
    (Metric.isOpenEmbedding_inl oR).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      ext z; rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩ <;> simp [W]))
  let ePair : {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex} ≃ₜ
      (Wᶜ : Set (Metric.GromovCompactification oR)) :=
    ({ toFun := Subtype.val
       invFun := fun x ↦ ⟨x, AbstractSimplicialComplex.support_mem R x⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       continuous_toFun := continuous_subtype_val
       continuous_invFun := continuous_id.subtype_mk _ } :
      {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex} ≃ₜ R.Realization).trans
      (eWeak.trans eInl)
  have hePair_img : ePair ''
      {y : {x : R.Realization // x.1.support ∈ R.toPreAbstractSimplicialComplex} |
        y.1.1.support ∈ P} = {z : (Wᶜ : Set (Metric.GromovCompactification oR)) | z.1 ∈ B} := by
    ext z; simp only [mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hyP, hyz⟩ ↦ hyz ▸ Or.inl ⟨eWeak y.1, hyP, rfl⟩, fun hzB ↦ ?_⟩
    rcases z.1.eq_inl_or_eq_inr with ⟨x, hzx⟩ | ⟨η, hzη⟩
    · have hxP : x.toRealization.1.support ∈ P := by
        rw [hzx] at hzB
        rcases hzB with ⟨x', hx'P, hxeq⟩ | ⟨η, hη⟩
        · rwa [← GromovCompactification.inl_inj.mp hxeq]
        · exact absurd hη (GromovCompactification.inr_ne_inl η x)
      exact ⟨⟨x.toRealization, AbstractSimplicialComplex.support_mem R x.toRealization⟩,
        hxP, Subtype.ext hzx.symm⟩
    · exact absurd ⟨η, hzη.symm⟩ z.2
  have _ := subsingleton_relASCohomology_of_finite_diff_high_dim R hm hPR hfin hdim
  have _ : Subsingleton (RelASCohomology (Wᶜ : Set (Metric.GromovCompactification oR))
      {z : (Wᶜ : Set (Metric.GromovCompactification oR)) | z.1 ∈ B} m) :=
    (relASCohomology_bijective_of_homeomorph ePair hePair_img m).1.subsingleton
  exact (relASCohomology_excision_bijective hB_closed hW_in_intB m).1.subsingleton

/-- **Relative Alexander–Spanier cohomology vanishing for a Gromov compactification
modulo its $m$-skeleton**: for any locally finite connected Gromov hyperbolic simplicial complex
`R`, any `m ≥ 1`, and basepoints `oRm`, `oR`, the compactification pair
`(GromovCompactification oR, range ιRmR_bar)` has trivial $m$-th relative Alexander–Spanier
cohomology. -/
theorem subsingleton_relASCohomology_gromovCompactification_skeleton
    {V : Type u} (R : AbstractSimplicialComplex V)
    [Fact R.oneSkeleton.Connected] [R.oneSkeleton.LocallyFinite]
    [Metric.IsGromovHyperbolic R.oneSkeleton.WithGraphDist]
    {m : ℕ} (hm : 1 ≤ m)
    [Fact (R.skeleton m).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (R.skeleton m).oneSkeleton.WithGraphDist]
    (oRm : (R.skeleton m).SimplicialMetric) (oR : R.SimplicialMetric) :
    Subsingleton (RelASCohomology (Metric.GromovCompactification oR)
      (Set.range (Metric.gromovCompactificationMap
        (AbstractSimplicialComplex.simplicialMetricMap (R.skeleton_le m))
        (AbstractSimplicialComplex.isQuasiIsometry_simplicialMetricMap_skeleton_le
          hm).isQuasiIsometricEmbedding
        oRm oR)) m) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hsk : (R.skeleton (k + 1)).oneSkeleton = R.oneSkeleton := R.oneSkeleton_skeleton hm
  let _ : (R.skeleton (k + 1)).oneSkeleton.LocallyFinite := by rw [hsk]; infer_instance
  let _ : ProperSpace R.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite R
  let _ : ProperSpace (R.skeleton (k + 1)).SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite (R.skeleton (k + 1))
  let _ : IsRoughlyGeodesicFrom oR := isRoughlyGeodesicFrom_of_isRoughlyGeodesic oR
  let _ : IsRoughlyGeodesicFrom oRm := isRoughlyGeodesicFrom_of_isRoughlyGeodesic oRm
  let ιMap := AbstractSimplicialComplex.simplicialMetricMap (R.skeleton_le (k + 1))
  let hιQI := AbstractSimplicialComplex.isQuasiIsometry_simplicialMetricMap_skeleton_le (K := R) hm
  let ιBar := Metric.gromovCompactificationMap ιMap hιQI.isQuasiIsometricEmbedding oRm oR
  let A : Set (Metric.GromovCompactification oR) := Set.range ιBar
  have hA_closed : IsClosed A := (isCompact_range ιBar.continuous).isClosed
  have hinr_sub_A : Set.range (Metric.GromovCompactification.inr oR) ⊆ A := by
    rintro _ ⟨η, rfl⟩
    let eBdry := Metric.gromovBoundaryHomeomorph hιQI oRm oR
    refine ⟨Metric.GromovCompactification.inr oRm (eBdry.symm η), ?_⟩
    rw [Metric.gromovCompactificationMap_inr, ← Metric.gromovBoundaryHomeomorph_apply hιQI oRm oR]
    exact congrArg (Metric.GromovCompactification.inr oR) (eBdry.apply_symm_apply η)
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨U, hUo, hAU, hU_kill⟩ := relASCohomologyMap_eq_zero_of_subset_isOpen hA_closed k c
  obtain ⟨ξ, _, hξ_sub⟩ :=
    Metric.exists_ball_compl_subset_of_isOpen_gromovCompactification oR hUo (hinr_sub_A.trans hAU)
  let P : PreAbstractSimplicialComplex V :=
    { faces := {σ ∈ R.faces | σ.card ≤ (k + 1) + 1 ∨
        ∀ x : R.SimplicialMetric, x.toRealization.1.support ⊆ σ →
          Metric.GromovCompactification.inl oR x ∈ U}
      isRelLowerSet_faces := fun {σ} ⟨hσR, hσ_cond⟩ ↦
        ⟨(R.isRelLowerSet_faces hσR).1, fun {τ} hτσ hτne ↦
          ⟨R.isRelLowerSet_faces.mem_of_le hσR hτσ hτne,
            hσ_cond.imp (fun hc ↦ (Finset.card_le_card hτσ).trans hc)
              (fun hU x hx ↦ hU x (hx.trans hτσ))⟩⟩ }
  have hPR : P ≤ R.toPreAbstractSimplicialComplex := fun _ hσ ↦ hσ.1
  have hfin_diff : (R.faces \ P.faces).Finite := by
    obtain ⟨w₀, _, hoR_w₀⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one R oR
    let N : ℕ := ⌈ξ + 3⌉₊
    have hS_fin := (Fact.out : R.oneSkeleton.Connected).finite_dist_le w₀ N
    refine hS_fin.toFinset.powerset.finite_toSet.subset fun σ ⟨hσR, hσnotP⟩ ↦ ?_
    have hnot_all : ¬ ∀ x : R.SimplicialMetric, x.toRealization.1.support ⊆ σ →
        Metric.GromovCompactification.inl oR x ∈ U := fun hall ↦ hσnotP ⟨hσR, Or.inr hall⟩
    push Not at hnot_all; obtain ⟨x, hxσ, hxnotU⟩ := hnot_all
    have hx_ball : dist x oR < ξ := by
      by_contra hnot; push Not at hnot
      exact hxnotU (hξ_sub ⟨x, by simpa [Metric.mem_ball, not_lt] using hnot, rfl⟩)
    rw [Finset.mem_coe, Finset.mem_powerset]; intro v hvσ; refine hS_fin.mem_toFinset.mpr ?_
    have hsame : AbstractSimplicialComplex.SameSimplex R x.toRealization (R.vertex v) :=
      ⟨σ, hσR, Finset.coe_subset.mpr hxσ, by
        rw [AbstractSimplicialComplex.support_vertex]
        exact Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hvσ)⟩
    have hxv : dist x (AbstractSimplicialComplex.SimplicialMetric.vertex R v) ≤ 1 :=
      (AbstractSimplicialComplex.dist_le_l1HalfDist_of_sameSimplex R hsame).trans
        (AbstractSimplicialComplex.l1HalfDist_vertex_le_one R x.toRealization v)
    have htri := dist_triangle4 (AbstractSimplicialComplex.SimplicialMetric.vertex R w₀) oR x
      (AbstractSimplicialComplex.SimplicialMetric.vertex R v)
    rw [dist_comm (AbstractSimplicialComplex.SimplicialMetric.vertex R w₀) oR,
      dist_comm oR x, AbstractSimplicialComplex.dist_vertex] at htri
    have hN : ξ + 3 ≤ (N : ℝ) := Nat.le_ceil _
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hdim_diff : ∀ σ ∈ R.faces \ P.faces, (k + 1) + 2 ≤ σ.card := fun σ ⟨hσR, hσnotP⟩ ↦ by
    by_contra hlt; push Not at hlt; exact hσnotP ⟨hσR, Or.inl (by omega)⟩
  let B : Set (Metric.GromovCompactification oR) :=
    (Metric.GromovCompactification.inl oR ''
      {x : R.SimplicialMetric | x.toRealization.1.support ∈ P}) ∪
      Set.range (Metric.GromovCompactification.inr oR)
  have hAB : A ⊆ B := by
    rintro _ ⟨z, rfl⟩; rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
    · left; rw [Metric.gromovCompactificationMap_inl]; refine ⟨ιMap x, ?_, rfl⟩
      have hsupp : (ιMap x).toRealization.1.support = x.toRealization.1.support := by simp [ιMap]
      have hxsk := AbstractSimplicialComplex.mem_skeleton.mp
        (AbstractSimplicialComplex.support_mem (R.skeleton (k + 1)) x.toRealization)
      change (ιMap x).toRealization.1.support ∈ P; rw [hsupp]; exact ⟨hxsk.1, Or.inl hxsk.2⟩
    · right; rw [Metric.gromovCompactificationMap_inr]; exact ⟨_, rfl⟩
  have hBU : B ⊆ U := by
    rintro z (⟨x, hxP, rfl⟩ | ⟨η, rfl⟩)
    · rcases hxP.2 with hcard | hUx
      · have hxsk : x.toRealization.1.support ∈ R.skeleton (k + 1) :=
          AbstractSimplicialComplex.mem_skeleton.mpr ⟨hxP.1, hcard⟩
        let x' : (R.skeleton (k + 1)).SimplicialMetric :=
          AbstractSimplicialComplex.SimplicialMetric.ofRealization
            ⟨x.toRealization.1, AbstractSimplicialComplex.mem_realization_iff.mpr
              ⟨x.toRealization.1.support, hxsk, by
                simpa only [AbstractSimplicialComplex.carrier_val] using
                  AbstractSimplicialComplex.mem_convexHull_carrier R x.toRealization⟩⟩
        have hιx' : ιMap x' = x := by
          apply AbstractSimplicialComplex.SimplicialMetric.ext; apply Subtype.ext
          rw [AbstractSimplicialComplex.simplicialMetricMap_apply,
            AbstractSimplicialComplex.SimplicialMetric.toRealization_ofRealization,
            AbstractSimplicialComplex.realizationMap_val]
        exact hAU ⟨Metric.GromovCompactification.inl oRm x', by
          rw [Metric.gromovCompactificationMap_inl, hιx']⟩
      · exact hUx x Finset.Subset.rfl
    · exact hAU (hinr_sub_A ⟨η, rfl⟩)
  have hZB_sub :=
    subsingleton_relASCohomology_compactification_of_finite_diff R hm oR hPR hfin_diff hdim_diff
  let ιB : C(B, Metric.GromovCompactification oR) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιB_A : ιB '' {b : B | b.1 ∈ A} ⊆ A := by rintro _ ⟨b, hb, rfl⟩; exact hb
  have hcB : relASCohomologyMap ιB hιB_A (k + 1) c = 0 :=
    hU_kill ιB hιB_A (by rintro _ ⟨b, rfl⟩; exact hBU b.2)
  exact relASCohomology_eq_zero_of_restrict_eq_zero_and_subsingleton hAB k hZB_sub c hιB_A hcB

end CompactificationSkeletonVanishing

end AlgebraicTopology

/-! ### 3. Gromov Boundary Connectedness from One-Endedness -/

namespace Metric

section OneEndedBoundaryConnectedness

universe u

private lemma isConnected_edgeSimplex {V : Type u} (E : AbstractSimplicialComplex V)
    [Fact E.oneSkeleton.Connected] {u w : V} (hadj : E.oneSkeleton.Adj u w) :
    IsConnected {x : E.SimplicialMetric |
      ∀ v ∈ x.toRealization.1.support, v = u ∨ v = w} := by
  classical
  have hpair : ({u, w} : Finset V) ∈ E := (AbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
  have hne : u ≠ w := hadj.ne
  let pt : unitInterval → AbstractSimplicialComplex.StandardSimplex ({u, w} : Finset V) := fun t ↦
    ⟨(1 - (t : ℝ)) • Finsupp.single u (1 : ℝ) + (t : ℝ) • Finsupp.single w (1 : ℝ), by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      have hsupp : ((1 - (t : ℝ)) • Finsupp.single u (1 : ℝ) +
          (t : ℝ) • Finsupp.single w (1 : ℝ)).support ⊆ ({u, w} : Finset V) := fun v hv ↦ by
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        by_contra hnot; push Not at hnot; apply hv
        simp only [Finsupp.single_apply, Ne.symm hnot.1, Ne.symm hnot.2, ↓reduceIte]; ring
      refine ⟨fun v ↦ ?_, ?_, hsupp⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (by split_ifs <;> norm_num))
          (mul_nonneg t.2.1 (by split_ifs <;> norm_num))
      · rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl), Finset.sum_pair hne]
        simp [hne, hne.symm]⟩
  let f : unitInterval → E.SimplicialMetric := fun t ↦
    AbstractSimplicialComplex.SimplicialMetric.ofRealization
      (E.faceInclusion ⟨{u, w}, hpair⟩ (pt t))
  have hf_cont : Continuous f := by
    have hpt_cont : Continuous pt := continuous_induced_rng.mpr <| continuous_pi fun v ↦ by
      have ht : Continuous fun t : unitInterval ↦ (t : ℝ) := continuous_subtype_val
      exact (((continuous_const.sub ht).mul continuous_const).add
        (ht.mul continuous_const)).congr fun t ↦ by
        change (1 - (t : ℝ)) * (Finsupp.single u (1 : ℝ)) v +
            (t : ℝ) * (Finsupp.single w (1 : ℝ)) v =
          ((1 - (t : ℝ)) • Finsupp.single u (1 : ℝ) + (t : ℝ) • Finsupp.single w (1 : ℝ)) v
        rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (AbstractSimplicialComplex.continuous_ofRealization E).comp
      ((E.continuous_faceInclusion ⟨{u, w}, hpair⟩).comp hpt_cont)
  have hf_range : Set.range f =
      {x : E.SimplicialMetric | ∀ v ∈ x.toRealization.1.support, v = u ∨ v = w} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ht⟩ v hv ↦ by
      subst ht
      have hsub : (E.faceInclusion ⟨{u, w}, hpair⟩ (pt t)).1.support ⊆ ({u, w} : Finset V) := by
        rw [AbstractSimplicialComplex.faceInclusion_val]
        exact AbstractSimplicialComplex.StandardSimplex.support_subset _
      simpa using hsub hv, fun hx ↦ ?_⟩
    let t_val : ℝ := x.toRealization.1 w
    refine ⟨⟨t_val, AbstractSimplicialComplex.Realization.nonneg E x.toRealization w,
      AbstractSimplicialComplex.Realization.le_one E x.toRealization w⟩, ?_⟩
    apply AbstractSimplicialComplex.SimplicialMetric.ext; apply Subtype.ext; apply Finsupp.ext
    intro v
    have hsum : x.toRealization.1 u + x.toRealization.1 w = 1 := by
      have hsub : x.toRealization.1.support ⊆ ({u, w} : Finset V) :=
        fun z hz ↦ by simpa using hx z hz
      have hs := AbstractSimplicialComplex.Realization.sum_eq_one E x.toRealization
      rwa [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl), Finset.sum_pair hne] at hs
    rw [AbstractSimplicialComplex.SimplicialMetric.toRealization_ofRealization,
      AbstractSimplicialComplex.faceInclusion_val]
    change ((1 - t_val) • Finsupp.single u (1 : ℝ) + t_val • Finsupp.single w (1 : ℝ)) v = _
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hvu : v = u
    · subst hvu; simp only [Finsupp.single_apply, ↓reduceIte, hne.symm]; dsimp [t_val]; linarith
    · by_cases hvw : v = w
      · subst hvw; simp only [Finsupp.single_apply, ↓reduceIte, hne]; dsimp [t_val]; ring
      · have hv0 : x.toRealization.1 v = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ (hx v h).elim hvu hvw
        simp only [Finsupp.single_apply, Ne.symm hvu, Ne.symm hvw, ↓reduceIte, hv0]; ring
  rw [← hf_range]; exact isConnected_range hf_cont

private lemma exists_infinite_componentCompl_mem_of_mem_open {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite] {E : AbstractSimplicialComplex V}
    (hsk : E.oneSkeleton = X) [Fact E.oneSkeleton.Connected]
    [IsGromovHyperbolic E.oneSkeleton.WithGraphDist] (oX : X.WithGraphDist)
    {N : ℕ} {K : Finset V} (hK : ∀ v, v ∈ K ↔ X.dist oX.toVert v ≤ N)
    (ξ₀ : GromovBoundary (AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert))
    {O : Set (GromovCompactification
      (AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert))}
    (hOo : IsOpen O) (hξO : GromovCompactification.inr _ ξ₀ ∈ O) :
    ∃ C : X.ComponentCompl (K : Set V), (C : Set V).Infinite ∧ ∃ v ∈ C,
      GromovCompactification.inl (AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert)
        (AbstractSimplicialComplex.SimplicialMetric.vertex E v) ∈ O := by
  classical
  let oE : E.SimplicialMetric := AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert
  have _ : Fact X.Preconnected := ⟨(Fact.out : X.Connected).preconnected⟩
  obtain ⟨u, hu, rfl⟩ := ξ₀.exists_rep
  let v : ℕ → V := fun n ↦ (AbstractSimplicialComplex.toWithGraphDist E (u n)).toVert
  have hv_seq : IsGromovSeq oE
      (fun n ↦ AbstractSimplicialComplex.SimplicialMetric.vertex E (v n)) := by
    intro M; obtain ⟨N₀, hN₀⟩ := hu (M + 2); refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have h1 := gromovProduct_sub_le_dist oE (u m)
      (AbstractSimplicialComplex.SimplicialMetric.vertex E (v m)) (u n)
    have h2 := gromovProduct_sub_le_dist oE (u n)
      (AbstractSimplicialComplex.SimplicialMetric.vertex E (v n))
      (AbstractSimplicialComplex.SimplicialMetric.vertex E (v m))
    have hm1 := AbstractSimplicialComplex.dist_vertex_toWithGraphDist_le_one E (u m)
    have hn1 := AbstractSimplicialComplex.dist_vertex_toWithGraphDist_le_one E (u n)
    rw [gromovProduct_comm oE (u n), gromovProduct_comm oE
      (AbstractSimplicialComplex.SimplicialMetric.vertex E (v n))] at h2
    linarith [hN₀ m hm n hn]
  have hv_equiv : GromovSeqEquiv oE
      (fun n ↦ AbstractSimplicialComplex.SimplicialMetric.vertex E (v n)) u := by
    intro M; obtain ⟨N₀, hN₀⟩ := hu (M + 1); refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have h1 := gromovProduct_sub_le_dist oE (u m)
      (AbstractSimplicialComplex.SimplicialMetric.vertex E (v m)) (u n)
    have hm1 := AbstractSimplicialComplex.dist_vertex_toWithGraphDist_le_one E (u m)
    linarith [hN₀ m hm n hn]
  have htend : Tendsto (fun n ↦ GromovCompactification.inl oE
      (AbstractSimplicialComplex.SimplicialMetric.vertex E (v n))) atTop
      (𝓝 (GromovCompactification.inr oE (GromovBoundary.mk u hu))) := by
    rw [← (GromovBoundary.mk_eq_mk_iff hv_seq hu).mpr hv_equiv]; exact tendsto_inl_mk hv_seq
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend (hOo.mem_nhds hξO))
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hv_seq.tendsto_dist_atTop) ((N : ℝ) + 1)
  let N₀ := max N₁ N₂
  have hv_notK : ∀ n ≥ N₀, v n ∉ (K : Set V) := fun n hn hmem ↦ by
    have hle : X.dist oX.toVert (v n) ≤ N := (hK (v n)).mp hmem
    have hge := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [show oE = AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert from rfl,
      AbstractSimplicialComplex.dist_vertex, hsk] at hge
    have : (X.dist oX.toVert (v n) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle
    linarith
  have _ : Finite (X.ComponentCompl (K : Set V)) := X.componentCompl_finite K
  let compOf : {n : ℕ // N₀ ≤ n} → X.ComponentCompl (K : Set V) :=
    fun n ↦ X.componentComplMk (hv_notK n.1 n.2)
  have _ : Infinite {n : ℕ // N₀ ≤ n} :=
    Infinite.of_injective (fun k : ℕ ↦ ⟨N₀ + k, Nat.le_add_right N₀ k⟩)
      (fun _ _ h ↦ Nat.add_left_cancel (congrArg Subtype.val h))
  obtain ⟨C, hC_inf_fib⟩ := Finite.exists_infinite_fiber compOf
  have hC_inf_set : (compOf ⁻¹' {C}).Infinite := Set.infinite_coe_iff.mp hC_inf_fib
  have hC_inf : (C : Set V).Infinite := by
    intro hC_fin
    let M0 : ℕ := hC_fin.toFinset.sup fun w ↦ X.dist oX.toVert w
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hv_seq.tendsto_dist_atTop) ((M0 : ℝ) + 1)
    have hfin_lt : {n : {n : ℕ // N₀ ≤ n} | n.1 < M}.Finite :=
      ((Set.finite_Iio M).preimage Subtype.val_injective.injOn).subset fun _ h ↦ h
    obtain ⟨n, hnC, hn_ge⟩ := Set.not_subset.mp fun hsub ↦ hC_inf_set (hfin_lt.subset hsub)
    have hge := hM n.1 (not_lt.mp hn_ge)
    rw [show oE = AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert from rfl,
      AbstractSimplicialComplex.dist_vertex, hsk] at hge
    have hvnC : v n.1 ∈ C := by
      have hcomp : compOf n = C := hnC
      rw [← hcomp]; exact X.componentComplMk_mem (hv_notK n.1 n.2)
    have hle : (X.dist oX.toVert (v n.1) : ℝ) ≤ (M0 : ℝ) := Nat.cast_le.mpr
      (Finset.le_sup (f := fun w ↦ X.dist oX.toVert w) (hC_fin.mem_toFinset.mpr hvnC))
    linarith
  obtain ⟨n₀, hn₀C⟩ := hC_inf_set.nonempty
  refine ⟨C, hC_inf, v n₀.1, ?_, hN₁ n₀.1 ((le_max_left N₁ N₂).trans n₀.2)⟩
  have : compOf n₀ = C := hn₀C
  rw [← this]; exact X.componentComplMk_mem (hv_notK n₀.1 n₀.2)

/-- **Gromov boundary connectedness from one-endedness**: if `X : SimpleGraph V` is a
locally finite connected Gromov hyperbolic simple graph with `X.endCount = 1`, then
`GromovBoundary oX` is connected (`ConnectedSpace`) for every basepoint `oX : X.WithGraphDist`. -/
theorem connectedSpace_gromovBoundary_of_endCount_eq_one {V : Type u} (X : SimpleGraph V)
    [Fact X.Connected] [X.LocallyFinite] [IsGromovHyperbolic X.WithGraphDist]
    (hend : X.endCount = 1) (oX : X.WithGraphDist) :
    ConnectedSpace (GromovBoundary oX) := by
  classical
  have _ : Infinite V := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have h0 := X.endCount_eq_zero_of_finite; rw [hend] at h0; exact one_ne_zero h0
  have _ : Nonempty (GromovBoundary oX) :=
    SimpleGraph.nonempty_gromovBoundary_withGraphDist_of_infinite oX
  let E : AbstractSimplicialComplex V := X.cliqueComplex.skeleton 1
  have hsk : E.oneSkeleton = X := by
    rw [AbstractSimplicialComplex.oneSkeleton_skeleton X.cliqueComplex le_rfl,
      SimpleGraph.oneSkeleton_cliqueComplex]
  let _ : Fact E.oneSkeleton.Connected := ⟨by rw [hsk]; exact Fact.out⟩
  let _ : E.oneSkeleton.LocallyFinite := by rw [hsk]; infer_instance
  let eIso : E.oneSkeleton.WithGraphDist ≃ᵢ X.WithGraphDist :=
    { toFun := fun w ↦ .ofVert w.toVert, invFun := fun w ↦ .ofVert w.toVert
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        simp [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hsk] }
  let _ : IsGromovHyperbolic E.oneSkeleton.WithGraphDist := eIso.isometry.isGromovHyperbolic
  let _ : ProperSpace E.SimplicialMetric :=
    AbstractSimplicialComplex.properSpace_simplicialMetric_of_locallyFinite E
  let oE : E.SimplicialMetric := AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert
  let _ : IsRoughlyGeodesicFrom oE := isRoughlyGeodesicFrom_of_isRoughlyGeodesic oE
  let fQI : E.SimplicialMetric → X.WithGraphDist := fun x ↦
    eIso (AbstractSimplicialComplex.toWithGraphDist E x)
  have hfQI : IsQuasiIsometry (1 : ℝ) 2 fQI := by
    have h1 := AbstractSimplicialComplex.isQuasiIsometry_toWithGraphDist E
    refine ⟨⟨le_rfl, by norm_num, fun x y ↦ ?_⟩, fun w ↦ ?_⟩
    · simpa [fQI, eIso.dist_eq] using h1.isQuasiIsometricEmbedding.2.2 x y
    · obtain ⟨x, hx⟩ := h1.2 (eIso.symm w)
      exact ⟨x, (by rw [← eIso.dist_eq, eIso.apply_symm_apply] :
        dist (fQI x) w = dist (AbstractSimplicialComplex.toWithGraphDist E x)
          (eIso.symm w)).trans_le hx⟩
  let eBdry : GromovBoundary oE ≃ₜ GromovBoundary oX := gromovBoundaryHomeomorph hfQI oE oX
  suffices hpreE : PreconnectedSpace (GromovBoundary oE) by
    have _ : ConnectedSpace (GromovBoundary oE) := ⟨⟨eBdry.symm (Classical.arbitrary _)⟩⟩
    exact eBdry.surjective.connectedSpace eBdry.continuous
  refine ⟨(isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mpr
    fun A B hAc hBc hAB hdisj ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  have hAne : A.Nonempty := by
    by_contra hAe; rw [Set.not_nonempty_iff_eq_empty] at hAe
    exact hnot.2 fun z _ ↦ (hAB (mem_univ z)).elim (fun hA ↦ by simp [hAe] at hA) id
  have hBne : B.Nonempty := by
    by_contra hBe; rw [Set.not_nonempty_iff_eq_empty] at hBe
    exact hnot.1 fun z _ ↦ (hAB (mem_univ z)).elim id (fun hB ↦ by simp [hBe] at hB)
  obtain ⟨U, W, hUo, hWo, hAU, hBW, hUW_disj⟩ := normal_separation
    ((isClosedEmbedding_inr oE).isClosedMap A hAc) ((isClosedEmbedding_inr oE).isClosedMap B hBc)
    (Set.disjoint_image_of_injective (GromovCompactification.inr_injective oE) hdisj)
  have hUW_cov : Set.range (GromovCompactification.inr oE) ⊆ U ∪ W := by
    rintro _ ⟨η, rfl⟩
    exact (hAB (mem_univ η)).elim (fun hA ↦ Or.inl (hAU ⟨η, hA, rfl⟩))
      (fun hB ↦ Or.inr (hBW ⟨η, hB, rfl⟩))
  obtain ⟨ξ, _, hξ_sub⟩ :=
    exists_ball_compl_subset_of_isOpen_gromovCompactification oE (hUo.union hWo) hUW_cov
  let N : ℕ := ⌈ξ + 2⌉₊
  have hK_fin := (Fact.out : X.Connected).finite_dist_le oX.toVert N
  let K : Finset V := hK_fin.toFinset
  have hK_mem : ∀ v, v ∈ K ↔ X.dist oX.toVert v ≤ N := fun v ↦ hK_fin.mem_toFinset
  let vInl : V → GromovCompactification oE := fun v ↦
    GromovCompactification.inl oE (AbstractSimplicialComplex.SimplicialMetric.vertex E v)
  have hedge_same : ∀ {u w : V}, X.Adj u w → u ∉ (K : Set V) → w ∉ (K : Set V) →
      (vInl u ∈ U ↔ vInl w ∈ U) := fun {u w} hadj huK hwK ↦ by
    let S_uw : Set E.SimplicialMetric :=
      {x : E.SimplicialMetric | ∀ v ∈ x.toRealization.1.support, v = u ∨ v = w}
    have hconn_S : IsConnected (GromovCompactification.inl oE '' S_uw) :=
      (isConnected_edgeSimplex E (hsk.symm ▸ hadj)).image _
        (isOpenEmbedding_inl oE).continuous.continuousOn
    have hS_sub : GromovCompactification.inl oE '' S_uw ⊆ U ∪ W := by
      rintro _ ⟨x, hxS, rfl⟩; apply hξ_sub; refine ⟨x, ?_, rfl⟩
      simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]
      obtain ⟨v, hv_supp, hxv⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one E x
      have hv_notK : v ∉ (K : Set V) := by rcases hxS v hv_supp with rfl | rfl <;> assumption
      have hgt : N < X.dist oX.toVert v := lt_of_not_ge fun hle ↦ hv_notK ((hK_mem v).mpr hle)
      have htri := dist_triangle oE x (AbstractSimplicialComplex.SimplicialMetric.vertex E v)
      rw [show oE = AbstractSimplicialComplex.SimplicialMetric.vertex E oX.toVert from rfl,
        AbstractSimplicialComplex.dist_vertex, hsk] at htri
      have hN : ξ + 2 ≤ (N : ℝ) := Nat.le_ceil _
      have hlt : (N : ℝ) < (X.dist oX.toVert v : ℝ) := Nat.cast_lt.mpr hgt
      rw [dist_comm x oE]; linarith
    have hu_mem : vInl u ∈ GromovCompactification.inl oE '' S_uw :=
      ⟨AbstractSimplicialComplex.SimplicialMetric.vertex E u, fun v hv ↦ by
        rw [AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex,
          AbstractSimplicialComplex.support_vertex, Finset.mem_singleton] at hv
        exact Or.inl hv, rfl⟩
    have hw_mem : vInl w ∈ GromovCompactification.inl oE '' S_uw :=
      ⟨AbstractSimplicialComplex.SimplicialMetric.vertex E w, fun v hv ↦ by
        rw [AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex,
          AbstractSimplicialComplex.support_vertex, Finset.mem_singleton] at hv
        exact Or.inr hv, rfl⟩
    rcases hconn_S.isPreconnected.subset_or_subset hUo hWo hUW_disj hS_sub with hsubU | hsubW
    · exact ⟨fun _ ↦ hsubU hw_mem, fun _ ↦ hsubU hu_mem⟩
    · exact ⟨fun hu ↦ absurd hu (Set.disjoint_right.mp hUW_disj (hsubW hu_mem)),
        fun hw ↦ absurd hw (Set.disjoint_right.mp hUW_disj (hsubW hw_mem))⟩
  have hcomp_U_inv : ∀ (C : X.ComponentCompl (K : Set V)) (u w : V),
      u ∈ C → w ∈ C → (vInl u ∈ U ↔ vInl w ∈ U) := fun C u w huC hwC ↦ by
    obtain ⟨p, hp⟩ := C.exists_walk_mem huC hwC; clear huC hwC
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c hadj q ih =>
      exact (hedge_same hadj (C.notMem_of_mem (hp a (by simp)))
        (C.notMem_of_mem (hp b (by simp)))).trans (ih fun z hz ↦ hp z (by simp [hz]))
  obtain ⟨ξA, hξA⟩ := hAne; obtain ⟨ξB, hξB⟩ := hBne
  obtain ⟨CA, hCA_inf, vA, hvA_CA, hvA_U⟩ :=
    exists_infinite_componentCompl_mem_of_mem_open X hsk oX hK_mem ξA hUo (hAU ⟨ξA, hξA, rfl⟩)
  obtain ⟨CB, hCB_inf, vB, hvB_CB, hvB_W⟩ :=
    exists_infinite_componentCompl_mem_of_mem_open X hsk oX hK_mem ξB hWo (hBW ⟨ξB, hξB, rfl⟩)
  have hCA_ne_CB : CA ≠ CB := by
    rintro rfl
    exact Set.disjoint_left.mp hUW_disj ((hcomp_U_inv CA vA vB hvA_CA hvB_CB).mp hvA_U) hvB_W
  have hcard_le : ENat.card {C : X.ComponentCompl (K : Set V) // (C : Set V).Infinite} ≤ 1 := by
    rw [← hend]; exact X.card_infinite_componentCompl_le_endCount K
  have hsub := (ENat.card_le_one_iff_subsingleton _).mp hcard_le
  exact hCA_ne_CB (congrArg Subtype.val (hsub.elim ⟨CA, hCA_inf⟩ ⟨CB, hCB_inf⟩))

/-- **Bestvina–Mess dimension lower bound for one-ended hyperbolic graphs**: if `X` is a locally
finite connected Gromov hyperbolic simple graph with `X.endCount = 1` and
`Metric.HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m`, then `2 ≤ m`. -/
theorem two_le_of_hasBestvinaMessBoundaryCohomology_of_endCount_eq_one {V : Type u}
    (X : SimpleGraph V) [Fact X.Connected] [X.LocallyFinite] [IsGromovHyperbolic X.WithGraphDist]
    (hend : X.endCount = 1) (oX : X.WithGraphDist) {m : ℕ}
    (hbm : HasBestvinaMessBoundaryCohomology X.WithGraphDist oX m) : 2 ≤ m := by
  have hm1 : 1 ≤ m := hbm.1
  by_contra hlt; obtain rfl : m = 1 := by omega
  have _ : ConnectedSpace (GromovBoundary oX) :=
    connectedSpace_gromovBoundary_of_endCount_eq_one X hend oX
  have _ : Subsingleton (AlgebraicTopology.ReducedASCohomology (GromovBoundary oX) 0) :=
    AlgebraicTopology.subsingleton_reducedASCohomology_zero_of_preconnectedSpace (GromovBoundary oX)
  have _ : Nontrivial (AlgebraicTopology.ReducedASCohomology (GromovBoundary oX) 0) := hbm.2.2.1
  exact false_of_nontrivial_of_subsingleton
    (AlgebraicTopology.ReducedASCohomology (GromovBoundary oX) 0)

end OneEndedBoundaryConnectedness

end Metric

/-! ### 4. Witnesses -/

namespace AlgebraicTopology

section Witnesses

/-- Unconditional witness: the relative Alexander–Spanier cohomology vanishing theorem
`subsingleton_relASCohomology_gromovCompactification_skeleton` instantiated on the full
`2`-simplex `⊤ : AbstractSimplicialComplex (Fin 3)` at `m = 1`. -/
theorem subsingleton_relASCohomology_gromovCompactification_skeleton_fin_three :
    let R : AbstractSimplicialComplex (Fin 3) := ⊤
    let _ : Fact R.oneSkeleton.Connected :=
      ⟨by rw [AbstractSimplicialComplex.oneSkeleton_top]; exact SimpleGraph.connected_top⟩
    let _ : Fact (R.skeleton 1).oneSkeleton.Connected :=
      ⟨by rw [R.oneSkeleton_skeleton le_rfl, AbstractSimplicialComplex.oneSkeleton_top]
          exact SimpleGraph.connected_top⟩
    let _ : Metric.IsGromovHyperbolic R.oneSkeleton.WithGraphDist :=
      have _ : Finite R.oneSkeleton.WithGraphDist :=
        Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
          SimpleGraph.WithGraphDist.ext h
      have _ : BoundedSpace R.oneSkeleton.WithGraphDist := ⟨(Set.toFinite _).isBounded⟩
      Metric.isGromovHyperbolic_of_boundedSpace
    let _ : Metric.IsGromovHyperbolic (R.skeleton 1).oneSkeleton.WithGraphDist :=
      have _ : Finite (R.skeleton 1).oneSkeleton.WithGraphDist :=
        Finite.of_injective SimpleGraph.WithGraphDist.toVert fun _ _ h ↦
          SimpleGraph.WithGraphDist.ext h
      have _ : BoundedSpace (R.skeleton 1).oneSkeleton.WithGraphDist := ⟨(Set.toFinite _).isBounded⟩
      Metric.isGromovHyperbolic_of_boundedSpace
    let oR1 : (R.skeleton 1).SimplicialMetric :=
      AbstractSimplicialComplex.SimplicialMetric.vertex (R.skeleton 1) 0
    let oR : R.SimplicialMetric := AbstractSimplicialComplex.SimplicialMetric.vertex R 0
    Subsingleton (RelASCohomology (Metric.GromovCompactification oR)
      (Set.range (Metric.gromovCompactificationMap
        (AbstractSimplicialComplex.simplicialMetricMap (R.skeleton_le 1))
        (AbstractSimplicialComplex.isQuasiIsometry_simplicialMetricMap_skeleton_le
          (K := R) le_rfl).isQuasiIsometricEmbedding
        oR1 oR)) 1) := by
  intro R _ _ _ _ oR1 oR
  let _ : R.oneSkeleton.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  exact subsingleton_relASCohomology_gromovCompactification_skeleton R le_rfl oR1 oR

/-- Unconditional witness: metric-free contractible compact vanishing of reduced Alexander–Spanier
cohomology on `unitInterval` in every degree `k : ℕ`. -/
theorem subsingleton_reducedASCohomology_unitInterval_metricFree (k : ℕ) :
    Subsingleton (ReducedASCohomology unitInterval k) := by
  have _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  exact subsingleton_reducedASCohomology_of_contractibleSpace_of_compactSpace k

end Witnesses

end AlgebraicTopology
