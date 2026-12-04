module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.PlanarPeierls
public import PaperLib.Probability.StatisticalMechanics.IsingSpecification

/-!
# Planar Peierls Contours and Spin-Flip Bounds for the 2D Ising Model

Planar Peierls contour separation and finite-box spontaneous magnetization lower bounds for the
zero-field nearest-neighbor Ising specification on $\mathbb{Z}^2$ under standard Lean axioms.

## Main declarations (`ProbabilityTheory.*`)

- `isingVolKernel_graphAdjInteraction_map_flip`: global spin-flip pushforward symmetry exchanging
  all-plus and all-minus boundary specifications at zero external field.
- `z2Box`, `z2Box_def`, `mem_z2Box`: centered square boxes $[-N, N]^2 \cap \mathbb{Z}^2$.
- `peierls_box_false_le`: Peierls contour upper bound $\mu_{\Lambda_N}^+(\omega_{(0, 0)} = -1) \le
  5 / 32$ whenever $7 / 8 \le 1 - \exp(-2\beta)$.
-/

public section

open MeasureTheory Set Filter Finset Matrix Topology Combinatorics.Grid
open scoped ENNReal Topology

namespace ProbabilityTheory

section PeierlsZ2

variable {I : Type*}

/-- Spin-flip pushforward of the zero-field nearest-neighbor finite-volume Ising kernel under
all-plus boundary conditions equals the corresponding all-minus boundary kernel. -/
theorem isingVolKernel_graphAdjInteraction_map_flip [Countable I] [DecidableEq I]
    {G : SimpleGraph I} [DecidableRel G.Adj] (β : ℝ) (Λ : Finset I) :
    (isingVolKernel β (graphAdjInteraction G) 0 Λ (fun _ ↦ true)).map flipConfig =
      isingVolKernel β (graphAdjInteraction G) 0 Λ (fun _ ↦ false) := by
  classical
  let _ : Fintype (Λ → Bool) := Fintype.ofFinite (Λ → Bool)
  let JΛ : Matrix Λ Λ ℝ := Matrix.of fun u v : Λ ↦ graphAdjInteraction G u.1 v.1
  let e : (Λ → Bool) ≃ (Λ → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have heff : isingVolEffField (graphAdjInteraction G) 0 Λ (fun _ ↦ false) =
      -isingVolEffField (graphAdjInteraction G) 0 Λ (fun _ ↦ true) := by
    ext u; simp only [isingVolEffField_apply, Pi.zero_apply, zero_add, Pi.neg_apply, ← tsum_neg]
    exact tsum_congr fun v ↦ by by_cases hv : v ∈ Λ <;> simp [hv]
  have hw (σ : Λ → Bool) :
      isingBoltzmannWeight β JΛ (isingVolEffField (graphAdjInteraction G) 0 Λ (fun _ ↦ false))
          (flipConfig σ) =
        isingBoltzmannWeight β JΛ (isingVolEffField (graphAdjInteraction G) 0 Λ (fun _ ↦ true))
          σ := by
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def]; simp [isingHamiltonian_def, heff]
  have hZ : isingPartition β JΛ (isingVolEffField (graphAdjInteraction G) 0 Λ (fun _ ↦ false)) =
      isingPartition β JΛ (isingVolEffField (graphAdjInteraction G) 0 Λ (fun _ ↦ true)) := by
    rw [isingPartition_def, isingPartition_def, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun σ _ ↦ hw σ
  rw [isingVolKernel_apply, isingVolKernel_apply,
    Measure.map_map measurable_flipConfig (measurable_of_finite _),
    show (flipConfig ∘ fun σ : Λ → Bool ↦ spliceExtend Λ σ (fun _ ↦ true)) =
        (fun σ : Λ → Bool ↦ spliceExtend Λ σ (fun _ ↦ false)) ∘ e from
      funext fun σ ↦ funext fun k ↦ by by_cases hk : k ∈ Λ <;> simp [e, hk],
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1; refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton σ),
    show e ⁻¹' ({σ} : Set (Λ → Bool)) = {e.symm σ} by
      ext τ; constructor <;> rintro rfl <;> simp [e],
    isingGibbsMeasure_singleton, isingGibbsMeasure_singleton]
  have hw' := hw (e.symm σ)
  rw [show flipConfig (e.symm σ) = e (e.symm σ) from rfl, e.apply_symm_apply] at hw'
  rw [← hw', hZ]

private def rayFrom (x : ℤ × ℤ) : Set (Sym2 (ℤ × ℤ)) :=
  {e | ∃ k : ℕ, e = s((x.1 + k, x.2 - 1), (x.1 + k, x.2))}

private def windingInterior (E : Set (Sym2 (ℤ × ℤ))) : Set (ℤ × ℤ) :=
  {x | Odd (E ∩ rayFrom x).ncard}

private lemma mem_rayFrom_horiz_false (a b : ℤ) (x : ℤ × ℤ) :
    s((a, b), (a + 1, b)) ∉ rayFrom x := by
  rintro ⟨k, hk⟩
  rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have hf1 := congrArg Prod.fst h1 <;> have hf2 := congrArg Prod.fst h2 <;>
    dsimp only at hf1 hf2 <;> omega

private lemma mem_rayFrom_vert_iff (a b : ℤ) (x : ℤ × ℤ) :
    s((a, b), (a, b + 1)) ∈ rayFrom x ↔ x.1 ≤ a ∧ b = x.2 - 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have hf1 := congrArg Prod.fst h1 <;> have hs1 := congrArg Prod.snd h1 <;>
      have hs2 := congrArg Prod.snd h2 <;> dsimp only at hf1 hs1 hs2 <;> omega
  · rintro ⟨hxa, rfl⟩
    exact ⟨(a - x.1).toNat, by simp [Int.toNat_of_nonneg (by omega : 0 ≤ a - x.1)]⟩

private lemma mem_rayFrom_shift_right (x y : ℤ) (z : Sym2 (ℤ × ℤ)) :
    z ∈ rayFrom (x, y) ↔ z = s((x, y - 1), (x, y)) ∨ z ∈ rayFrom (x + 1, y) := by
  constructor
  · rintro ⟨k, rfl⟩; rcases k with _ | k
    · exact Or.inl (by simp)
    · exact Or.inr ⟨k, by push_cast; rw [add_assoc, add_comm (1 : ℤ) (k : ℤ)]⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨k + 1, by push_cast; rw [add_assoc, add_comm (1 : ℤ) (k : ℤ)]⟩

private lemma mem_primalEdgeBoundary_windingInterior_iff {E : Set (Sym2 (ℤ × ℤ))}
    (hE : gridGraphZ2.IsEvenDegreeEdgeSet E) (e₀ : gridGraphZ2.edgeSet) :
    e₀ ∈ primalEdgeBoundary (windingInterior E) ↔
      (planarDualEdgeEquiv e₀ : Sym2 (ℤ × ℤ)) ∈ E := by
  classical
  have hmem_pb {S : Set (ℤ × ℤ)} {u v : ℤ × ℤ} {he : s(u, v) ∈ gridGraphZ2.edgeSet} :
      (⟨s(u, v), he⟩ : gridGraphZ2.edgeSet) ∈ primalEdgeBoundary S ↔ (u ∈ S ↔ v ∉ S) := by
    rw [mem_primalEdgeBoundary]; constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · intro h; by_cases hu : u ∈ S
      · exact ⟨u, v, rfl, hu, h.mp hu⟩
      · exact ⟨v, u, Sym2.eq_swap, not_not.mp (mt h.mpr hu), hu⟩
  rcases existsUnique_horizGridEdge_or_vertGridEdge e₀ with
      ⟨⟨p, hp, _⟩, _⟩ | ⟨⟨p, hp, _⟩, _⟩
  · rcases p with ⟨x, y⟩; subst hp
    have heq_pb : horizGridEdge x y ∈ primalEdgeBoundary (windingInterior E) ↔
        ((x, y) ∈ windingInterior E ↔ (x + 1, y) ∉ windingInterior E) := by
      rw [show horizGridEdge x y = ⟨s((x, y), (x + 1, y)), (horizGridEdge x y).2⟩ from
        Subtype.ext (coe_horizGridEdge x y)]; exact hmem_pb
    rw [heq_pb, planarDualEdgeEquiv_horizGridEdge, coe_vertGridEdge, show y - 1 + 1 = y by ring]
    let e : Sym2 (ℤ × ℤ) := s((x, y - 1), (x, y))
    have hnot : e ∉ E ∩ rayFrom (x + 1, y) := fun ⟨_, hk⟩ ↦ by
      have := (mem_rayFrom_vert_iff x (y - 1) (x + 1, y)).mp (by simpa [e] using hk); omega
    have hset : E ∩ rayFrom (x, y) =
        if e ∈ E then insert e (E ∩ rayFrom (x + 1, y)) else E ∩ rayFrom (x + 1, y) := by
      ext z; rw [Set.mem_inter_iff, mem_rayFrom_shift_right x y]
      by_cases heE : e ∈ E <;> by_cases hz : z = e <;> simp [heE, hz] <;> tauto
    simp only [windingInterior, Set.mem_ofPred_eq, hset]
    by_cases heE : e ∈ E
    · simp only [heE, ↓reduceIte, Set.ncard_insert_of_notMem hnot (hE.2.1.inter_of_left _),
        Nat.odd_add_one]; exact ⟨fun _ ↦ heE, fun _ ↦ trivial⟩
    · simp only [heE, ↓reduceIte, Nat.odd_iff]
      exact ⟨fun h ↦ by tauto, fun h ↦ absurd h heE⟩
  · rcases p with ⟨x, y⟩; subst hp
    have heq_pb : vertGridEdge x y ∈ primalEdgeBoundary (windingInterior E) ↔
        ((x, y) ∈ windingInterior E ↔ (x, y + 1) ∉ windingInterior E) := by
      rw [show vertGridEdge x y = ⟨s((x, y), (x, y + 1)), (vertGridEdge x y).2⟩ from
        Subtype.ext (coe_vertGridEdge x y)]; exact hmem_pb
    rw [heq_pb, planarDualEdgeEquiv_vertGridEdge, coe_horizGridEdge]
    let e : Sym2 (ℤ × ℤ) := s((x - 1, y), (x, y))
    let F : Finset (Sym2 (ℤ × ℤ)) := hE.2.1.toFinset
    let N : ℕ := (F.biUnion Sym2.toFinset).sup (fun p ↦ (p.1 - x).toNat + 1) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_bound : ∀ e' ∈ F, ∀ p ∈ e', p.1 < x + (N : ℤ) := fun e' he' p hp ↦ by
      have hle := Finset.le_sup (f := fun q : ℤ × ℤ ↦ (q.1 - x).toNat + 1)
        (Finset.mem_biUnion.mpr ⟨e', he', Sym2.mem_toFinset.mpr hp⟩)
      have h1 : (p.1 - x).toNat + 1 ≤ N := Nat.le_trans hle (Nat.le_succ _)
      have h2 := Int.self_le_toNat (p.1 - x); omega
    let K : Finset (ℤ × ℤ) := (Finset.range N).image fun k : ℕ ↦ (x + (k : ℤ), y)
    have heven_sum : (∑ e' ∈ F, ∑ v ∈ K, if v ∈ e' then (1 : ℕ) else 0) % 2 = 0 := by
      rw [Finset.sum_comm, Finset.sum_nat_mod, Finset.sum_eq_zero]
      · simp
      · intro v _; rw [← Nat.even_iff, show (∑ e' ∈ F, if v ∈ e' then (1 : ℕ) else 0) =
            {e' ∈ E | v ∈ e'}.ncard by
          rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1
          ext e'; simp [F, hE.2.1.mem_toFinset]]
        exact hE.2.2 v
    have hc_mod (e' : Sym2 (ℤ × ℤ)) (he' : e' ∈ F) :
        (∑ v ∈ K, if v ∈ e' then (1 : ℕ) else 0) % 2 =
          ((if e' = e then 1 else 0) + (if e' ∈ rayFrom (x, y) then 1 else 0) +
            (if e' ∈ rayFrom (x, y + 1) then 1 else 0)) % 2 := by
      rw [Finset.sum_image fun a _ b _ h ↦ by have := congrArg Prod.fst h; omega]
      have he'E : e' ∈ E := (hE.2.1.mem_toFinset).mp he'
      rcases existsUnique_horizGridEdge_or_vertGridEdge ⟨e', hE.1 he'E⟩ with
          ⟨⟨⟨a, b⟩, hab, _⟩, _⟩ | ⟨⟨⟨a, b⟩, hab, _⟩, _⟩
      · have he'_eq : e' = s((a, b), (a + 1, b)) := by
          simpa [coe_horizGridEdge] using congrArg Subtype.val hab
        have ha_lt : a + 1 < x + (N : ℤ) :=
          hN_bound e' he' (a + 1, b) (by rw [he'_eq]; simp)
        rw [he'_eq, ite_eq_right (mem_rayFrom_horiz_false a b (x, y)),
          ite_eq_right (mem_rayFrom_horiz_false a b (x, y + 1))]
        by_cases hby : b = y
        · subst hby; by_cases hax : a = x - 1
          · subst hax; have he_self : s((x - 1, b), (x - 1 + 1, b)) = e := by simp [e]
            rw [ite_eq_left he_self,
              Finset.sum_eq_single 0 (fun k _ hk0 ↦ ite_eq_right fun h ↦ by
                simp only [Sym2.mem_iff, Prod.mk.injEq] at h; omega)
              (fun h0 ↦ absurd (Finset.mem_range.mpr hN_pos) h0)]; simp
          · have hne : s((a, b), (a + 1, b)) ≠ e := fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                have hf1 := congrArg Prod.fst h1 <;> have hf2 := congrArg Prod.fst h2 <;>
                dsimp only at hf1 hf2 <;> omega
            rw [ite_eq_right hne]
            by_cases hxa : x ≤ a
            · have h1 : ((a - x).toNat : ℤ) = a - x := Int.toNat_of_nonneg (by omega)
              have h2 : ((a + 1 - x).toNat : ℤ) = a + 1 - x := Int.toNat_of_nonneg (by omega)
              rw [show (∑ k ∈ Finset.range N,
                    if (x + (k : ℤ), b) ∈ s((a, b), (a + 1, b)) then (1 : ℕ) else 0) = 2 by
                rw [← Finset.card_filter, show (Finset.range N).filter (fun k : ℕ ↦
                    (x + (k : ℤ), b) ∈ s((a, b), (a + 1, b))) =
                    ({(a - x).toNat, (a + 1 - x).toNat} : Finset ℕ) by
                  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
                    Finset.mem_singleton, Sym2.mem_iff, Prod.mk.injEq, and_true]; omega,
                  Finset.card_pair (by omega)]]
            · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ by
                simp only [Sym2.mem_iff, Prod.mk.injEq] at h; omega]; norm_num
        · have hne : s((a, b), (a + 1, b)) ≠ e := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              have hsnd := congrArg Prod.snd h1 <;> dsimp only at hsnd <;> omega
          rw [ite_eq_right hne, Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ by
            simp only [Sym2.mem_iff, Prod.mk.injEq] at h; omega]; norm_num
      · have he'_eq : e' = s((a, b), (a, b + 1)) := by
          simpa [coe_vertGridEdge] using congrArg Subtype.val hab
        have ha_lt : a < x + (N : ℤ) := hN_bound e' he' (a, b) (by rw [he'_eq]; simp)
        have hne : e' ≠ e := fun h ↦ by
          rw [he'_eq] at h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            have hs1 := congrArg Prod.snd h1 <;> have hs2 := congrArg Prod.snd h2 <;>
            dsimp only at hs1 hs2 <;> omega
        rw [ite_eq_right hne, he'_eq, mem_rayFrom_vert_iff, mem_rayFrom_vert_iff]
        have hsum_v : (∑ k ∈ Finset.range N,
              if (x + (k : ℤ), y) ∈ s((a, b), (a, b + 1)) then (1 : ℕ) else 0) =
            if x ≤ a ∧ (b = y ∨ b = y - 1) then 1 else 0 := by
          by_cases hcond : x ≤ a ∧ (b = y ∨ b = y - 1)
          · have ht' : ((a - x).toNat : ℤ) = a - x := Int.toNat_of_nonneg (by omega)
            have hmem : (x + ((a - x).toNat : ℤ), y) ∈ s((a, b), (a, b + 1)) := by
              simp only [Sym2.mem_iff, Prod.mk.injEq, ht', add_sub_cancel, true_and]; omega
            rw [ite_eq_left hcond,
              Finset.sum_eq_single (a - x).toNat (fun k _ hk ↦ ite_eq_right
                fun h ↦ by simp only [Sym2.mem_iff, Prod.mk.injEq] at h; omega)
              (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn), ite_eq_left hmem]
          · rw [ite_eq_right hcond]
            exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ by
              simp only [Sym2.mem_iff, Prod.mk.injEq] at h; omega
        rw [hsum_v]; dsimp only; split_ifs <;> omega
    have hsum_mod : (∑ e' ∈ F, ∑ v ∈ K, if v ∈ e' then (1 : ℕ) else 0) % 2 =
        ((if e ∈ E then 1 else 0) + (E ∩ rayFrom (x, y)).ncard +
          (E ∩ rayFrom (x, y + 1)).ncard) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl hc_mod, ← Finset.sum_nat_mod,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ e' ∈ F, if e' = e then (1 : ℕ) else 0) = if e ∈ E then 1 else 0 := by
        by_cases heE : e ∈ E
        · simp [heE, F, hE.2.1.mem_toFinset.mpr heE]
        · rw [ite_eq_right heE]; exact Finset.sum_eq_zero fun e' he' ↦
            ite_eq_right fun h ↦ absurd (h ▸ hE.2.1.mem_toFinset.mp he') heE
      have hnc (w : ℤ × ℤ) : (∑ e' ∈ F, if e' ∈ rayFrom w then (1 : ℕ) else 0) =
          (E ∩ rayFrom w).ncard := by
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1
        ext e'; simp [F, hE.2.1.mem_toFinset]
      rw [h1, hnc (x, y), hnc (x, y + 1)]
    rw [heven_sum] at hsum_mod
    simp only [windingInterior, Set.mem_ofPred_eq, Nat.odd_iff]
    rcases Nat.mod_two_eq_zero_or_one (E ∩ rayFrom (x, y)).ncard with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (E ∩ rayFrom (x, y + 1)).ncard with h2 | h2
    all_goals
      rw [Nat.add_mod ((if e ∈ E then 1 else 0) + _), Nat.add_mod (if e ∈ E then 1 else 0),
        h1, h2] at hsum_mod
      by_cases heE : e ∈ E <;> simp [heE, h1, h2] at hsum_mod ⊢; omega

/-- Centered square box $[-N, N]^2 \cap \mathbb{Z}^2$ as a finite subset of
$\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def z2Box (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-N : ℤ) N) ×ˢ (Finset.Icc (-N : ℤ) N)

/-- Definitional unfolding of `z2Box`. -/
theorem z2Box_def (N : ℕ) :
    z2Box N = (Finset.Icc (-N : ℤ) N) ×ˢ (Finset.Icc (-N : ℤ) N) := rfl

/-- Membership characterization for `z2Box`. -/
@[simp, grind =] theorem mem_z2Box {N : ℕ} {x : ℤ × ℤ} :
    x ∈ z2Box N ↔ -(N : ℤ) ≤ x.1 ∧ x.1 ≤ N ∧ -(N : ℤ) ≤ x.2 ∧ x.2 ≤ N := by
  simp [z2Box_def, Finset.mem_product, Finset.mem_Icc]; omega

private lemma windingInterior_subset_z2Box {N : ℕ} {S : Set (ℤ × ℤ)}
    (hS : S ⊆ (z2Box N : Set (ℤ × ℤ))) {E : Set (Sym2 (ℤ × ℤ))}
    (hE : gridGraphZ2.IsEvenDegreeEdgeSet E) (hES : E ⊆ dualBoundary S) :
    windingInterior E ⊆ (z2Box N : Set (ℤ × ℤ)) := by
  have hE_bounds : ∀ e' ∈ E, ∀ p ∈ e',
      -(N : ℤ) - 1 ≤ p.1 ∧ p.1 ≤ N ∧ -(N : ℤ) - 1 ≤ p.2 ∧ p.2 ≤ N := by
    intro e' he' p hp
    obtain ⟨e₀, he₀, rfl⟩ := mem_dualBoundary.mp (hES he')
    obtain ⟨u, w, huw, huS, _⟩ := mem_primalEdgeBoundary.mp he₀
    have huB := mem_z2Box.mp (hS huS)
    rcases existsUnique_horizGridEdge_or_vertGridEdge e₀ with
        ⟨⟨q, hq, _⟩, _⟩ | ⟨⟨q, hq, _⟩, _⟩
    · rcases q with ⟨a, b⟩; subst hq; rw [coe_horizGridEdge] at huw
      rcases Sym2.eq_iff.mp huw with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rw [Prod.ext_iff] at h1 <;>
        rw [planarDualEdgeEquiv_horizGridEdge, coe_vertGridEdge] at hp <;>
        rcases Sym2.mem_iff.mp hp with rfl | rfl <;> omega
    · rcases q with ⟨a, b⟩; subst hq; rw [coe_vertGridEdge] at huw
      rcases Sym2.eq_iff.mp huw with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rw [Prod.ext_iff] at h1 <;>
        rw [planarDualEdgeEquiv_vertGridEdge, coe_horizGridEdge] at hp <;>
        rcases Sym2.mem_iff.mp hp with rfl | rfl <;> omega
  have hnot_out : ∀ x : ℤ × ℤ, x.1 > N ∨ x.2 > N ∨ x.2 < -(N : ℤ) → x ∉ windingInterior E := by
    intro x hx hxW
    have hempty : E ∩ rayFrom x = ∅ := by
      ext e'; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro he' ⟨k, hk⟩
      have hb := hE_bounds e' he' (x.1 + k, x.2 - 1) (by rw [hk]; simp)
      have hb2 := hE_bounds e' he' (x.1 + k, x.2) (by rw [hk]; simp)
      rcases hx with h | h | h <;> dsimp only at hb hb2 <;> omega
    simp only [windingInterior, Set.mem_ofPred_eq, hempty, Set.ncard_empty] at hxW
    exact absurd hxW (by decide)
  intro x hxW; by_contra hxB
  rw [Finset.mem_coe, mem_z2Box] at hxB; push Not at hxB
  by_cases hgt : x.1 > N ∨ x.2 > N ∨ x.2 < -(N : ℤ)
  · exact hnot_out x hgt hxW
  · have hx1 : x.1 < -(N : ℤ) := by omega
    have hstep (y : ℤ) : (x.1, y) ∈ windingInterior E ↔ (x.1, y + 1) ∈ windingInterior E := by
      have hnotE : (planarDualEdgeEquiv (vertGridEdge x.1 y) : Sym2 (ℤ × ℤ)) ∉ E := fun he' ↦ by
        rw [planarDualEdgeEquiv_vertGridEdge, coe_horizGridEdge] at he'
        have hb := hE_bounds _ he' (x.1 - 1, y) (by simp); dsimp only at hb; omega
      have hpb :=
        (mem_primalEdgeBoundary_windingInterior_iff hE (vertGridEdge x.1 y)).not.mpr hnotE
      rw [mem_primalEdgeBoundary] at hpb
      exact ⟨fun h1 ↦ by
          by_contra h2; exact hpb ⟨(x.1, y), (x.1, y + 1), coe_vertGridEdge x.1 y, h1, h2⟩,
        fun h2 ↦ by
          by_contra h1
          exact hpb
            ⟨(x.1, y + 1), (x.1, y), (coe_vertGridEdge x.1 y).trans Sym2.eq_swap, h2, h1⟩⟩
    have hshift :
        ∀ n : ℕ, (x.1, x.2) ∈ windingInterior E ↔ (x.1, x.2 + n) ∈ windingInterior E := by
      intro n; induction n with
      | zero => simp
      | succ n ih => exact ih.trans (by convert hstep (x.2 + n) using 3; push_cast; ring)
    have hx_top := (hshift (N + 1 - x.2).toNat).mp hxW
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ (N : ℤ) + 1 - x.2), add_sub_cancel] at hx_top
    exact hnot_out (x.1, (N : ℤ) + 1) (Or.inr (Or.inl (by omega))) hx_top

/-- **Peierls contour bound on $\mathbb{Z}^2$ boxes**: for inverse temperature $\beta$
satisfying $7 / 8 \le 1 - \exp(-2\beta)$ and every box size $N \in \mathbb{N}$, the
all-plus-boundary finite-volume Ising probability that the origin takes spin `false` is at
most $5 / 32$. -/
theorem peierls_box_false_le {β : ℝ} (hβ : (7 : ℝ) / 8 ≤ 1 - Real.exp (-2 * β)) (N : ℕ) :
    (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 (z2Box N) (fun _ ↦ true)).real
      {ω | ω (0, 0) = false} ≤ 5 / 32 := by
  classical
  let B := z2Box N
  let _ : Fintype (B → Bool) := Fintype.ofFinite (B → Bool)
  let B₁ : Finset (ℤ × ℤ) := B ∪ B.biUnion fun u ↦ gridGraphZ2.neighborFinset u
  let J_B : Matrix B B ℝ := Matrix.of fun u v ↦ graphAdjInteraction gridGraphZ2 u.1 v.1
  let h_B : B → ℝ := isingVolEffField (graphAdjInteraction gridGraphZ2) 0 B (fun _ ↦ true)
  have h0B : ((0 : ℤ), (0 : ℤ)) ∈ B := mem_z2Box.mpr (by omega)
  let S_of (σ : B → Bool) : Set (ℤ × ℤ) := {v | spliceExtend B σ (fun _ ↦ true) v = false}
  have hS_sub (σ : B → Bool) : S_of σ ⊆ (B : Set (ℤ × ℤ)) := fun v hv ↦ by
    by_contra hvB; simp [S_of, spliceExtend_of_notMem _ _ hvB] at hv
  let C_B : ℝ := ∑ u ∈ B₁ \ B, ∑ v ∈ B₁ \ B, graphAdjInteraction gridGraphZ2 u v
  let energySum (τ : ℤ × ℤ → Bool) : ℝ :=
    ∑ u ∈ B₁, ∑ v ∈ B₁, graphAdjInteraction gridGraphZ2 u v * isingSpin (τ u) * isingSpin (τ v)
  have hham_B (σ : B → Bool) : -β * isingHamiltonian J_B h_B σ =
      (β / 2) * energySum (spliceExtend B σ (fun _ ↦ true)) - (β / 2) * C_B := by
    let τ := spliceExtend B σ (fun _ ↦ true)
    have hsplit (f : ℤ × ℤ → ℝ) : (∑ u ∈ B₁, f u) = (∑ u ∈ B, f u) + ∑ u ∈ B₁ \ B, f u := by
      rw [← Finset.sum_sdiff (Finset.subset_union_left : B ⊆ B₁), add_comm]
    have h_eff (u : B) : h_B u = ∑ v ∈ B₁ \ B, graphAdjInteraction gridGraphZ2 u.1 v := by
      simp only [h_B, isingVolEffField_apply, Pi.zero_apply, zero_add, isingSpin_true, mul_one]
      rw [tsum_eq_sum (s := B₁ \ B)]
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2]
      · intro v hv; by_cases hvB : v ∈ B
        · simp [hvB]
        · have hnot : ¬ gridGraphZ2.Adj u.1 v := fun hadj ↦ hv (Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u.1, u.2,
              (gridGraphZ2.mem_neighborFinset _ _).mpr hadj⟩), hvB⟩)
          rw [ite_eq_right hvB, graphAdjInteraction_apply, ite_eq_right hnot]
    have hquad_split : energySum τ =
        (∑ u : B, ∑ v : B, graphAdjInteraction gridGraphZ2 u.1 v.1 *
          isingSpin (σ u) * isingSpin (σ v)) + 2 * (∑ u : B, h_B u * isingSpin (σ u)) + C_B := by
      dsimp only [energySum]; rw [hsplit]; simp_rw [hsplit, Finset.sum_add_distrib]
      have h11 : (∑ u ∈ B, ∑ v ∈ B, graphAdjInteraction gridGraphZ2 u v *
            isingSpin (τ u) * isingSpin (τ v)) =
          ∑ u : B, ∑ v : B, graphAdjInteraction gridGraphZ2 u.1 v.1 *
            isingSpin (σ u) * isingSpin (σ v) := by
        rw [← Finset.sum_coe_sort B]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_coe_sort B]; exact Finset.sum_congr rfl fun v _ ↦ by simp [τ, u.2, v.2]
      have h12 : (∑ u ∈ B, ∑ v ∈ B₁ \ B, graphAdjInteraction gridGraphZ2 u v *
            isingSpin (τ u) * isingSpin (τ v)) = ∑ u : B, h_B u * isingSpin (σ u) := by
        rw [← Finset.sum_coe_sort B]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [h_eff u, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [τ, u.2, (Finset.mem_sdiff.mp hv).2]
      have h21 : (∑ u ∈ B₁ \ B, ∑ v ∈ B, graphAdjInteraction gridGraphZ2 u v *
            isingSpin (τ u) * isingSpin (τ v)) = ∑ u : B, h_B u * isingSpin (σ u) := by
        rw [Finset.sum_comm, ← Finset.sum_coe_sort B]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [h_eff v, Finset.sum_mul]; exact Finset.sum_congr rfl fun u hu ↦ by
          rw [graphAdjInteraction_symm gridGraphZ2 u v.1]
          simp [τ, v.2, (Finset.mem_sdiff.mp hu).2]
      have h22 : (∑ u ∈ B₁ \ B, ∑ v ∈ B₁ \ B, graphAdjInteraction gridGraphZ2 u v *
            isingSpin (τ u) * isingSpin (τ v)) = C_B :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
          simp [τ, (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2]
      rw [h11, h12, h21, h22]; ring
    rw [isingHamiltonian_def]; simp only [J_B, Matrix.of_apply]; rw [hquad_split]; ring
  have hcontour_prob : ∀ {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}, E ∈ oddWindingDualCycles L →
      (isingGibbsMeasure β J_B h_B).real {σ : B → Bool | E ⊆ dualBoundary (S_of σ)} ≤
        (Real.exp (-2 * β)) ^ L := by
    intro L E hE
    obtain ⟨⟨_, c, hc, rfl, rfl⟩, _⟩ := hE
    have hE_even := hc.isEvenDegreeEdgeSet; have hL_card := hc.edgeSet_ncard
    let A_E : Finset (B → Bool) :=
      Finset.univ.filter fun σ ↦ c.edgeSet ⊆ dualBoundary (S_of σ)
    rw [show {σ : B → Bool | c.edgeSet ⊆ dualBoundary (S_of σ)} = (A_E : Set (B → Bool)) by
        ext σ; simp [A_E],
      show (A_E : Set (B → Bool)) = ⋃ σ ∈ A_E, ({σ} : Set (B → Bool)) by ext σ; simp,
      measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [isingGibbsMeasure_real_singleton, ← Finset.sum_div]
    by_cases hAE : A_E = ∅
    · rw [hAE, Finset.sum_empty, zero_div]; exact pow_nonneg (Real.exp_pos _).le _
    · obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hAE
      have hI_sub : windingInterior c.edgeSet ⊆ (B : Set (ℤ × ℤ)) :=
        windingInterior_subset_z2Box (hS_sub σ₀) hE_even (Finset.mem_filter.mp hσ₀).2
      let I_fin : Finset (ℤ × ℤ) := B.filter fun v ↦ v ∈ windingInterior c.edgeSet
      let flipI : (B → Bool) → (B → Bool) := fun σ u ↦ if u.1 ∈ I_fin then !σ u else σ u
      have hflip_inj : Function.Injective flipI := fun σ₁ σ₂ h ↦ funext fun u ↦ by
        have hu := congr_fun h u; dsimp only [flipI] at hu; split_ifs at hu
        · exact by simpa using congrArg (!·) hu
        · exact hu
      have hw_gain (σ : B → Bool) (hσ : σ ∈ A_E) : isingBoltzmannWeight β J_B h_B σ =
          Real.exp (-2 * β * c.length) * isingBoltzmannWeight β J_B h_B (flipI σ) := by
        have hES : c.edgeSet ⊆ dualBoundary (S_of σ) := (Finset.mem_filter.mp hσ).2
        let τ := spliceExtend B σ (fun _ ↦ true)
        let τ' := spliceExtend B (flipI σ) (fun _ ↦ true)
        have hτ'_eq (v : ℤ × ℤ) :
            τ' v = if v ∈ windingInterior c.edgeSet then !τ v else τ v := by
          by_cases hvB : v ∈ B
          · simp [τ, τ', flipI, hvB, I_fin]
          · simp [τ, τ', hvB, show v ∉ windingInterior c.edgeSet from fun h ↦ hvB (hI_sub h)]
        let sflip (v : ℤ × ℤ) : ℝ := if v ∈ windingInterior c.edgeSet then -1 else 1
        have hsflip (v : ℤ × ℤ) : isingSpin (τ' v) = sflip v * isingSpin (τ v) := by
          by_cases hv : v ∈ windingInterior c.edgeSet <;>
            simp [sflip, hτ'_eq v, hv, isingSpin_not]
        have hdiff_pair (u v : ℤ × ℤ) :
            graphAdjInteraction gridGraphZ2 u v * isingSpin (τ' u) * isingSpin (τ' v) -
              graphAdjInteraction gridGraphZ2 u v * isingSpin (τ u) * isingSpin (τ v) =
              if gridGraphZ2.Adj u v ∧
                (u ∈ windingInterior c.edgeSet ↔ v ∉ windingInterior c.edgeSet) then 2 else 0 := by
          by_cases hadj : gridGraphZ2.Adj u v
          · have hdual : (u ∈ windingInterior c.edgeSet ↔ v ∉ windingInterior c.edgeSet) ↔
                (planarDualEdgeEquiv ⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hadj⟩ :
                  Sym2 (ℤ × ℤ)) ∈ c.edgeSet := by
              rw [← mem_primalEdgeBoundary_windingInterior_iff hE_even, mem_primalEdgeBoundary]
              refine ⟨fun h ↦ ?_, fun ⟨a, b, hab, ha, hb⟩ ↦ by
                  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
              by_cases huW : u ∈ windingInterior c.edgeSet
              · exact ⟨u, v, rfl, huW, h.mp huW⟩
              · exact ⟨v, u, Sym2.eq_swap, not_not.mp (mt h.mpr huW), huW⟩
            by_cases hc : u ∈ windingInterior c.edgeSet ↔ v ∉ windingInterior c.edgeSet
            · obtain ⟨e₀, he₀, heeq⟩ := mem_dualBoundary.mp (hES (hdual.mp hc))
              have he_in :
                  (⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hadj⟩ : gridGraphZ2.edgeSet) ∈
                    primalEdgeBoundary (S_of σ) := by
                rwa [← planarDualEdgeEquiv.injective (Subtype.ext heeq)]
              obtain ⟨a, b, hab, ha, hb⟩ := mem_primalEdgeBoundary.mp he_in
              have hneq : τ u ≠ τ v := fun heq ↦ by
                have hτ : spliceExtend B σ (fun _ ↦ true) u =
                    spliceExtend B σ (fun _ ↦ true) v := heq
                rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hb (by simp only [S_of, Set.mem_ofPred_eq] at ha ⊢; exact hτ ▸ ha)
                · exact hb (by simp only [S_of, Set.mem_ofPred_eq] at ha ⊢; exact hτ.symm ▸ ha)
              have hopp : isingSpin (τ u) * isingSpin (τ v) = -1 := by
                cases hu : τ u <;> cases hv : τ v <;> simp_all [isingSpin_true, isingSpin_false]
              have hsf : sflip u * sflip v = -1 := by
                by_cases huW : u ∈ windingInterior c.edgeSet
                · simp [sflip, huW, hc.mp huW]
                · simp [sflip, huW, not_not.mp (mt hc.mpr huW)]
              rw [hsflip u, hsflip v, graphAdjInteraction_apply, ite_eq_left hadj,
                ite_eq_left ⟨hadj, hc⟩,
                show 1 * (sflip u * isingSpin (τ u)) * (sflip v * isingSpin (τ v)) -
                    1 * isingSpin (τ u) * isingSpin (τ v) =
                    (sflip u * sflip v - 1) * (isingSpin (τ u) * isingSpin (τ v)) by ring,
                hsf, hopp]; norm_num
            · have hsame : (u ∈ windingInterior c.edgeSet ↔ v ∈ windingInterior c.edgeSet) := by
                tauto
              have hsf : sflip u * sflip v = 1 := by
                by_cases huW : u ∈ windingInterior c.edgeSet
                · simp [sflip, huW, hsame.mp huW]
                · simp [sflip, huW, mt hsame.mpr huW]
              rw [hsflip u, hsflip v, ite_eq_right fun h ↦ absurd h.2 hc]
              have hmul : graphAdjInteraction gridGraphZ2 u v * (sflip u * isingSpin (τ u)) *
                  (sflip v * isingSpin (τ v)) = (sflip u * sflip v) *
                  (graphAdjInteraction gridGraphZ2 u v * isingSpin (τ u) * isingSpin (τ v)) := by
                ring
              rw [hmul, hsf, one_mul, sub_self]
          · rw [ite_eq_right fun h ↦ absurd h.1 hadj, graphAdjInteraction_apply, ite_eq_right hadj]
            norm_num
        have hcount : (∑ u ∈ B₁, ∑ v ∈ B₁, if gridGraphZ2.Adj u v ∧
              (u ∈ windingInterior c.edgeSet ↔ v ∉ windingInterior c.edgeSet)
              then (2 : ℝ) else 0) = 4 * (c.length : ℝ) := by
          have hpair (d : Bool) : ((B₁ ×ˢ B₁).filter fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
                gridGraphZ2.Adj p.1 p.2 ∧
                  if d then (p.1 ∈ windingInterior c.edgeSet ∧ p.2 ∉ windingInterior c.edgeSet)
                  else (p.1 ∉ windingInterior c.edgeSet ∧ p.2 ∈ windingInterior c.edgeSet)).card =
                c.length := by
            have hce_fin := hE_even.2.1
            rw [← show hce_fin.toFinset.card = c.length by
              rw [← hL_card, ← Set.ncard_coe_finset, hce_fin.coe_toFinset]]
            refine Finset.card_bij (fun p hp ↦ (planarDualEdgeEquiv ⟨s(p.1, p.2),
                gridGraphZ2.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2.1⟩ : Sym2 (ℤ × ℤ)))
              ?_ ?_ ?_
            · rintro ⟨u, v⟩ hp; have hp' := Finset.mem_filter.mp hp
              rw [hce_fin.mem_toFinset, ← mem_primalEdgeBoundary_windingInterior_iff hE_even _,
                mem_primalEdgeBoundary]
              cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp'
              · exact ⟨v, u, Sym2.eq_swap, hp'.2.2.2, hp'.2.2.1⟩
              · exact ⟨u, v, rfl, hp'.2.2.1, hp'.2.2.2⟩
            · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
              have h₁' := Finset.mem_filter.mp h₁; have h₂' := Finset.mem_filter.mp h₂
              rcases Sym2.eq_iff.mp (congrArg Subtype.val
                  (planarDualEdgeEquiv.injective (Subtype.ext heq))) with
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · cases d <;> simp_all
            · intro e' he'; rw [hce_fin.mem_toFinset] at he'
              obtain ⟨u, v, huv, huW, hvW⟩ := mem_primalEdgeBoundary.mp
                ((mem_primalEdgeBoundary_windingInterior_iff hE_even
                  (planarDualEdgeEquiv.symm ⟨e', hE_even.1 he'⟩)).mpr (by simp [he']))
              have hadj := gridGraphZ2.mem_edgeSet.mp
                (by rw [← huv]; exact (planarDualEdgeEquiv.symm ⟨e', hE_even.1 he'⟩).2)
              have huB₁ : u ∈ B₁ := Finset.mem_union_left _ (hI_sub huW)
              have hvB₁ : v ∈ B₁ := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u, hI_sub huW, (gridGraphZ2.mem_neighborFinset _ _).mpr hadj⟩)
              cases d
              · refine ⟨(v, u), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hvB₁, huB₁⟩, hadj.symm, by simp [huW, hvW]⟩, ?_⟩
                rw [show (⟨s(v, u), gridGraphZ2.mem_edgeSet.mpr hadj.symm⟩ : gridGraphZ2.edgeSet) =
                    planarDualEdgeEquiv.symm ⟨e', hE_even.1 he'⟩ from
                  Subtype.ext (Sym2.eq_swap.trans huv.symm), planarDualEdgeEquiv.apply_symm_apply]
              · refine ⟨(u, v), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨huB₁, hvB₁⟩, hadj, by simp [huW, hvW]⟩, ?_⟩
                rw [show (⟨s(u, v), gridGraphZ2.mem_edgeSet.mpr hadj⟩ : gridGraphZ2.edgeSet) =
                    planarDualEdgeEquiv.symm ⟨e', hE_even.1 he'⟩ from Subtype.ext huv.symm,
                  planarDualEdgeEquiv.apply_symm_apply]
          rw [← Finset.sum_product', ← Finset.sum_filter, show (B₁ ×ˢ B₁).filter (fun p ↦
              gridGraphZ2.Adj p.1 p.2 ∧
                (p.1 ∈ windingInterior c.edgeSet ↔ p.2 ∉ windingInterior c.edgeSet)) =
              ((B₁ ×ˢ B₁).filter fun p ↦ gridGraphZ2.Adj p.1 p.2 ∧
                (p.1 ∈ windingInterior c.edgeSet ∧ p.2 ∉ windingInterior c.edgeSet)) ∪
              ((B₁ ×ˢ B₁).filter fun p ↦ gridGraphZ2.Adj p.1 p.2 ∧
                (p.1 ∉ windingInterior c.edgeSet ∧ p.2 ∈ windingInterior c.edgeSet)) by
            ext p; simp only [Finset.mem_filter, Finset.mem_union]; tauto,
            Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ h2.2.1 h1.2.1),
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have ht := hpair true; have hf := hpair false
          simp only [↓reduceIte, Bool.false_eq_true] at ht hf; rw [ht, hf]; ring
        have hsub : energySum τ' - energySum τ = 4 * (c.length : ℝ) := by
          dsimp only [energySum]; rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
          convert hcount using 2 with u _; exact Finset.sum_congr rfl fun v _ ↦ hdiff_pair u v
        have hham_diff :
            -β * isingHamiltonian J_B h_B (flipI σ) - (-β * isingHamiltonian J_B h_B σ) =
              2 * β * c.length := by
          rw [hham_B (flipI σ), hham_B σ]; dsimp only [τ, τ'] at hsub
          calc ((β / 2) * energySum (spliceExtend B (flipI σ) (fun _ ↦ true)) - (β / 2) * C_B) -
                ((β / 2) * energySum (spliceExtend B σ (fun _ ↦ true)) - (β / 2) * C_B)
            _ = (β / 2) * (energySum (spliceExtend B (flipI σ) (fun _ ↦ true)) -
                energySum (spliceExtend B σ (fun _ ↦ true))) := by ring
            _ = 2 * β * c.length := by rw [hsub]; ring
        rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add]; congr 1; linarith
      rw [div_le_iff₀ (isingPartition_pos β J_B h_B)]
      calc ∑ σ ∈ A_E, isingBoltzmannWeight β J_B h_B σ
        _ = Real.exp (-2 * β * c.length) *
              ∑ σ ∈ A_E, isingBoltzmannWeight β J_B h_B (flipI σ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl hw_gain
        _ ≤ Real.exp (-2 * β * c.length) * isingPartition β J_B h_B := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [← Finset.sum_image (f := isingBoltzmannWeight β J_B h_B)
              fun _ _ _ _ h ↦ hflip_inj h]
            exact Finset.sum_le_univ_sum_of_nonneg fun σ ↦ (isingBoltzmannWeight_pos _ _ _ _).le
        _ = (Real.exp (-2 * β)) ^ c.length * isingPartition β J_B h_B := by
            rw [show -2 * β * (c.length : ℝ) = (c.length : ℝ) * (-2 * β) by ring, Real.exp_nat_mul]
  let μ₀ := isingGibbsMeasure β J_B h_B
  have hmap_false : (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 B (fun _ ↦ true)).real
      {ω | ω (0, 0) = false} = μ₀.real {σ : B → Bool | σ ⟨(0, 0), h0B⟩ = false} := by
    rw [isingVolKernel_apply, map_measureReal_apply (measurable_of_finite _)
      ((isClopen_finset_pi_of_discrete {(0, 0)} (fun _ ↦ {false})).isClosed.measurableSet.congr
        (by ext ω; simp))]
    congr 1; ext σ; simp [h0B]
  have hcov : {σ : B → Bool | σ ⟨(0, 0), h0B⟩ = false} ⊆
      ⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4),
        {σ : B → Bool | E ⊆ dualBoundary (S_of σ)} := fun σ hσ ↦ by
    obtain ⟨u, c, hc, _, h4, hsub, hodd⟩ := exists_peierls_dual_cycle_of_finite_mem_origin
      (B.finite_toSet.subset (hS_sub σ)) (by simpa [S_of, h0B] using hσ)
    exact Set.mem_iUnion.mpr ⟨c.length - 4, Set.mem_iUnion₂.mpr ⟨c.edgeSet,
      ⟨⟨u, c, hc, (Nat.sub_add_cancel h4).symm, rfl⟩, hodd⟩, hsub⟩⟩
  have hprob (m : ℕ) : μ₀ (⋃ E ∈ oddWindingDualCycles (m + 4),
      {σ : B → Bool | E ⊆ dualBoundary (S_of σ)}) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4))) := by
    let F := (finite_oddWindingDualCycles (m + 4)).toFinset
    rw [show (⋃ E ∈ oddWindingDualCycles (m + 4), {σ : B → Bool | E ⊆ dualBoundary (S_of σ)}) =
        ⋃ E ∈ F, {σ : B → Bool | E ⊆ dualBoundary (S_of σ)} by simp [F]]
    have hterm (E : Set (Sym2 (ℤ × ℤ))) (hEF : E ∈ F) :
        μ₀ {σ : B → Bool | E ⊆ dualBoundary (S_of σ)} ≤
          ENNReal.ofReal ((Real.exp (-2 * β)) ^ (m + 4)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hcontour_prob ((Set.Finite.mem_toFinset _).mp hEF))
    refine (measure_biUnion_finset_le F _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : F.card ≤ (m + 4) * 4 ^ (m + 3) := by
      rw [show F.card = (oddWindingDualCycles (m + 4)).ncard by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
      exact ncard_oddWindingDualCycles_le (m + 4)
    have h414 : (4 : ℝ) ^ (m + 3) * (1 / 4 : ℝ) ^ (m + 3) = 1 := by rw [← mul_pow]; norm_num
    calc (F.card : ℝ) * (Real.exp (-2 * β)) ^ (m + 4)
      _ ≤ (((m + 4) * 4 ^ (m + 3) : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (m + 4) :=
          mul_le_mul (Nat.cast_le.mpr hcard)
            (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _)
            (pow_nonneg (Real.exp_pos _).le _) (Nat.cast_nonneg _)
      _ = (1 / 4 : ℝ) * (((m : ℝ) + 4) * (1 / 2 : ℝ) ^ (m + 4)) *
            ((4 : ℝ) ^ (m + 3) * (1 / 4 : ℝ) ^ (m + 3)) := by
          push_cast; rw [show (1 / 8 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow,
            show (1 / 4 : ℝ) ^ (m + 4) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m + 3) by ring]; ring
      _ = (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) := by
          rw [h414, mul_one]; push_cast; rfl
  have hs_half : Summable fun m : ℕ ↦ (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) :=
    (summable_peierlsContourSeries (p := ⟨7 / 8, by norm_num, by norm_num⟩)
      (by change 3 / 4 < (7 : ℝ) / 8; norm_num) |>.congr fun m ↦ by congr 1; norm_num).mul_left
      (1 / 4 : ℝ)
  rw [hmap_false, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))
  calc μ₀ {σ : B → Bool | σ ⟨(0, 0), h0B⟩ = false}
    _ ≤ μ₀ (⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4),
          {σ : B → Bool | E ⊆ dualBoundary (S_of σ)}) := measure_mono hcov
    _ ≤ ∑' m : ℕ, μ₀ (⋃ E ∈ oddWindingDualCycles (m + 4),
          {σ : B → Bool | E ⊆ dualBoundary (S_of σ)}) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4))) :=
        tsum_le_tsum hprob
    _ = ENNReal.ofReal (∑' m : ℕ, (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hs_half).symm
    _ = ENNReal.ofReal (5 / 32) := by
        rw [tsum_mul_left, tsum_add_four_mul_half_pow_eq]; norm_num

end PeierlsZ2

end ProbabilityTheory
