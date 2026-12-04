module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.MatedCRT.BrownianPair
public import PaperLib.Probability.MatedCRT.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SLE--LQG Mated-CRT Cell Embedding, Rescaled Disk Bounds, and Sharpness Witnesses (under standard
Lean axioms)

Formalizes the Duplantier--Miller--Sheffield and Gwynne--Miller--Sheffield SLE--Liouville
quantum gravity cell embedding pillar for mated-CRT planar maps ($\gamma \in (0, 2)$), its
rescaled unit-disk model on $B(0, 3/2)$, and unconditional base-case (under standard Lean axioms)
and
hypothesis-sharpness theorems:

1. **Monotone base case (under standard Lean axioms)**:
   for $L = R = \mathrm{id}$ and $\varepsilon > 0$, `satisfiesMatedCRTInfCond id ε k₁ k₂` never
   holds (`not_satisfiesMatedCRTInfCond_id`), `matedCRTGraph id id ε` reduces to the bi-infinite
   integer path graph (`matedCRTGraph_id_adj`), and the vertical strip cell decomposition
   `stripCell ε` satisfies `HasCellLineSegmentPaths` (`hasCellLineSegmentPaths_matedCRTGraph_id`).
2. **Roughness and mesh-positivity sharpness counterexamples (under standard Lean axioms)**:
   for $L = R = 0$ and $\varepsilon \ge 0$ (`matedCRTGraph_zero_eq_top`), as well as for arbitrary
   $L, R$ at $\varepsilon = 0$ (`matedCRTGraph_mesh_zero_eq_top`), the mated-CRT graph collapses
   to the complete graph $\top$ on $\mathbb{Z}$, whose induced subgraph on $\{0, 1, 2, 3, 4\}$ is
   isomorphic to $K_5$ and admits no `SimpleGraph.PlanarMap`
   (`isEmpty_planarMap_completeGraph_fin5`, `isEmpty_planarMap_matedCRTGraph_zero_fin5`,
   `isEmpty_planarMap_matedCRTGraph_mesh_zero_fin5`).
3. **Canonical DMS--GMS SLE--LQG cell embedding megatheorem (`dms_gms_mated_crt_embedding`)**:
   for $\gamma \in (0, 2)$, establishes almost-sure `IsPlanarCellEmbedding`,
   `HasCellLineSegmentPaths`, conditional `HasDiskTriangulationModification`, polynomial
   maximum-diameter tails on $B(0, \zeta)$ ($\zeta \in (0, 1)$), and polynomial squared-diameter
   area tails on measurable subsets $D \subseteq B(0, \zeta)$.
4. **Rescaled unit-disk model corollaries (`exists_matedCRT_unitDisk_model`,
   `exists_concrete_matedCRT_unitDisk_model`)**:
   specializes `dms_gms_mated_crt_embedding` at $\zeta = 3/4$ and dilates all cells by $2$ to
   govern $B(0, 3/2)$ and the unit-radius disk modification $(r_0, \delta) = (1, \varepsilon^q)$,
   instantiated concretely on four-coordinate glued Wiener space.

## Main declarations

* `ProbabilityTheory.not_satisfiesMatedCRTInfCond_id`, `ProbabilityTheory.matedCRTGraph_id_adj`,
  `ProbabilityTheory.stripCell`, `ProbabilityTheory.hasCellLineSegmentPaths_matedCRTGraph_id`
* `ProbabilityTheory.matedCRTGraph_zero_eq_top`, `ProbabilityTheory.matedCRTGraph_mesh_zero_eq_top`,
  `ProbabilityTheory.isEmpty_planarMap_completeGraph_fin5`,
  `ProbabilityTheory.isEmpty_planarMap_matedCRTGraph_zero_fin5`,
  `ProbabilityTheory.isEmpty_planarMap_matedCRTGraph_mesh_zero_fin5`
* `ProbabilityTheory.dms_gms_mated_crt_embedding`
* `ProbabilityTheory.exists_matedCRT_unitDisk_model`,
  `ProbabilityTheory.exists_concrete_matedCRT_unitDisk_model`
-/

@[expose] public section

noncomputable section

open Equiv Finset MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Base Case (under standard Lean axioms): Monotone Trajectories and Vertical-Strip Segment
  Paths -/

section MonotoneBaseCase

/-- **Base case (under standard Lean axioms) (infimum obstruction)**: for $\varepsilon > 0$, the
  strictly increasing
trajectory $\mathrm{id} \colon \mathbb{R} \to \mathbb{R}$ never satisfies
`satisfiesMatedCRTInfCond id ε k₁ k₂`. -/
theorem not_satisfiesMatedCRTInfCond_id {ε : ℝ} (hε : 0 < ε) (k₁ k₂ : ℤ) :
    ¬ satisfiesMatedCRTInfCond id ε k₁ k₂ := by
  rw [satisfiesMatedCRTInfCond_iff, matedCRTCellInterval_def, matedCRTCellInterval_def,
    matedCRTBetweenInterval_def, Set.image_id, Set.image_id, Set.image_id]
  rintro ⟨hk, hle⟩
  have hk_lt : (k₁ : ℝ) < (k₂ : ℝ) - 1 := by
    have h2 : k₁ + 2 ≤ k₂ := by omega
    have h2' : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast h2
    linarith
  have h2_le : ((k₂ : ℝ) - 1) * ε ≤ (k₂ : ℝ) * ε := by nlinarith
  have hm_lt : (k₁ : ℝ) * ε < ((k₂ : ℝ) - 1) * ε := mul_lt_mul_of_pos_right hk_lt hε
  have hinf2 : ((k₂ : ℝ) - 1) * ε ≤ sInf (Set.Icc (((k₂ : ℝ) - 1) * ε) ((k₂ : ℝ) * ε)) :=
    le_csInf (Set.nonempty_Icc.mpr h2_le) fun _ hy ↦ hy.1
  have hinfm : sInf (Set.Icc ((k₁ : ℝ) * ε) (((k₂ : ℝ) - 1) * ε)) ≤ (k₁ : ℝ) * ε :=
    csInf_le ⟨(k₁ : ℝ) * ε, fun _ hy ↦ hy.1⟩ (Set.left_mem_Icc.mpr hm_lt.le)
  have hmax : ((k₂ : ℝ) - 1) * ε ≤
      max (sInf (Set.Icc (((k₁ : ℝ) - 1) * ε) ((k₁ : ℝ) * ε)))
        (sInf (Set.Icc (((k₂ : ℝ) - 1) * ε) ((k₂ : ℝ) * ε))) :=
    hinf2.trans (le_max_right _ _)
  linarith

/-- **Base case (under standard Lean axioms) (path graph)**: for $\varepsilon > 0$, `matedCRTGraph
  id id ε` is the
bi-infinite integer path graph $k_1 \sim k_2 \iff |k_1 - k_2| = 1$. -/
theorem matedCRTGraph_id_adj {ε : ℝ} (hε : 0 < ε) (k₁ k₂ : ℤ) :
    (matedCRTGraph id id ε).Adj k₁ k₂ ↔ |k₁ - k₂| = 1 := by
  rw [matedCRTGraph_adj, or_iff_left_iff_imp]
  rintro (h | h) <;> exact (not_satisfiesMatedCRTInfCond_id hε _ _ h).elim

/-- Vertical strip cell
$S^\varepsilon_k = \{z \in \mathbb{C} : (k - 1)\varepsilon \le \mathrm{Re}\,z \le k\varepsilon\}$
associated with integer $k \in \mathbb{Z}$ at mesh $\varepsilon$. -/
def stripCell (ε : ℝ) (k : ℤ) : Set ℂ :=
  {z : ℂ | ((k : ℝ) - 1) * ε ≤ z.re ∧ z.re ≤ (k : ℝ) * ε}

/-- Definitional unfolding of `stripCell`. -/
theorem stripCell_def (ε : ℝ) (k : ℤ) :
    stripCell ε k = {z : ℂ | ((k : ℝ) - 1) * ε ≤ z.re ∧ z.re ≤ (k : ℝ) * ε} := rfl

@[simp, grind =]
theorem mem_stripCell {ε : ℝ} {k : ℤ} {z : ℂ} :
    z ∈ stripCell ε k ↔ ((k : ℝ) - 1) * ε ≤ z.re ∧ z.re ≤ (k : ℝ) * ε := Iff.rfl

private lemma exists_monotone_walk_matedCRTGraph (L R : ℝ → ℝ) (ε : ℝ) :
    ∀ (n : ℕ) (u : ℤ), ∃ p : (matedCRTGraph L R ε).Walk u (u + n),
      ∀ x ∈ p.support, u ≤ x ∧ x ≤ u + n := by
  intro n
  induction n with
  | zero =>
    intro u
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; omega
  | succ n ih =>
    intro u
    obtain ⟨p, hp⟩ := ih (u + 1)
    let q : (matedCRTGraph L R ε).Walk (u + 1) (u + ↑(n + 1)) :=
      p.copy rfl (by push_cast; ring)
    refine ⟨SimpleGraph.Walk.cons (matedCRTGraph_adj_consecutive L R ε u) q, fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · omega
    · rw [SimpleGraph.Walk.support_copy] at hxq
      have hxp := hp x hxq
      omega

private lemma stripCell_inter_segment_of_le {ε : ℝ} (hε : 0 < ε) {z w : ℂ} {u v x : ℤ}
    (hzu : z ∈ stripCell ε u) (hwv : w ∈ stripCell ε v) (hux : u ≤ x) (hxv : x ≤ v) :
    (stripCell ε x ∩ segment ℝ z w).Nonempty := by
  by_cases hxu : x = u
  · subst hxu; exact ⟨z, hzu, left_mem_segment ℝ z w⟩
  · by_cases hxv_eq : x = v
    · subst hxv_eq; exact ⟨w, hwv, right_mem_segment ℝ z w⟩
    · have hu_lt : (u : ℝ) ≤ (x : ℝ) - 1 := by
        have h1 : u + 1 ≤ x := by omega
        have h1' : (u : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast h1
        linarith
      have hv_gt : (x : ℝ) ≤ (v : ℝ) - 1 := by
        have h2 : x + 1 ≤ v := by omega
        have h2' : (x : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast h2
        linarith
      rw [mem_stripCell] at hzu hwv
      have hz_le : z.re ≤ ((x : ℝ) - 1) * ε := hzu.2.trans (mul_le_mul_of_nonneg_right hu_lt hε.le)
      have hx_lt : ((x : ℝ) - 1) * ε < (x : ℝ) * ε := by nlinarith
      have hw_ge : (x : ℝ) * ε ≤ w.re := (mul_le_mul_of_nonneg_right hv_gt hε.le).trans hwv.1
      have hzw_lt : z.re < w.re := (hz_le.trans_lt hx_lt).trans_le hw_ge
      have hdiff : 0 < w.re - z.re := sub_pos.mpr hzw_lt
      let t : ℝ := ((x : ℝ) * ε - z.re) / (w.re - z.re)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hz_le.trans hx_lt.le)) hdiff.le
      have ht1 : t ≤ 1 := (div_le_one hdiff).mpr (by linarith)
      let y : ℂ := (1 - t) • z + t • w
      have hy_seg : y ∈ segment ℝ z w :=
        ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
      have hy_re : y.re = (x : ℝ) * ε := by
        simp only [y, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im]
        dsimp only [t]
        field_simp [hdiff.ne']
        ring
      exact ⟨y, mem_stripCell.mpr ⟨by linarith, by linarith⟩, hy_seg⟩

/-- **Base case (under standard Lean axioms) (line-segment walk translation)**: for $\varepsilon >
  0$, the monotone
mated-CRT graph `matedCRTGraph id id ε` paired with vertical strip cells `stripCell ε` satisfies
`HasCellLineSegmentPaths`. -/
theorem hasCellLineSegmentPaths_matedCRTGraph_id {ε : ℝ} (hε : 0 < ε) :
    HasCellLineSegmentPaths (matedCRTGraph id id ε) (stripCell ε) := by
  rw [hasCellLineSegmentPaths_iff]
  intro z w u v hzu hwv
  rcases le_total u v with huv | hvu
  · let n : ℕ := (v - u).toNat
    have hn : u + (n : ℤ) = v := by omega
    obtain ⟨p, hp⟩ := exists_monotone_walk_matedCRTGraph id id ε n u
    refine ⟨p.copy rfl hn, fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hx
    obtain ⟨h1, h2⟩ := hp x hx
    exact stripCell_inter_segment_of_le hε hzu hwv h1 (hn ▸ h2)
  · let n : ℕ := (u - v).toNat
    have hn : v + (n : ℤ) = u := by omega
    obtain ⟨p, hp⟩ := exists_monotone_walk_matedCRTGraph id id ε n v
    refine ⟨(p.copy rfl hn).reverse, fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hx
    obtain ⟨h1, h2⟩ := hp x hx
    rw [segment_symm]
    exact stripCell_inter_segment_of_le hε hwv hzu h1 (hn ▸ h2)

end MonotoneBaseCase

/-! ### 2. Sharpness Counterexamples (under standard Lean axioms): Complete Graph Collapse and $K_5$
  Non-Planarity -/

section SharpnessCounterexamples

private lemma min_add_one_lt_max_of_ne_of_abs_ne_one {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂)
    (h1 : ¬ |k₁ - k₂| = 1) : min k₁ k₂ + 1 < max k₁ k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    have hd : k₁ - k₂ ≠ -1 := fun h ↦ h1 (by rw [h]; rfl)
    omega
  · exact absurd rfl hne
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    have hd : k₁ - k₂ ≠ 1 := fun h ↦ h1 (by rw [h]; rfl)
    omega

/-- **Roughness-degeneration sharpness (under standard Lean axioms)**: for $\varepsilon \ge 0$ and
  zero trajectories
$L = R = 0$, `matedCRTGraph 0 0 ε` collapses to the complete graph $\top$ on $\mathbb{Z}$. -/
theorem matedCRTGraph_zero_eq_top {ε : ℝ} (hε : 0 ≤ ε) :
    matedCRTGraph 0 0 ε = ⊤ := by
  ext k₁ k₂
  rw [matedCRTGraph_adj, SimpleGraph.top_adj]
  constructor
  · rintro (h1 | hL | hR)
    · intro heq; subst heq; simp at h1
    · intro heq; subst heq; exact absurd hL.1 (by omega)
    · intro heq; subst heq; exact absurd hR.1 (by omega)
  · intro hne
    by_cases h1 : |k₁ - k₂| = 1
    · exact Or.inl h1
    · right; left
      have hk : min k₁ k₂ + 1 < max k₁ k₂ := min_add_one_lt_max_of_ne_of_abs_ne_one hne h1
      rw [satisfiesMatedCRTInfCond_iff]
      refine ⟨hk, ?_⟩
      have hc1 : ((0 : ℝ → ℝ) '' matedCRTCellInterval ε (min k₁ k₂)) = {0} :=
        (matedCRTCellInterval_nonempty hε _).image_const 0
      have hc2 : ((0 : ℝ → ℝ) '' matedCRTCellInterval ε (max k₁ k₂)) = {0} :=
        (matedCRTCellInterval_nonempty hε _).image_const 0
      have hcm : ((0 : ℝ → ℝ) '' matedCRTBetweenInterval ε (min k₁ k₂) (max k₁ k₂)) = {0} :=
        (matedCRTBetweenInterval_nonempty hε hk.le).image_const 0
      rw [hc1, hc2, hcm, csInf_singleton, max_self]

/-- **Mesh-positivity sharpness (under standard Lean axioms)**: at mesh $\varepsilon = 0$, for
  arbitrary trajectories
$L, R \colon \mathbb{R} \to \mathbb{R}$, `matedCRTGraph L R 0 = ⊤`. -/
theorem matedCRTGraph_mesh_zero_eq_top (L R : ℝ → ℝ) :
    matedCRTGraph L R 0 = ⊤ := by
  ext k₁ k₂
  rw [matedCRTGraph_adj, SimpleGraph.top_adj]
  constructor
  · rintro (h1 | hL | hR)
    · intro heq; subst heq; simp at h1
    · intro heq; subst heq; exact absurd hL.1 (by omega)
    · intro heq; subst heq; exact absurd hR.1 (by omega)
  · intro hne
    by_cases h1 : |k₁ - k₂| = 1
    · exact Or.inl h1
    · right; left
      have hk : min k₁ k₂ + 1 < max k₁ k₂ := min_add_one_lt_max_of_ne_of_abs_ne_one hne h1
      rw [satisfiesMatedCRTInfCond_iff, matedCRTCellInterval_zero, matedCRTCellInterval_zero,
        matedCRTBetweenInterval_zero, Set.image_singleton, csInf_singleton, max_self]
      exact ⟨hk, le_rfl⟩

private lemma three_mul_orbitCount_le_card_of_no_short_cycles {α : Type*} [Fintype α]
    {φ : Perm α} (h1 : ∀ x : α, φ x ≠ x) (h2 : ∀ x : α, φ (φ x) ≠ x) :
    3 * TauCeti.orbitCount φ ≤ Fintype.card α := by
  let Q := Quotient (Perm.SameCycle.setoid φ)
  cases nonempty_fintype Q
  let g : Q × Fin 3 → α := fun ⟨q, i⟩ ↦
    match i with | ⟨0, _⟩ => q.out | ⟨1, _⟩ => φ q.out | ⟨2, _⟩ => φ (φ q.out)
  have hmk : ∀ q : Q, ∀ i : Fin 3, Quotient.mk (Perm.SameCycle.setoid φ) (g (q, i)) = q := by
    intro q ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact Quotient.out_eq q
    | 1, _ =>
      exact (Quotient.sound (⟨-1, by simp⟩ : φ.SameCycle (φ q.out) q.out)).trans (Quotient.out_eq q)
    | 2, _ =>
      have hsc : φ.SameCycle q.out (φ (φ q.out)) := ⟨2, by rw [zpow_two]; rfl⟩
      exact (Quotient.sound hsc.symm).trans (Quotient.out_eq q)
  have hinj : Function.Injective g := by
    rintro ⟨q₁, ⟨i₁, hi₁⟩⟩ ⟨q₂, ⟨i₂, hi₂⟩⟩ heq
    have hq : q₁ = q₂ := by
      have hm := hmk q₁ ⟨i₁, hi₁⟩
      rw [heq, hmk q₂ ⟨i₂, hi₂⟩] at hm
      exact hm.symm
    subst hq
    refine Prod.ext rfl (Fin.ext ?_)
    match i₁, hi₁, i₂, hi₂ with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
    | 0, _, 1, _ => exact absurd heq.symm (h1 _)
    | 1, _, 0, _ => exact absurd heq (h1 _)
    | 0, _, 2, _ => exact absurd heq.symm (h2 _)
    | 2, _, 0, _ => exact absurd heq (h2 _)
    | 1, _, 2, _ => exact absurd heq.symm (h1 _)
    | 2, _, 1, _ => exact absurd heq (h1 _)
  have hle := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, ← Nat.card_eq_fintype_card,
    ← TauCeti.orbitCount_def] at hle
  exact hle

/-- **Kuratowski $K_5$ obstruction (under standard Lean axioms)**: the complete graph on `Fin 5`
  admits no
combinatorial genus-zero planar map. -/
theorem isEmpty_planarMap_completeGraph_fin5 :
    IsEmpty (SimpleGraph.PlanarMap (SimpleGraph.completeGraph (Fin 5))) := by
  refine ⟨fun M ↦ ?_⟩
  let G := SimpleGraph.completeGraph (Fin 5)
  have hcard : Fintype.card G.Dart = 20 := by decide
  have hnoiso : ∀ v : Fin 5, ∃ w : Fin 5, G.Adj v w := by decide
  have hV : TauCeti.orbitCount M.rot = 5 := by
    simpa using M.orbitCount_rot_eq_card hnoiso
  have hE : TauCeti.orbitCount G.dartSymmPerm = 10 := by
    have hpm := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, hcard] at hpm
    omega
  have hF : TauCeti.orbitCount M.facePerm = 7 := by
    have heu := M.euler_eq_two
    rw [TauCeti.orbitCount_mul_comm, ← SimpleGraph.PlanarMap.facePerm_def, hV, hE,
      Nat.card_eq_fintype_card, hcard] at heu
    omega
  have h1 : ∀ d : G.Dart, M.facePerm d ≠ d := fun d heq ↦ by
    have hfst := M.facePerm_fst d
    rw [heq] at hfst
    exact d.adj.ne hfst
  have h2 : ∀ d : G.Dart, M.facePerm (M.facePerm d) ≠ d := fun d heq ↦ by
    have hfst1 : (M.facePerm d).fst = d.snd := M.facePerm_fst d
    have hsnd1 : (M.facePerm d).snd = d.fst := by
      have h := M.facePerm_fst (M.facePerm d)
      rwa [heq, eq_comm] at h
    have hdsym : M.facePerm d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hfst1 hsnd1)
    have hrot_fix : M.rot d.symm = d.symm := hdsym
    have hrot_inv_fix : M.rot⁻¹ d.symm = d.symm := M.rot.injective (by simp [hrot_fix])
    have hzpow_fix : ∀ m : ℤ, (M.rot ^ m) d.symm = d.symm := fun m ↦
      Int.induction_on m (by simp)
        (fun n ih ↦ by rw [zpow_add_one, Perm.mul_apply, hrot_fix, ih])
        (fun n ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hrot_inv_fix, ih])
    let S : Finset (Fin 5) := {d.snd, d.fst}
    have hlt : S.card < (Finset.univ : Finset (Fin 5)).card :=
      lt_of_le_of_lt Finset.card_le_two (by decide)
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    let d₂ : G.Dart := ⟨(d.snd, w), Ne.symm hw.1⟩
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d.symm d₂ rfl
    rw [hzpow_fix k] at hk
    have hw_eq : d.fst = w := congrArg (fun x : G.Dart ↦ x.snd) hk
    exact hw.2 hw_eq.symm
  have hbound := three_mul_orbitCount_le_card_of_no_short_cycles h1 h2
  rw [hF, hcard] at hbound
  omega

private def topInduceFin5Iso :
    ((⊤ : SimpleGraph ℤ).induce ({0, 1, 2, 3, 4} : Set ℤ)) ≃g
      SimpleGraph.completeGraph (Fin 5) where
  toFun x := ⟨x.1.toNat, by
    rcases x with ⟨v, hv⟩
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega⟩
  invFun i := ⟨(i.1 : ℤ), by fin_cases i <;> simp⟩
  left_inv x := by
    rcases x with ⟨v, hv⟩
    apply Subtype.ext
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  right_inv i := by
    fin_cases i <;> decide
  map_rel_iff' := by
    intro x y
    simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, SimpleGraph.induce_adj,
      ne_eq, Equiv.apply_eq_iff_eq, Subtype.ext_iff]

/-- **Non-planarity witness (constant trajectories) (under standard Lean axioms)**: for $\varepsilon
  \ge 0$, the
five-vertex induced subgraph of `matedCRTGraph 0 0 ε` on $\{0, 1, 2, 3, 4\}$ admits no
combinatorial genus-zero planar map. -/
theorem isEmpty_planarMap_matedCRTGraph_zero_fin5 {ε : ℝ} (hε : 0 ≤ ε) :
    IsEmpty (SimpleGraph.PlanarMap
      ((matedCRTGraph 0 0 ε).induce ({0, 1, 2, 3, 4} : Set ℤ))) := by
  rw [matedCRTGraph_zero_eq_top hε]
  exact ⟨fun M ↦ isEmpty_planarMap_completeGraph_fin5.false (M.ofIso topInduceFin5Iso)⟩

/-- **Non-planarity witness (zero mesh) (under standard Lean axioms)**: at $\varepsilon = 0$, for
  arbitrary
trajectories $L, R \colon \mathbb{R} \to \mathbb{R}$, the five-vertex induced subgraph of
`matedCRTGraph L R 0` on $\{0, 1, 2, 3, 4\}$ admits no combinatorial genus-zero planar map. -/
theorem isEmpty_planarMap_matedCRTGraph_mesh_zero_fin5 (L R : ℝ → ℝ) :
    IsEmpty (SimpleGraph.PlanarMap
      ((matedCRTGraph L R 0).induce ({0, 1, 2, 3, 4} : Set ℤ))) := by
  rw [matedCRTGraph_mesh_zero_eq_top L R]
  exact ⟨fun M ↦ isEmpty_planarMap_completeGraph_fin5.false (M.ofIso topInduceFin5Iso)⟩

end SharpnessCounterexamples

/-! ### 3. Canonical SLE--LQG Cell Embedding Megatheorem and Rescaled Disk Corollaries -/

section MegatheoremAndCorollaries

/-- **Duplantier--Miller--Sheffield and Gwynne--Miller--Sheffield SLE--LQG cell embedding and
polynomial diameter--area tail theorem**: for every subcritical Liouville quantum gravity parameter
$\gamma \in (0, 2)$, there exist strictly positive exponent and threshold functions on $(0, 1)$
such that every `matedCRTCorrelation γ`-correlated two-sided planar Brownian motion $(L, R)$ and
mesh $\varepsilon > 0$ admit a random cell family $H \colon \Omega \to \mathbb{Z} \to
\mathcal{P}(\mathbb{C})$ satisfying almost-sure `IsPlanarCellEmbedding`, `HasCellLineSegmentPaths`,
and conditional `HasDiskTriangulationModification`, together with polynomial tail bounds on maximum
cell diameters in $B(0, \zeta)$ and squared-diameter sums over measurable subsets
$D \subseteq B(0, \zeta)$ of Lebesgue area at least $\varepsilon^{\alpha_{\mathrm{area}}(\zeta)}$.
-/
megatheorem dms_gms_mated_crt_embedding {γ : ℝ} (hγ₀ : 0 < γ) (hγ₂ : γ < 2) :
    ∃ (q_max c_max ε_max A_area α_area c_area ε_area : ℝ → ℝ),
      (∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        0 < q_max ζ ∧ 0 < c_max ζ ∧ 0 < ε_max ζ ∧
        0 < A_area ζ ∧ 0 < α_area ζ ∧ 0 < c_area ζ ∧ 0 < ε_area ζ) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L R : ℝ → Ω → ℝ),
        IsCorrelatedTwoSidedBrownian (matedCRTCorrelation γ) L R P →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ H : Ω → ℤ → Set ℂ,
            (∀ᵐ ω ∂P,
              IsPlanarCellEmbedding (matedCRTGraph (L · ω) (R · ω) ε) (H ω) ∧
              HasCellLineSegmentPaths (matedCRTGraph (L · ω) (R · ω) ε) (H ω) ∧
              ∀ r₀ δ : ℝ, 0 < δ → 4 * δ < r₀ →
                (∀ v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (r₀ + 2 * δ)),
                  Metric.diam (H ω v) ≤ δ) →
                HasDiskTriangulationModification (L · ω) (R · ω) (H ω) ε r₀ δ) ∧
            (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, ε < ε_max ζ →
              P {ω | ¬ ∀ v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) ζ),
                Metric.diam (H ω v) ≤ ε ^ (q_max ζ)} ≤ ENNReal.ofReal (ε ^ (c_max ζ))) ∧
            (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, ε < ε_area ζ →
              ∀ D : Set ℂ, MeasurableSet D → D ⊆ Metric.ball (0 : ℂ) ζ →
                ε ^ (α_area ζ) ≤ (volume D).toReal →
                P {ω | ∃ F : Finset ℤ, (∀ v ∈ F, H ω v ⊆ D) ∧
                  A_area ζ * (volume D).toReal < ∑ v ∈ F, Metric.diam (H ω v) ^ 2} ≤
                    ENNReal.ofReal (ε ^ (c_area ζ)))

private lemma volume_toReal_half_complex (D : Set ℂ) :
    (volume D).toReal = 4 * (volume (((2⁻¹ : ℂ) * ·) '' D)).toReal := by
  let D₀ : Set ℂ := ((2⁻¹ : ℂ) * ·) '' D
  have hD_eq : D = (2 : ℝ) • D₀ := by
    ext z
    simp only [D₀, Set.mem_smul_set, Set.mem_image, Complex.real_smul, Complex.ofReal_ofNat]
    constructor
    · intro hz
      exact ⟨2⁻¹ * z, ⟨z, hz, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      convert hw using 1
      ring
  have hfinrank : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have hvol : volume D = ENNReal.ofReal 4 * volume D₀ := by
    rw [hD_eq, Measure.addHaar_smul volume (2 : ℝ) D₀, hfinrank]
    norm_num
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)]

/-- **Rescaled unit-disk mated-CRT model on $B(0, 3/2)$**: specializing
`dms_gms_mated_crt_embedding` at $\zeta = 3/4$ and dilating all cells by $2$ yields $\gamma$-only
constants $q, c_{\max}, A, \alpha_{\mathrm{area}}, c_{\mathrm{area}}, \varepsilon_0 > 0$ governing
cell diameters and squared-diameter area sums inside $B(0, 3/2)$ together with unit-radius disk
near-triangulation modifications at $(r_0, \delta) = (1, \varepsilon^q)$. -/
@[megatheorem_corollary]
theorem exists_matedCRT_unitDisk_model {γ : ℝ} (hγ₀ : 0 < γ) (hγ₂ : γ < 2) :
    ∃ (q c_max A α_area c_area ε₀ : ℝ),
      0 < q ∧ 0 < c_max ∧ 0 < A ∧ 0 < α_area ∧ 0 < c_area ∧ 0 < ε₀ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L R : ℝ → Ω → ℝ),
        IsCorrelatedTwoSidedBrownian (matedCRTCorrelation γ) L R P →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ H : Ω → ℤ → Set ℂ,
            (∀ᵐ ω ∂P,
              IsPlanarCellEmbedding (matedCRTGraph (L · ω) (R · ω) ε) (H ω) ∧
              HasCellLineSegmentPaths (matedCRTGraph (L · ω) (R · ω) ε) (H ω)) ∧
            (ε < ε₀ →
              4 * ε ^ q < 1 ∧
              1 + 2 * ε ^ q < 3 / 2 ∧
              (∀ᵐ ω ∂P,
                (∀ v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (3 / 2)),
                  Metric.diam (H ω v) ≤ ε ^ q) →
                HasDiskTriangulationModification (L · ω) (R · ω) (H ω) ε 1 (ε ^ q)) ∧
              P {ω | ¬ ∀ v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (3 / 2)),
                  Metric.diam (H ω v) ≤ ε ^ q} ≤ ENNReal.ofReal (ε ^ c_max) ∧
              ∀ D : Set ℂ, MeasurableSet D → D ⊆ Metric.ball (0 : ℂ) (3 / 2) →
                4 * ε ^ α_area ≤ (volume D).toReal →
                P {ω | ∃ F : Finset ℤ, (∀ v ∈ F, H ω v ⊆ D) ∧
                  A * (volume D).toReal < ∑ v ∈ F, Metric.diam (H ω v) ^ 2} ≤
                    ENNReal.ofReal (ε ^ c_area)) := by
  obtain ⟨q_max, c_maxF, ε_max, A_area, α_areaF, c_areaF, ε_area, hpos, hfam⟩ :=
    dms_gms_mated_crt_embedding hγ₀ hγ₂
  have hζ : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hq0, hc_max, hε_max, hA, hα_area, hc_area, hε_area⟩ := hpos (3 / 4) hζ
  let q : ℝ := q_max (3 / 4) / 2
  have hq : 0 < q := half_pos hq0
  let ε₁ : ℝ := (1 / 5 : ℝ) ^ (1 / q)
  have hε₁ : 0 < ε₁ := Real.rpow_pos_of_pos (by norm_num) (1 / q)
  let ε₀ : ℝ := min (min (ε_max (3 / 4)) (ε_area (3 / 4))) ε₁
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε_max hε_area) hε₁
  refine ⟨q, c_maxF (3 / 4), A_area (3 / 4), α_areaF (3 / 4), c_areaF (3 / 4), ε₀,
    hq, hc_max, hA, hα_area, hc_area, hε₀, ?_⟩
  intro Ω _ P L R hBM ε hε
  obtain ⟨H₀, hae₀, hmax₀, harea₀⟩ := hfam P L R hBM hε
  let H : Ω → ℤ → Set ℂ := fun ω v ↦ ((2 : ℂ) * ·) '' H₀ ω v
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hdiam2 (ω : Ω) (v : ℤ) : Metric.diam (H ω v) = 2 * Metric.diam (H₀ ω v) := by
    simpa [H] using diam_image_mul_complex (2 : ℂ) (H₀ ω v)
  have hreg2 (ω : Ω) :
      cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (3 / 2)) =
        cellRegionVertices (H₀ ω) (Metric.ball (0 : ℂ) (3 / 4)) := by
    have hball : (3 / 2 : ℝ) = 2 * (3 / 4) := by ring
    rw [hball]
    exact cellRegionVertices_scale_ball (H₀ ω) zero_lt_two (3 / 4)
  refine ⟨H, ?_, ?_⟩
  · filter_upwards [hae₀] with ω hω
    exact ⟨hω.1.scale h2ne, hω.2.1.scale (2 : ℂ)⟩
  · intro hε_lt
    have hε_lt_max : ε < ε_max (3 / 4) :=
      hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt_area : ε < ε_area (3 / 4) :=
      hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_lt_one_fifth : ε < ε₁ := hε_lt.trans_le (min_le_right _ _)
    have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
    have hεq_lt : ε ^ q < 1 / 5 := by
      have hr := Real.rpow_lt_rpow hε.le hε_lt_one_fifth hq
      dsimp only [ε₁] at hr
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5), one_div_mul_cancel hq.ne',
        Real.rpow_one] at hr
      exact hr
    refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
    · filter_upwards [hae₀] with ω hω hdiam_le
      have hsub_ball : Metric.ball (0 : ℂ) (1 / 2 + 2 * (ε ^ q / 2)) ⊆
          Metric.ball (0 : ℂ) (3 / 4) :=
        Metric.ball_subset_ball (by linarith)
      have hdiam₀ : ∀ v ∈ cellRegionVertices (H₀ ω) (Metric.ball (0 : ℂ) (1 / 2 + 2 * (ε ^ q / 2))),
          Metric.diam (H₀ ω v) ≤ ε ^ q / 2 := by
        intro v hv
        have hv' : v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (3 / 2)) := by
          rw [hreg2 ω]
          exact cellRegionVertices_mono hsub_ball hv
        have hle := hdiam_le v hv'
        rw [hdiam2 ω v] at hle
        linarith
      have hmod₀ := hω.2.2 (1 / 2) (ε ^ q / 2) (half_pos hεq_pos) (by linarith) hdiam₀
      have hmod := hmod₀.scale_pos (s := 2) zero_lt_two
      simpa only [H, Complex.ofReal_ofNat, show (2 : ℝ) * (1 / 2) = 1 by ring,
        show (2 : ℝ) * (ε ^ q / 2) = ε ^ q by ring] using hmod
    · refine (measure_mono ?_).trans (hmax₀ (3 / 4) hζ hε_lt_max)
      intro ω hbad hgood₀
      apply hbad
      intro v hv
      rw [hreg2 ω] at hv
      have hle₀ := hgood₀ v hv
      have h2q : 2 * ε ^ q_max (3 / 4) ≤ ε ^ q := by
        have hmul : q_max (3 / 4) = q + q := by dsimp [q]; ring
        rw [hmul, Real.rpow_add hε]
        nlinarith
      rw [hdiam2 ω v]
      linarith
    · intro D hD_meas hD_sub hD_vol
      let D₀ : Set ℂ := ((2⁻¹ : ℂ) * ·) '' D
      have hD₀_pre : D₀ = ((2 : ℂ) * ·) ⁻¹' D := by
        ext z
        simp only [D₀, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ by convert hw using 1; rw [← heq]; ring,
          fun hz ↦ ⟨2 * z, hz, by ring⟩⟩
      have hD₀_meas : MeasurableSet D₀ := by
        rw [hD₀_pre]
        exact (continuous_const.mul continuous_id).measurable hD_meas
      have hD₀_sub : D₀ ⊆ Metric.ball (0 : ℂ) (3 / 4) := by
        rintro _ ⟨z, hz, rfl⟩
        have hz_lt : ‖z‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub hz
        rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_ofNat]
        linarith
      have hvol_rel : (volume D).toReal = 4 * (volume D₀).toReal := volume_toReal_half_complex D
      have hD₀_vol : ε ^ α_areaF (3 / 4) ≤ (volume D₀).toReal := by linarith
      refine (measure_mono ?_).trans (harea₀ (3 / 4) hζ hε_lt_area D₀ hD₀_meas hD₀_sub hD₀_vol)
      rintro ω ⟨F, hF_sub, hF_sum⟩
      refine ⟨F, fun v hv z hz ↦ ?_, ?_⟩
      · exact ⟨2 * z, hF_sub v hv ⟨z, hz, rfl⟩, by ring⟩
      · have hsum_eq : (∑ v ∈ F, Metric.diam (H ω v) ^ 2) =
            4 * ∑ v ∈ F, Metric.diam (H₀ ω v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hdiam2 ω v]
          ring
        rw [hvol_rel, hsum_eq] at hF_sum
        linarith

/-- **Concrete unit-disk mated-CRT model**: combining `exists_matedCRT_unitDisk_model`
(from `dms_gms_mated_crt_embedding`) with the standard Lean axioms
`isCorrelatedTwoSidedBrownian_std`
yields a concrete realization on the canonical four-coordinate Wiener space
`Fin 4 → ℕ → C(unitInterval, ℝ)` for every $\gamma \in (0, 2)$. -/
@[megatheorem_corollary]
theorem exists_concrete_matedCRT_unitDisk_model {γ : ℝ} (hγ₀ : 0 < γ) (hγ₂ : γ < 2) :
    ∃ (q c_max A α_area c_area ε₀ : ℝ),
      0 < q ∧ 0 < c_max ∧ 0 < A ∧ 0 < α_area ∧ 0 < c_area ∧ 0 < ε₀ ∧
      let P := piGluedWienerMeasure (Fin 4)
      let L := stdTwoSidedBrownianLeft
      let R := stdTwoSidedBrownianRight (matedCRTCorrelation γ)
      IsCorrelatedTwoSidedBrownian (matedCRTCorrelation γ) L R P ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ H : (Fin 4 → ℕ → C(unitInterval, ℝ)) → ℤ → Set ℂ,
          (∀ᵐ ω ∂P,
            IsPlanarCellEmbedding (matedCRTGraph (L · ω) (R · ω) ε) (H ω) ∧
            HasCellLineSegmentPaths (matedCRTGraph (L · ω) (R · ω) ε) (H ω)) ∧
          (ε < ε₀ →
            4 * ε ^ q < 1 ∧
            1 + 2 * ε ^ q < 3 / 2 ∧
            (∀ᵐ ω ∂P,
              (∀ v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (3 / 2)),
                Metric.diam (H ω v) ≤ ε ^ q) →
              HasDiskTriangulationModification (L · ω) (R · ω) (H ω) ε 1 (ε ^ q)) ∧
            P {ω | ¬ ∀ v ∈ cellRegionVertices (H ω) (Metric.ball (0 : ℂ) (3 / 2)),
                Metric.diam (H ω v) ≤ ε ^ q} ≤ ENNReal.ofReal (ε ^ c_max) ∧
            ∀ D : Set ℂ, MeasurableSet D → D ⊆ Metric.ball (0 : ℂ) (3 / 2) →
              4 * ε ^ α_area ≤ (volume D).toReal →
              P {ω | ∃ F : Finset ℤ, (∀ v ∈ F, H ω v ⊆ D) ∧
                A * (volume D).toReal < ∑ v ∈ F, Metric.diam (H ω v) ^ 2} ≤
                  ENNReal.ofReal (ε ^ c_area)) := by
  obtain ⟨q, c_max, A, α_area, c_area, ε₀, hq, hc_max, hA, hα, hc_area, hε₀, hmod⟩ :=
    exists_matedCRT_unitDisk_model hγ₀ hγ₂
  have hBM := isCorrelatedTwoSidedBrownian_std (matedCRTCorrelation_mem_Icc γ)
  exact ⟨q, c_max, A, α_area, c_area, ε₀, hq, hc_max, hA, hα, hc_area, hε₀, hBM,
    fun hε ↦ hmod _ _ _ hBM hε⟩

end MegatheoremAndCorollaries

end ProbabilityTheory
