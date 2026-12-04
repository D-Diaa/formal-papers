module

public import PaperLib.AlgebraicGeometry.Surface.EllipticSequence

/-!
# Minus-Two Chains on Numerically Gorenstein Elliptic Resolution Graphs

Combinatorial `(-2)`-chain structure of cycles with self-intersection `-1` in Yau's elliptic
sequence on connected minimal numerically Gorenstein elliptic resolution graphs (following Okuma),
together with infinite families of `(-2)`-chain graphs, symmetric double-chain graphs, and a
4-vertex sharpness counterexample witnessing the necessity of `F̃ · F_j = 1` in the predecessor
self-intersection characterization.

## Main declarations

* `ResolutionGraph.inter_ellipticCycle_self_eq_neg_one_of_le`,
  `ResolutionGraph.existsUnique_inter_ellipticCycle_basisCycle_eq_neg_one`,
  `ResolutionGraph.ellipticMinusOneVertex`,
  `ResolutionGraph.ellipticMinusOneVertex_spec`.
* `ResolutionGraph.ellipticMinusOne_step`,
  `ResolutionGraph.ellipticCycle_sub_last_eq_sum_basisCycle`,
  `ResolutionGraph.ellipticMinusOne_chain_adj`.
* `ResolutionGraph.existsUnique_adj_ellipticSupport_of_pos`,
  `ResolutionGraph.inter_prev_eq_neg_one_iff_interMatrix_eq_neg_two_and_adj_minusOneVertex`,
  `ResolutionGraph.supportCycle_sub_smul_ellipticCycle_disjoint`.
* `ResolutionGraph.ellipticChainGraph`, `ResolutionGraph.doubleChainFin3Graph`,
  `ResolutionGraph.triangleAttachedFin4Graph`,
  `ResolutionGraph.triangleAttachedFin4Graph_lemma319_counterexample`,
  `ResolutionGraph.exists_ellipticChain_nonvacuity_witnesses`.
-/

@[expose] public section

open scoped Matrix

namespace AlgebraicGeometry

namespace ResolutionGraph

/-! ### Okuma's `(-2)`-chain structure for cycles with `Z_j^2 = -1` -/

section EllipticMinusOneChain
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_inter_ellipticCycle_basisCycle_nonpos (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) (i : ℕ) (v : ι) :
    G.ellipticCycle hconn hell i v *
      G.inter (G.ellipticCycle hconn hell i) (basisCycle v) ≤ 0 := by
  by_cases hv : v ∈ G.ellipticSupport hconn hell i
  · exact mul_nonpos_of_nonneg_of_nonpos (G.ellipticCycle_nonneg hconn hell i v)
      (G.ellipticCycle_isAntiNefOn hconn hell i v hv)
  · rw [G.ellipticCycle_eq_zero_of_notMem hconn hell hv, zero_mul]

private lemma exists_adj_across_walk {V : Type*} {Γ : SimpleGraph V} {P : V → Prop}
    {a b : V} (w : Γ.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ s t : V, P s ∧ ¬ P t ∧ Γ.Adj s t := by
  classical
  induction w with
  | nil => exact absurd ha hb
  | @cons a c _ hadj _ ih =>
    by_cases hc : P c
    · exact ih hc hb
    · exact ⟨a, c, ha, hc, hadj⟩

private lemma interMatrix_eq_zero_of_unique_adj (G : ResolutionGraph ι) {B : Finset ι} {F : ι}
    (hF_not : F ∉ B) (hF_adj : 0 < G.inter (basisCycle F) (reducedCycle B))
    (huniq : ∃! u : ι, u ∉ B ∧ 0 < G.inter (basisCycle u) (reducedCycle B))
    {u : ι} (huB : u ∉ B) (huF : u ≠ F) {v : ι} (hvB : v ∈ B) :
    G.interMatrix u v = 0 := by
  refine le_antisymm ?_ (G.interMatrix_offDiag_nonneg u v fun h ↦ huB (h ▸ hvB))
  by_contra hgt; push Not at hgt
  have hu_adj : 0 < G.inter (basisCycle u) (reducedCycle B) := by
    rw [G.inter_basisCycle_reducedCycle_eq_sum]
    exact lt_of_lt_of_le hgt (Finset.single_le_sum
      (fun w hw ↦ G.interMatrix_offDiag_nonneg u w fun h ↦ huB (h ▸ hw)) hvB)
  exact huF (huniq.unique ⟨huB, hu_adj⟩ ⟨hF_not, hF_adj⟩)

private lemma sum_attach_Ico_eq_add {M : Type*} [AddCommMonoid M] {i m : ℕ} (hlt : i < m)
    (f : ∀ k : ℕ, k ∈ Finset.Ico i m → M) :
    (∑ k ∈ (Finset.Ico i m).attach, f k.1 k.2) =
      f i (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) +
        ∑ k ∈ (Finset.Ico (i + 1) m).attach,
          f k.1 (Finset.mem_Ico.mpr
            ⟨(Nat.le_succ i).trans (Finset.mem_Ico.mp k.2).1, (Finset.mem_Ico.mp k.2).2⟩) := by
  let x₀ : {k : ℕ // k ∈ Finset.Ico i m} := ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ x₀)]
  congr 1
  refine (Finset.sum_nbij
    (fun (x : {k : ℕ // k ∈ Finset.Ico (i + 1) m}) ↦
      (⟨x.1, Finset.mem_Ico.mpr
        ⟨(Nat.le_succ i).trans (Finset.mem_Ico.mp x.2).1, (Finset.mem_Ico.mp x.2).2⟩⟩ :
        {k : ℕ // k ∈ Finset.Ico i m}))
    (fun x _ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
        have hx1 := (Finset.mem_Ico.mp x.2).1
        have hx0 : x.1 = i := congrArg Subtype.val heq
        omega, Finset.mem_attach _ _⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun z : {k : ℕ // k ∈ Finset.Ico i m} ↦ z.1) heq))
    (fun y hy ↦ by
      have hyne : y.1 ≠ i := fun h0 ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h0)
      have hy1 : i + 1 ≤ y.1 := by have := (Finset.mem_Ico.mp y.2).1; omega
      exact ⟨⟨y.1, Finset.mem_Ico.mpr ⟨hy1, (Finset.mem_Ico.mp y.2).2⟩⟩,
        Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Self-intersection `-1` propagates forward along Yau's elliptic sequence: if `Z_j^2 = -1` and
`j ≤ i ≤ m`, then `Z_i^2 = -1`. -/
theorem inter_ellipticCycle_self_eq_neg_one_of_le {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {j i : ℕ}
    (hj : G.inter (G.ellipticCycle hconn hell j) (G.ellipticCycle hconn hell j) = -1)
    (hji : j ≤ i) (hi : i ≤ G.ellipticSeqLength hconn hell) :
    G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1 := by
  have hge := G.inter_ellipticCycle_self_mono hconn hmin hell hgor hji hi
  have hneg := G.inter_self_neg (G.ellipticCycle_pos hconn hmin hell hgor hi).ne'
  omega

/-- Whenever `Z_i^2 = -1`, there is a unique component `F_i ∈ B_i` with `Z_i · E_{F_i} = -1`. -/
theorem existsUnique_inter_ellipticCycle_basisCycle_eq_neg_one {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hell : G.IsElliptic) {i : ℕ}
    (hi_sq : G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1) :
    ∃! F : ι, F ∈ G.ellipticSupport hconn hell i ∧
      G.inter (G.ellipticCycle hconn hell i) (basisCycle F) = -1 := by
  let B := G.ellipticSupport hconn hell i
  let Z := G.ellipticCycle hconn hell i
  have hterm_np : ∀ v : ι, Z v * G.inter Z (basisCycle v) ≤ 0 :=
    G.mul_inter_ellipticCycle_basisCycle_nonpos hconn hell i
  have hsum : ∑ v : ι, Z v * G.inter Z (basisCycle v) = -1 := by
    rw [← G.inter_eq_sum_inter_basisCycle]; exact hi_sq
  have hex : ∃ F : ι, Z F * G.inter Z (basisCycle F) < 0 := by
    by_contra hall; push Not at hall
    have : 0 ≤ ∑ v : ι, Z v * G.inter Z (basisCycle v) := Finset.sum_nonneg fun v _ ↦ hall v
    omega
  obtain ⟨F, hF_neg⟩ := hex
  have hFB : F ∈ B := by
    by_contra hnot
    have h0 : Z F = 0 := G.ellipticCycle_eq_zero_of_notMem hconn hell hnot
    rw [h0, zero_mul] at hF_neg; omega
  have hrest_le : ∀ w : ι, w ≠ F → Z w * G.inter Z (basisCycle w) = 0 := fun w hw ↦ by
    have h1 := Finset.add_sum_erase Finset.univ (fun v ↦ Z v * G.inter Z (basisCycle v))
      (Finset.mem_univ F)
    have h2 : ∑ v ∈ Finset.univ.erase F, Z v * G.inter Z (basisCycle v) ≤
        Z w * G.inter Z (basisCycle w) := by
      have := Finset.add_sum_erase (Finset.univ.erase F) (fun v ↦ Z v * G.inter Z (basisCycle v))
        (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
      have hnp : ∑ v ∈ (Finset.univ.erase F).erase w, Z v * G.inter Z (basisCycle v) ≤ 0 :=
        Finset.sum_nonpos fun v _ ↦ hterm_np v
      omega
    have := hterm_np w; omega
  have hF_eq : Z F * G.inter Z (basisCycle F) = -1 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun v ↦ Z v * G.inter Z (basisCycle v))
      (Finset.mem_univ F)
    have h2 : ∑ v ∈ Finset.univ.erase F, Z v * G.inter Z (basisCycle v) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ hrest_le w (Finset.mem_erase.mp hw).1
    omega
  have hZF_pos : 1 ≤ Z F := G.one_le_ellipticCycle_of_mem hconn hell hFB
  have hZF_inter : G.inter Z (basisCycle F) ≤ 0 := G.ellipticCycle_isAntiNefOn hconn hell i F hFB
  have hF_inter_eq : G.inter Z (basisCycle F) = -1 := by nlinarith
  refine ⟨F, ⟨hFB, hF_inter_eq⟩, fun w ⟨hwB, hw_inter⟩ ↦ ?_⟩
  by_contra hne
  have h0 := hrest_le w hne
  have hw_pos : 1 ≤ Z w := G.one_le_ellipticCycle_of_mem hconn hell hwB
  change G.inter Z (basisCycle w) = -1 at hw_inter
  rw [hw_inter] at h0; omega

/-- The unique component `F_i ∈ B_i` with `Z_i · E_{F_i} = -1` when `Z_i^2 = -1`. -/
noncomputable def ellipticMinusOneVertex (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ}
    (hi_sq : G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1) : ι :=
  (G.existsUnique_inter_ellipticCycle_basisCycle_eq_neg_one hconn hell hi_sq).choose

theorem ellipticMinusOneVertex_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ}
    (hi_sq : G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1) :
    G.ellipticMinusOneVertex hconn hell hi_sq =
      (G.existsUnique_inter_ellipticCycle_basisCycle_eq_neg_one hconn hell hi_sq).choose := rfl

/-- Defining properties of `G.ellipticMinusOneVertex`: membership in `B_i`, pairing `-1`,
multiplicity `1` in `Z_i`, and vanishing pairing `Z_i · E_v = 0` on `B_i \ {F_i}`. -/
theorem ellipticMinusOneVertex_spec {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ}
    (hi_sq : G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1) :
    let F := G.ellipticMinusOneVertex hconn hell hi_sq
    F ∈ G.ellipticSupport hconn hell i ∧
      G.inter (G.ellipticCycle hconn hell i) (basisCycle F) = -1 ∧
      G.ellipticCycle hconn hell i F = 1 ∧
      ∀ v ∈ G.ellipticSupport hconn hell i, v ≠ F →
        G.inter (G.ellipticCycle hconn hell i) (basisCycle v) = 0 := by
  let F := G.ellipticMinusOneVertex hconn hell hi_sq
  let B := G.ellipticSupport hconn hell i
  let Z := G.ellipticCycle hconn hell i
  have hspec := (G.existsUnique_inter_ellipticCycle_basisCycle_eq_neg_one hconn hell
    hi_sq).choose_spec
  have hFB : F ∈ B := hspec.1.1
  have hFinter : G.inter Z (basisCycle F) = -1 := hspec.1.2
  have hterm_np : ∀ v : ι, Z v * G.inter Z (basisCycle v) ≤ 0 :=
    G.mul_inter_ellipticCycle_basisCycle_nonpos hconn hell i
  have hsum : Z F * G.inter Z (basisCycle F) +
      ∑ v ∈ Finset.univ.erase F, Z v * G.inter Z (basisCycle v) = -1 := by
    rw [Finset.add_sum_erase Finset.univ (fun v ↦ Z v * G.inter Z (basisCycle v))
      (Finset.mem_univ F), ← G.inter_eq_sum_inter_basisCycle]
    exact hi_sq
  have hZF_pos : 1 ≤ Z F := G.one_le_ellipticCycle_of_mem hconn hell hFB
  have hrest_np : ∑ v ∈ Finset.univ.erase F, Z v * G.inter Z (basisCycle v) ≤ 0 :=
    Finset.sum_nonpos fun v _ ↦ hterm_np v
  have hZF1 : Z F = 1 := by rw [hFinter] at hsum; nlinarith
  have hrest0 : ∑ v ∈ Finset.univ.erase F, Z v * G.inter Z (basisCycle v) = 0 := by
    rw [hZF1, hFinter] at hsum; omega
  refine ⟨hFB, hFinter, hZF1, fun v hvB hvne ↦ ?_⟩
  have hv0 := (Finset.sum_eq_zero_iff_of_nonpos fun w _ ↦ hterm_np w).mp hrest0 v
    (Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩)
  have hZv_pos : 1 ≤ Z v := G.one_le_ellipticCycle_of_mem hconn hell hvB
  exact (mul_eq_zero.mp hv0).resolve_left (by omega)

/-- **One-step `(-2)`-chain descent**: if `i < m` and `Z_i^2 = -1`, then `F_i` is a smooth
rational `(-2)`-curve, `B_{i+1} = B_i.erase F_i`, `Z_i = Z_{i+1} + [F_i]`, `C_m · F_i = 0`, and
for every `v ∈ B_{i+1}`, `F_i · E_v = -(Z_{i+1} · E_v)`. -/
theorem ellipticMinusOne_step {G : ResolutionGraph ι} (hconn : G.IsConnected) (hmin : G.IsMinimal)
    (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i : ℕ}
    (hi : i < G.ellipticSeqLength hconn hell)
    (hi_sq : G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1) :
    let F := G.ellipticMinusOneVertex hconn hell hi_sq
    G.genus F = 0 ∧ G.interMatrix F F = -2 ∧
      G.ellipticSupport hconn hell (i + 1) = (G.ellipticSupport hconn hell i).erase F ∧
      G.ellipticCycle hconn hell i = G.ellipticCycle hconn hell (i + 1) + basisCycle F ∧
      G.inter (G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell))
        (basisCycle F) = 0 ∧
      ∀ v ∈ G.ellipticSupport hconn hell (i + 1),
        G.interMatrix F v = -G.inter (G.ellipticCycle hconn hell (i + 1)) (basisCycle v) := by
  let F := G.ellipticMinusOneVertex hconn hell hi_sq
  let B := G.ellipticSupport hconn hell i
  let B' := G.ellipticSupport hconn hell (i + 1)
  let Z := G.ellipticCycle hconn hell i
  let Z' := G.ellipticCycle hconn hell (i + 1)
  obtain ⟨hFB, hFinter, hZF1, hother0⟩ := G.ellipticMinusOneVertex_spec hconn hell hi_sq
  have hF_not_B' : F ∉ B' := fun hmem ↦ by
    have h0 : G.inter Z (basisCycle F) = 0 := G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn
      hmin hell hgor (Nat.lt_succ_self i) hmem
    have h1 : G.inter Z (basisCycle F) = -1 := hFinter
    omega
  have hF_not_Emin : F ∉ supportCycle (G.minimallyEllipticCycle hconn hell) := fun hmem ↦
    hF_not_B' ((G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell hgor
      (Nat.succ_le_of_lt hi)).1 hmem)
  have hgF : G.genus F = 0 :=
    G.genus_eq_zero_of_notMem_supportCycle_minimallyEllipticCycle hconn hell hF_not_Emin
  have hFF_le : G.interMatrix F F ≤ -2 := hmin F hgF
  let D := Z - basisCycle F
  have hZF1' : Z F = 1 := hZF1
  have hD_nn : 0 ≤ D := fun v ↦ by
    by_cases hvF : v = F
    · simp [D, hvF, hZF1']
    · simpa [D, hvF] using G.ellipticCycle_nonneg hconn hell i v
  have hD_supp : supportCycle D = B.erase F := by
    ext v; by_cases hvF : v = F
    · simp [D, hvF, hZF1']
    · simp only [D, mem_supportCycle, Pi.sub_apply, basisCycle_apply, hvF, ↓reduceIte, sub_zero,
        Finset.mem_erase, ne_eq, not_false_eq_true, true_and]
      rw [← mem_supportCycle, G.supportCycle_ellipticCycle hconn hell i]
  have hB'_sub_erase : B' ⊆ B.erase F :=
    Finset.subset_erase.mpr ⟨G.ellipticSupport_anti hconn hmin hell hgor (Nat.le_succ i), hF_not_B'⟩
  have hErase_ne : (B.erase F).Nonempty :=
    (G.ellipticSupport_nonempty hconn hmin hell hgor (Nat.succ_le_of_lt hi)).mono hB'_sub_erase
  have hD_pos : 0 < D := pos_iff_nonneg_and_supportCycle_nonempty.mpr ⟨hD_nn, hD_supp ▸ hErase_ne⟩
  have hZ_eq : Z = D + basisCycle F := (sub_add_cancel Z (basisCycle F)).symm
  have hFinter' : G.inter Z (basisCycle F) = -1 := hFinter
  have hDF_inter : G.inter D (basisCycle F) = -1 - G.interMatrix F F := by
    rw [G.inter_sub_left, hFinter', G.inter_basisCycle_basisCycle]
  have hce := G.cycleEuler_add_basisCycle D F
  have hZe0 : G.cycleEuler Z = 0 := G.cycleEuler_ellipticCycle hconn hmin hell hgor i
  rw [← hZ_eq, hZe0, hgF, hDF_inter] at hce
  have hD_ce_nn : 0 ≤ G.cycleEuler D := hell.cycleEuler_nonneg hconn hD_pos
  have hE_sub := (G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell
    hgor hi.le).1
  have hE_zero : G.inter Z (G.minimallyEllipticCycle hconn hell) = 0 :=
    (G.supportCycle_minimallyEllipticCycle_subset_zeroLocus_iff hconn hell hE_sub).mpr
      fun u hu ↦ G.mem_ellipticZeroLocus.mpr ⟨hE_sub hu,
        hother0 u (hE_sub hu) fun heq ↦ by subst heq; exact hF_not_Emin hu⟩
  have htail_F : G.inter (G.ellipticTailSum hconn hell (i + 1)) (basisCycle F) =
      G.interMatrix F F + 3 := by
    have hsplit := G.ellipticPartialSum_add_tailSum_succ hconn hell hi.le
    rw [G.ellipticPartialSum_last_eq_antiCanonicalCycle hconn hmin hell hgor] at hsplit
    have hpref : G.inter (G.ellipticPrefixSum hconn hell i) (basisCycle F) = 0 := by
      rw [ellipticPrefixSum_def, G.inter_sum_left]
      exact Finset.sum_eq_zero fun k hk ↦ G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn
        hmin hell hgor (Finset.mem_range.mp hk) hFB
    have hK0_eq : G.inter (G.antiCanonicalCycle hgor) (basisCycle F) =
        G.interMatrix F F + 2 := by
      rw [G.inter_antiCanonicalCycle_basisCycle, canonicalInter_basisCycle, hgF]; ring
    have hp_eq : G.ellipticPartialSum hconn hell i = G.ellipticPrefixSum hconn hell i + Z :=
      Finset.sum_range_succ _ i
    have hsum_inter :
        G.inter (G.ellipticPartialSum hconn hell i + G.ellipticTailSum hconn hell (i + 1))
          (basisCycle F) = G.inter (G.antiCanonicalCycle hgor) (basisCycle F) :=
      congrArg (fun C ↦ G.inter C (basisCycle F)) hsplit
    rw [hp_eq, G.inter_add_left, G.inter_add_left, hpref, hFinter', hK0_eq] at hsum_inter
    omega
  have htail_F_nn : 0 ≤ G.inter (G.ellipticTailSum hconn hell (i + 1)) (basisCycle F) := by
    refine G.inter_nonneg_of_nonneg_of_disjoint_support
      (G.ellipticTailSum_nonneg hconn hell (i + 1)) (basisCycle_nonneg F) ?_
    rw [G.supportCycle_ellipticTailSum hconn hmin hell hgor hi, supportCycle_basisCycle]
    exact Finset.disjoint_singleton_right.mpr hF_not_B'
  have hFF_eq : G.interMatrix F F = -2 := by
    by_contra hne
    have hFF3 : G.interMatrix F F = -3 := by omega
    have htail0 : G.inter (G.ellipticTailSum hconn hell (i + 1)) (basisCycle F) = 0 := by omega
    have h_zero_B' : ∀ v ∈ B', G.interMatrix v F = 0 := fun v hv ↦ by
      rw [G.inter_basisCycle_right] at htail0
      have hnn : ∀ w : ι, 0 ≤ G.ellipticTailSum hconn hell (i + 1) w * G.interMatrix w F :=
        fun w ↦ by
          by_cases hwF : w = F
          · have hw0 : G.ellipticTailSum hconn hell (i + 1) w = 0 := le_antisymm
              (not_lt.mp fun hp ↦ by
                subst hwF
                apply hF_not_B'
                change F ∈ G.ellipticSupport hconn hell (i + 1)
                rw [← G.supportCycle_ellipticTailSum hconn hmin hell hgor hi]
                exact mem_supportCycle.mpr hp)
              (G.ellipticTailSum_nonneg hconn hell (i + 1) w)
            simp [hw0]
          · exact mul_nonneg (G.ellipticTailSum_nonneg hconn hell (i + 1) w)
              (G.interMatrix_offDiag_nonneg w F hwF)
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnn w).mp htail0 v (Finset.mem_univ v)
      have hvpos : 0 < G.ellipticTailSum hconn hell (i + 1) v := by
        rw [← mem_supportCycle, G.supportCycle_ellipticTailSum hconn hmin hell hgor hi]; exact hv
      exact (mul_eq_zero.mp hv0).resolve_left hvpos.ne'
    obtain ⟨v₀, hv₀⟩ := G.ellipticSupport_nonempty hconn hmin hell hgor (Nat.succ_le_of_lt hi)
    have hBconn := (G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell
      hgor hi.le).2
    obtain ⟨w⟩ := hBconn ⟨v₀, G.ellipticSupport_anti hconn hmin hell hgor (Nat.le_succ i) hv₀⟩
      ⟨F, hFB⟩
    obtain ⟨s, t, hsB', htB', hadj⟩ :=
      exists_adj_across_walk (P := fun x : ↥(B : Set ι) ↦ x.1 ∈ B') w hv₀ hF_not_B'
    by_cases htF : t.1 = F
    · have := h_zero_B' s.1 hsB'; rw [← htF] at this; exact hadj.2.ne' this
    · have htZ0 : t.1 ∈ G.ellipticZeroLocus B :=
        G.mem_ellipticZeroLocus.mpr ⟨t.2, hother0 t.1 t.2 htF⟩
      have hspec := G.ellipticNextSupport_spec hconn hell hE_sub hE_zero
      rw [← G.ellipticSupport_succ_eq_next hconn hmin hell hgor hi] at hspec
      exact hadj.2.ne' (hspec.2.2.2 s.1 hsB' t.1 (Finset.mem_sdiff.mpr ⟨htZ0, htB'⟩))
  have hD_ce0 : G.cycleEuler D = 0 := by simp at hce; omega
  have hD_conn := G.isConnectedSubset_supportCycle_of_cycleEuler_eq_zero hconn hell hD_pos hD_ce0
  have hE_le_D := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hD_pos hD_ce0
  have herase_sub_Z0 : B.erase F ⊆ G.ellipticZeroLocus B := fun v hv ↦ by
    obtain ⟨hvne, hvB⟩ := Finset.mem_erase.mp hv
    exact G.mem_ellipticZeroLocus.mpr ⟨hvB, hother0 v hvB hvne⟩
  have hB'_eq_erase : B' = B.erase F := by
    refine Finset.Subset.antisymm hB'_sub_erase ?_
    have hE_zero' := (G.supportCycle_minimallyEllipticCycle_subset_zeroLocus_iff hconn hell
      hE_sub).mpr ((supportCycle_mono hE_le_D).trans (hD_supp ▸ herase_sub_Z0))
    have hspec := G.ellipticNextSupport_spec hconn hell hE_sub hE_zero'
    change B.erase F ⊆ G.ellipticSupport hconn hell (i + 1)
    rw [G.ellipticSupport_succ_eq_next hconn hmin hell hgor hi]
    exact hspec.2.2.1 (B.erase F) herase_sub_Z0 (hD_supp ▸ supportCycle_mono hE_le_D)
      (hD_supp ▸ hD_conn)
  have hD_ant : G.IsAntiNefOn B' D := fun v hv ↦ by
    rw [hB'_eq_erase] at hv; obtain ⟨hvne, hvB⟩ := Finset.mem_erase.mp hv
    have ho : G.inter Z (basisCycle v) = 0 := hother0 v hvB hvne
    rw [G.inter_sub_left, ho, G.inter_basisCycle_basisCycle, zero_sub]
    exact neg_nonpos.mpr (G.interMatrix_offDiag_nonneg F v hvne.symm)
  have hZ'_le_D : Z' ≤ D := G.ellipticCycle_le hconn hell hD_nn
    (by rw [hD_supp, ← hB'_eq_erase]) hD_ant
  have hZ'_sq : G.inter Z' Z' = -1 :=
    G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hi_sq (Nat.le_succ i) hi
  have hD_sq : G.inter D D = -1 := by
    change G.inter (Z - basisCycle F) (Z - basisCycle F) = -1
    rw [G.inter_sub_left, G.inter_sub_right, G.inter_sub_right, G.inter_symm (basisCycle F) Z,
      show G.inter Z Z = -1 from hi_sq, hFinter', G.inter_basisCycle_basisCycle, hFF_eq]; ring
  let R := D - Z'
  have hR_nn : 0 ≤ R := fun v ↦ sub_nonneg.mpr (hZ'_le_D v)
  have hR_supp : supportCycle R ⊆ B' :=
    (supportCycle_mono fun v ↦
      sub_le_self (D v) (G.ellipticCycle_nonneg hconn hell (i + 1) v)).trans
      (by rw [hD_supp, hB'_eq_erase])
  have hZ'R : G.inter Z' R ≤ 0 :=
    (G.ellipticCycle_isAntiNefOn hconn hell (i + 1)).inter_nonpos_of_support hR_nn hR_supp
  have hD_exp : G.inter D D = G.inter Z' Z' + 2 * G.inter Z' R + G.inter R R := by
    have hDZ'R : D = Z' + R := (add_sub_cancel Z' D).symm
    conv_lhs => rw [hDZ'R]
    rw [G.inter_add_left, G.inter_add_right, G.inter_add_right, G.inter_symm R Z']; ring
  have hR0 : R = 0 := (G.inter_self_eq_zero_iff R).mp
    (le_antisymm (G.inter_self_nonpos R) (by omega))
  have hZ_step : Z = Z' + basisCycle F := (sub_eq_zero.mp hR0) ▸ hZ_eq
  have hCm_F : G.inter (G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell))
      (basisCycle F) = 0 := by
    rw [G.ellipticPartialSum_last_eq_antiCanonicalCycle hconn hmin hell hgor,
      G.inter_antiCanonicalCycle_basisCycle, canonicalInter_basisCycle, hgF, hFF_eq]; ring
  refine ⟨hgF, hFF_eq, hB'_eq_erase, hZ_step, hCm_F, fun v hv ↦ ?_⟩
  have hv' : v ∈ B.erase F := hB'_eq_erase ▸ hv
  obtain ⟨hvne, hvB⟩ := Finset.mem_erase.mp hv'
  have h0 : G.inter Z (basisCycle v) = 0 := hother0 v hvB hvne
  rw [hZ_step, G.inter_add_left, G.inter_basisCycle_basisCycle] at h0
  change G.interMatrix F v = -G.inter Z' (basisCycle v); omega

/-- **Chain decomposition of `Z_i - Z_m`**: if `j ≤ i ≤ m` and `Z_j^2 = -1`, then
`Z_i - Z_m = ∑_{k=i}^{m-1} [F_k]`. -/
theorem ellipticCycle_sub_last_eq_sum_basisCycle {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {j : ℕ}
    (hj_sq : G.inter (G.ellipticCycle hconn hell j) (G.ellipticCycle hconn hell j) = -1)
    {i : ℕ} (hji : j ≤ i) (hi : i ≤ G.ellipticSeqLength hconn hell) :
    G.ellipticCycle hconn hell i - G.ellipticCycle hconn hell (G.ellipticSeqLength hconn hell) =
      ∑ k ∈ (Finset.Ico i (G.ellipticSeqLength hconn hell)).attach,
        basisCycle (G.ellipticMinusOneVertex hconn hell
          (G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hj_sq
            (hji.trans (Finset.mem_Ico.mp k.2).1) (Finset.mem_Ico.mp k.2).2.le)) := by
  let m := G.ellipticSeqLength hconn hell
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hi
  induction r generalizing i with
  | zero =>
    have him : i = G.ellipticSeqLength hconn hell := by omega
    subst him; rw [sub_self]; symm
    exact Finset.sum_eq_zero fun k _ ↦ absurd (Finset.mem_Ico.mp k.2) (by omega)
  | succ r ih =>
    have hlt : i < m := by omega
    have hi_sq := G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hj_sq hji hi
    have hstep := (G.ellipticMinusOne_step hconn hmin hell hgor hlt hi_sq).2.2.2.1
    have hrec := ih (i := i + 1) (by omega) (by omega) (by omega)
    have hsub : G.ellipticCycle hconn hell i - G.ellipticCycle hconn hell m =
        basisCycle (G.ellipticMinusOneVertex hconn hell hi_sq) +
          (G.ellipticCycle hconn hell (i + 1) - G.ellipticCycle hconn hell m) := by
      rw [hstep]; ext v; simp; ring
    change G.ellipticCycle hconn hell i - G.ellipticCycle hconn hell m = _
    rw [hsub, hrec]
    exact (sum_attach_Ico_eq_add hlt (fun k hk ↦
      basisCycle (G.ellipticMinusOneVertex hconn hell
        (G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hj_sq
          (hji.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)))).symm

/-- **Successive chain adjacency**: for `i + 1 < m` and `Z_i^2 = -1`, one has `F_i · F_{i+1} = 1`
and `F_i · E_v = 0` for all `v ∈ B_{i+2}`. -/
theorem ellipticMinusOne_chain_adj {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i : ℕ}
    (hi : i + 1 < G.ellipticSeqLength hconn hell)
    (hi_sq : G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) = -1) :
    let hi1_sq := G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hi_sq
      (Nat.le_succ i) hi.le
    let F₀ := G.ellipticMinusOneVertex hconn hell hi_sq
    let F₁ := G.ellipticMinusOneVertex hconn hell hi1_sq
    G.interMatrix F₀ F₁ = 1 ∧
      ∀ v ∈ G.ellipticSupport hconn hell (i + 2), G.interMatrix F₀ v = 0 := by
  have hi1_sq := G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hi_sq
    (Nat.le_succ i) hi.le
  have hstep := G.ellipticMinusOne_step hconn hmin hell hgor (Nat.lt_of_succ_lt hi) hi_sq
  have hspec1 := G.ellipticMinusOneVertex_spec hconn hell hi1_sq
  refine ⟨by rw [hstep.2.2.2.2.2 _ hspec1.1, hspec1.2.1]; rfl, fun v hv ↦ ?_⟩
  rw [hstep.2.2.2.2.2 v (G.ellipticSupport_anti hconn hmin hell hgor (Nat.le_succ _) hv),
    G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn hmin hell hgor (Nat.lt_succ_self _) hv,
    neg_zero]

/-- **Uniqueness of the external attaching component**: if `0 < j ≤ m` and `Z_j^2 = -1`, there
exists a unique component `F̃ ∉ B_j` meeting `B_j` (`0 < [F̃] · R_{B_j}`). -/
theorem existsUnique_adj_ellipticSupport_of_pos {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {j : ℕ}
    (hj0 : 0 < j) (hjm : j ≤ G.ellipticSeqLength hconn hell)
    (hj_sq : G.inter (G.ellipticCycle hconn hell j) (G.ellipticCycle hconn hell j) = -1) :
    ∃! Ftilde : ι, Ftilde ∉ G.ellipticSupport hconn hell j ∧
      0 < G.inter (basisCycle Ftilde) (reducedCycle (G.ellipticSupport hconn hell j)) := by
  let B := G.ellipticSupport hconn hell j
  let Z := G.ellipticCycle hconn hell j
  have hZpos : 0 < Z := G.ellipticCycle_pos hconn hmin hell hgor hjm
  have hZe0 : G.cycleEuler Z = 0 := G.cycleEuler_ellipticCycle hconn hmin hell hgor j
  have hB_ssub : B ⊂ Finset.univ := by
    rw [← G.ellipticSupport_zero hconn hell]
    exact G.ellipticSupport_ssubset_of_lt hconn hmin hell hgor hj0 hjm
  have hex : ∃ u : ι, u ∉ B ∧ 0 < G.inter Z (basisCycle u) := by
    obtain ⟨v₀, hv₀⟩ := G.ellipticSupport_nonempty hconn hmin hell hgor hjm
    obtain ⟨w₀, hw₀⟩ : ∃ w : ι, w ∉ B := by
      by_contra hall; push Not at hall
      exact hB_ssub.ne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨walk⟩ := hconn.preconnected v₀ w₀
    obtain ⟨s, t, hsB, htB, hadj⟩ := exists_adj_across_walk (P := (· ∈ B)) walk hv₀ hw₀
    refine ⟨t, htB, (G.inter_ellipticCycle_basisCycle_pos_iff hconn hell htB).mp ?_⟩
    rw [G.inter_basisCycle_reducedCycle_eq_sum]
    exact lt_of_lt_of_le hadj.symm.2 (Finset.single_le_sum
      (fun v hv ↦ G.interMatrix_offDiag_nonneg t v fun h ↦ htB (h ▸ hv)) hsB)
  have hu_props : ∀ u : ι, u ∉ B → 0 < G.inter Z (basisCycle u) →
      G.genus u = 0 ∧ G.inter Z (basisCycle u) = 1 ∧ G.cycleEuler (Z + basisCycle u) = 0 := by
    intro u hu hpos
    have hgu : G.genus u = 0 :=
      G.genus_eq_zero_of_notMem_supportCycle_minimallyEllipticCycle hconn hell fun hmem ↦
        hu ((G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell hgor
          hjm).1 hmem)
    have hce := G.cycleEuler_add_basisCycle Z u
    rw [hZe0, hgu] at hce
    have hnn := hell.cycleEuler_nonneg hconn
      (lt_of_lt_of_le hZpos (le_add_of_nonneg_right (basisCycle_nonneg u)))
    exact ⟨hgu, by omega, by omega⟩
  obtain ⟨u₀, hu₀B, hu₀_pos⟩ := hex
  refine ⟨u₀, ⟨hu₀B, (G.inter_ellipticCycle_basisCycle_pos_iff hconn hell hu₀B).mpr hu₀_pos⟩,
    fun u ⟨huB, hu_red⟩ ↦ ?_⟩
  by_contra hne
  have hu_pos : 0 < G.inter Z (basisCycle u) :=
    (G.inter_ellipticCycle_basisCycle_pos_iff hconn hell huB).mp hu_red
  obtain ⟨_, hZu₀, hce_u₀⟩ := hu_props u₀ hu₀B hu₀_pos
  obtain ⟨hgu, hZu, _⟩ := hu_props u huB hu_pos
  let W := Z + basisCycle u₀ + basisCycle u
  have hW_pos : 0 < W := lt_of_lt_of_le hZpos (by
    dsimp only [W]; rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (basisCycle_nonneg u₀) (basisCycle_nonneg u)))
  have hW_ce_eq : G.cycleEuler W = -G.interMatrix u₀ u := by
    have h1 := G.cycleEuler_add_basisCycle (Z + basisCycle u₀) u
    rw [hce_u₀, hgu, G.inter_add_left, hZu, G.inter_basisCycle_basisCycle] at h1
    change G.cycleEuler W = _ at h1; omega
  have hW_ce_nn := hell.cycleEuler_nonneg hconn hW_pos
  have hu₀u_nn := G.interMatrix_offDiag_nonneg u₀ u (Ne.symm hne)
  have hW_ce0 : G.cycleEuler W = 0 := by omega
  have hWZ : G.inter W Z = 1 := by
    dsimp only [W]
    rw [G.inter_add_left, G.inter_add_left, show G.inter Z Z = -1 from hj_sq,
      G.inter_symm (basisCycle u₀) Z, hZu₀, G.inter_symm (basisCycle u) Z, hZu]; ring
  have hWZ_ce := G.cycleEuler_add W Z
  rw [hW_ce0, hZe0, hWZ] at hWZ_ce
  have hWZ_nn :=
    hell.cycleEuler_nonneg hconn (lt_of_lt_of_le hW_pos (le_add_of_nonneg_right hZpos.le))
  omega

/-- **Sharp predecessor self-intersection characterization**: for the unique `F̃ ∉ B_j` meeting
`B_j` (when `0 < j ≤ m` and `Z_j^2 = -1`), one has `G.genus F̃ = 0`, `Z_j · [F̃] = 1`,
`F̃ ∈ B_{j-1}`, and `Z_{j-1}^2 = -1 ↔ F̃^2 = -2 ∧ F̃ · E_{F_j} = 1`. -/
theorem inter_prev_eq_neg_one_iff_interMatrix_eq_neg_two_and_adj_minusOneVertex
    {G : ResolutionGraph ι} (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {j : ℕ} (hj0 : 0 < j)
    (hjm : j ≤ G.ellipticSeqLength hconn hell)
    (hj_sq : G.inter (G.ellipticCycle hconn hell j) (G.ellipticCycle hconn hell j) = -1)
    {Ftilde : ι} (hFt_not : Ftilde ∉ G.ellipticSupport hconn hell j)
    (hFt_adj : 0 < G.inter (basisCycle Ftilde) (reducedCycle (G.ellipticSupport hconn hell j))) :
    G.genus Ftilde = 0 ∧
      G.inter (G.ellipticCycle hconn hell j) (basisCycle Ftilde) = 1 ∧
      Ftilde ∈ G.ellipticSupport hconn hell (j - 1) ∧
      (G.inter (G.ellipticCycle hconn hell (j - 1)) (G.ellipticCycle hconn hell (j - 1)) = -1 ↔
        G.interMatrix Ftilde Ftilde = -2 ∧
          G.interMatrix Ftilde (G.ellipticMinusOneVertex hconn hell hj_sq) = 1) := by
  let B := G.ellipticSupport hconn hell j
  let Z := G.ellipticCycle hconn hell j
  let Bprev := G.ellipticSupport hconn hell (j - 1)
  let Zprev := G.ellipticCycle hconn hell (j - 1)
  let Fj := G.ellipticMinusOneVertex hconn hell hj_sq
  have hZpos : 0 < Z := G.ellipticCycle_pos hconn hmin hell hgor hjm
  have hZe0 : G.cycleEuler Z = 0 := G.cycleEuler_ellipticCycle hconn hmin hell hgor j
  have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj0
  have hprev_lt : j - 1 < G.ellipticSeqLength hconn hell := by omega
  obtain ⟨hFjB, hFj_inter, hZFj1, hother0⟩ := G.ellipticMinusOneVertex_spec hconn hell hj_sq
  have huniq := G.existsUnique_adj_ellipticSupport_of_pos hconn hmin hell hgor hj0 hjm hj_sq
  have hZ_Ft_pos : 0 < G.inter Z (basisCycle Ftilde) :=
    (G.inter_ellipticCycle_basisCycle_pos_iff hconn hell hFt_not).mp hFt_adj
  have hgFt : G.genus Ftilde = 0 :=
    G.genus_eq_zero_of_notMem_supportCycle_minimallyEllipticCycle hconn hell fun hmem ↦
      hFt_not ((G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell hgor
        hjm).1 hmem)
  have hZ_Ft1 : G.inter Z (basisCycle Ftilde) = 1 := by
    have hce := G.cycleEuler_add_basisCycle Z Ftilde
    rw [hZe0, hgFt] at hce
    have hnn := hell.cycleEuler_nonneg hconn
      (lt_of_lt_of_le hZpos (le_add_of_nonneg_right (basisCycle_nonneg Ftilde)))
    omega
  have hFt_in_Bprev : Ftilde ∈ Bprev := by
    have hB_ssub : B ⊂ Bprev :=
      G.ellipticSupport_ssubset_of_lt hconn hmin hell hgor (i := j - 1) (by omega) hjm
    obtain ⟨v₀, hv₀⟩ := G.ellipticSupport_nonempty hconn hmin hell hgor hjm
    obtain ⟨w₀, hw₀P, hw₀B⟩ : ∃ w ∈ Bprev, w ∉ B := by
      by_contra hall; push Not at hall
      exact hB_ssub.ne (Finset.Subset.antisymm hB_ssub.subset hall)
    obtain ⟨_, hPconn⟩ := G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin
      hell hgor hprev_lt.le
    obtain ⟨walk⟩ := hPconn ⟨v₀, hB_ssub.subset hv₀⟩ ⟨w₀, hw₀P⟩
    obtain ⟨s, t, hsB, htB, hadj⟩ :=
      exists_adj_across_walk (P := fun x : ↥(Bprev : Set ι) ↦ x.1 ∈ B) walk hv₀ hw₀B
    have hteq : t.1 = Ftilde := by
      by_contra hne
      have h0 := G.interMatrix_eq_zero_of_unique_adj hFt_not hFt_adj huniq htB hne hsB
      rw [G.interMatrix_isSymm.apply s.1 t.1] at h0
      exact hadj.2.ne' h0
    exact hteq ▸ t.2
  refine ⟨hgFt, hZ_Ft1, hFt_in_Bprev, ⟨fun hprev_sq ↦ ?_, fun ⟨hFt_neg2, hFt_Fj1⟩ ↦ ?_⟩⟩
  · have hstep := G.ellipticMinusOne_step hconn hmin hell hgor hprev_lt hprev_sq
    rw [hj_sub] at hstep
    let Fprev := G.ellipticMinusOneVertex hconn hell hprev_sq
    have hFp_notB : Fprev ∉ B := by
      have hBeq : B = Bprev.erase Fprev := hstep.2.2.1
      rw [hBeq]; exact Finset.notMem_erase Fprev Bprev
    have hFp_Fj1 : G.interMatrix Fprev Fj = 1 := by
      rw [hstep.2.2.2.2.2 Fj hFjB, hFj_inter]; rfl
    have hFp_adj : 0 < G.inter (basisCycle Fprev) (reducedCycle B) := by
      rw [G.inter_basisCycle_reducedCycle_eq_sum]
      exact lt_of_lt_of_le (by omega : 0 < G.interMatrix Fprev Fj) (Finset.single_le_sum
        (fun w hw ↦ G.interMatrix_offDiag_nonneg Fprev w fun h ↦ hFp_notB (h ▸ hw)) hFjB)
    have hFeq : Ftilde = Fprev := huniq.unique ⟨hFt_not, hFt_adj⟩ ⟨hFp_notB, hFp_adj⟩
    exact ⟨hFeq ▸ hstep.2.1, hFeq ▸ hFp_Fj1⟩
  · have hFt_other0 : ∀ v ∈ B, v ≠ Fj → G.interMatrix Ftilde v = 0 := by
      have hsumZ : ∑ w ∈ B, Z w * G.interMatrix Ftilde w = 1 := by
        rw [← G.inter_ellipticCycle_basisCycle_eq_sum hconn hell j Ftilde]; exact hZ_Ft1
      have hnn : ∀ w ∈ B, 0 ≤ Z w * G.interMatrix Ftilde w := fun w hw ↦
        mul_nonneg (G.ellipticCycle_nonneg hconn hell j w)
          (G.interMatrix_offDiag_nonneg Ftilde w fun h ↦ hFt_not (h ▸ hw))
      have hrest0 : ∑ w ∈ B.erase Fj, Z w * G.interMatrix Ftilde w = 0 := by
        have hadd := Finset.add_sum_erase B (a := Fj) (fun w ↦ Z w * G.interMatrix Ftilde w) hFjB
        have hZFj1' : Z Fj = 1 := hZFj1
        rw [hZFj1', hFt_Fj1, hsumZ] at hadd; omega
      intro v hvB hvne
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
        hnn w (Finset.mem_erase.mp hw).2).mp hrest0 v (Finset.mem_erase.mpr ⟨hvne, hvB⟩)
      have hZv : 1 ≤ Z v := G.one_le_ellipticCycle_of_mem hconn hell hvB
      exact (mul_eq_zero.mp h0).resolve_left (by omega)
    let W := Z + basisCycle Ftilde
    have hW_pos : 0 < W := lt_of_lt_of_le hZpos (le_add_of_nonneg_right (basisCycle_nonneg Ftilde))
    have hW_supp : supportCycle W = insert Ftilde B := by
      ext v; by_cases hvFt : v = Ftilde
      · have hZ0 : Z Ftilde = 0 := G.ellipticCycle_eq_zero_of_notMem hconn hell hFt_not
        simp [W, hvFt, hZ0]
      · simp only [W, mem_supportCycle, Pi.add_apply, basisCycle_apply, hvFt, ↓reduceIte, add_zero,
          Finset.mem_insert, false_or]
        rw [← mem_supportCycle, G.supportCycle_ellipticCycle hconn hell j]
    have hW_sq : G.inter W W = -1 := by
      dsimp only [W]
      rw [G.inter_add_left, G.inter_add_right, G.inter_add_right,
        G.inter_symm (basisCycle Ftilde) Z, show G.inter Z Z = -1 from hj_sq, hZ_Ft1,
        G.inter_basisCycle_basisCycle, hFt_neg2]; ring
    have hW_zero_B : ∀ v ∈ B, G.inter W (basisCycle v) = 0 := fun v hvB ↦ by
      dsimp only [W]; rw [G.inter_add_left, G.inter_basisCycle_basisCycle]
      by_cases hvFj : v = Fj
      · have hFji : G.inter Z (basisCycle Fj) = -1 := hFj_inter
        rw [hvFj, hFji, hFt_Fj1]; ring
      · have ho : G.inter Z (basisCycle v) = 0 := hother0 v hvB hvFj
        rw [ho, hFt_other0 v hvB hvFj]; ring
    have hW_Ft : G.inter W (basisCycle Ftilde) = -1 := by
      dsimp only [W]; rw [G.inter_add_left, hZ_Ft1, G.inter_basisCycle_basisCycle, hFt_neg2]; ring
    have hW_le_Zprev : W ≤ Zprev := fun v ↦ by
      by_cases hvFt : v = Ftilde
      · have hZ0 : Z Ftilde = 0 := G.ellipticCycle_eq_zero_of_notMem hconn hell hFt_not
        have h1 : 1 ≤ Zprev Ftilde := G.one_le_ellipticCycle_of_mem hconn hell hFt_in_Bprev
        simp [W, hvFt, hZ0, h1]
      · simpa [W, hvFt] using G.ellipticCycle_anti hconn hmin hell hgor (Nat.sub_le j 1) v
    have hCtail_next_Ft :
        G.inter (G.ellipticTailSum hconn hell (j + 1)) (basisCycle Ftilde) = 0 := by
      by_cases hjlt : j < G.ellipticSeqLength hconn hell
      · rw [G.inter_basisCycle_right]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v ∈ G.ellipticSupport hconn hell (j + 1)
        · have hvB : v ∈ B := G.ellipticSupport_anti hconn hmin hell hgor (Nat.le_succ j) hv
          have hvne : v ≠ Fj := fun heq ↦ by
            have h0 : G.inter Z (basisCycle Fj) = 0 :=
              G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn hmin hell hgor
                (Nat.lt_succ_self j) (heq ▸ hv)
            have h1 : G.inter Z (basisCycle Fj) = -1 := hFj_inter
            omega
          rw [G.interMatrix_isSymm.apply Ftilde v, hFt_other0 v hvB hvne, mul_zero]
        · have hv0 : G.ellipticTailSum hconn hell (j + 1) v = 0 := le_antisymm
            (not_lt.mp fun hp ↦ hv ((G.supportCycle_ellipticTailSum hconn hmin hell hgor hjlt) ▸
              mem_supportCycle.mpr hp))
            (G.ellipticTailSum_nonneg hconn hell (j + 1) v)
          rw [hv0, zero_mul]
      · rw [G.ellipticTailSum_of_gt hconn hell (by omega), G.inter_zero_left]
    have hZprev_Ft : G.inter Zprev (basisCycle Ftilde) = -1 := by
      have h1 := G.inter_ellipticTailSum_basisCycle_eq_neg_canonicalInter hconn hmin hell hgor
        hprev_lt.le hFt_in_Bprev
      rw [G.ellipticTailSum_eq_add_succ hconn hell hprev_lt.le, hj_sub,
        G.ellipticTailSum_eq_add_succ hconn hell hjm, G.inter_add_left, G.inter_add_left,
        canonicalInter_basisCycle, hgFt, hFt_neg2] at h1
      change G.inter Zprev (basisCycle Ftilde) + (G.inter Z (basisCycle Ftilde) +
        G.inter (G.ellipticTailSum hconn hell (j + 1)) (basisCycle Ftilde)) = -(- -2 + 2 * ↑0 - 2)
        at h1
      rw [hZ_Ft1, hCtail_next_Ft] at h1; omega
    let R := Zprev - W
    have hR_nn : 0 ≤ R := fun v ↦ sub_nonneg.mpr (hW_le_Zprev v)
    have hR_supp : supportCycle R ⊆ Bprev :=
      (supportCycle_mono (fun v ↦ sub_le_self (Zprev v) (hW_pos.le v))).trans
        (G.supportCycle_ellipticCycle hconn hell (j - 1)).subset
    have hR_ant : G.IsAntiNefOn Bprev R := fun v hv ↦ by
      change G.inter (Zprev - W) (basisCycle v) ≤ 0
      rw [G.inter_sub_left]
      by_cases hvB : v ∈ B
      · have h0 : G.inter Zprev (basisCycle v) = 0 :=
          G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn hmin hell hgor (by omega) hvB
        rw [h0, hW_zero_B v hvB, sub_self]
      · by_cases hvFt : v = Ftilde
        · rw [hvFt, hZprev_Ft, hW_Ft, sub_self]
        · have hvW : v ∉ supportCycle W := by rw [hW_supp]; simp [hvB, hvFt]
          have hdisj : Disjoint (supportCycle W) (supportCycle (basisCycle v)) := by
            rw [supportCycle_basisCycle]; exact Finset.disjoint_singleton_right.mpr hvW
          have hWv := G.inter_nonneg_of_nonneg_of_disjoint_support hW_pos.le (basisCycle_nonneg v)
            hdisj
          have hZp : G.inter Zprev (basisCycle v) ≤ 0 :=
            G.ellipticCycle_isAntiNefOn hconn hell (j - 1) v hv
          omega
    have hR0 : R = 0 := by
      by_contra hne
      have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hne)
      obtain ⟨_, hPconn⟩ := G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin
        hell hgor hprev_lt.le
      have hle : Zprev ≤ R := G.ellipticCycle_le_of_isConnectedSubset hconn hell hPconn
        hR_pos hR_supp hR_ant
      have hWF : 1 ≤ W Ftilde := by
        have hZnn : 0 ≤ Z Ftilde := G.ellipticCycle_nonneg hconn hell j Ftilde
        dsimp only [W, Pi.add_apply]; simp only [basisCycle_apply, ↓reduceIte]; omega
      have hleF := hle Ftilde
      dsimp only [R, Pi.sub_apply] at hleF; omega
    have hZprev_eq_W : Zprev = W := sub_eq_zero.mp hR0
    change G.inter Zprev Zprev = -1
    rw [hZprev_eq_W, hW_sq]

/-- **Support disjointness of `D - n • Z_{j-1}`**: if `0 < j ≤ m`, `Z_{j-1}^2 = -1`, `D · E_v = 0`
for all `v ∈ B_j`, and `n = D F_{j-1}`, then `D - n • Z_{j-1}` vanishes on `B_{j-1}`. -/
theorem supportCycle_sub_smul_ellipticCycle_disjoint {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {j : ℕ} (hj0 : 0 < j)
    (hjm : j ≤ G.ellipticSeqLength hconn hell)
    (hj_sq : G.inter (G.ellipticCycle hconn hell (j - 1))
      (G.ellipticCycle hconn hell (j - 1)) = -1)
    {D : ι → ℤ} (hD_zero : ∀ v ∈ G.ellipticSupport hconn hell j, G.inter D (basisCycle v) = 0) :
    ∀ v ∈ G.ellipticSupport hconn hell (j - 1),
      (D - (D (G.ellipticMinusOneVertex hconn hell hj_sq)) •
        G.ellipticCycle hconn hell (j - 1)) v = 0 := by
  let F := G.ellipticMinusOneVertex hconn hell hj_sq
  let B := G.ellipticSupport hconn hell j
  let Bprev := G.ellipticSupport hconn hell (j - 1)
  let Z := G.ellipticCycle hconn hell j
  let Zprev := G.ellipticCycle hconn hell (j - 1)
  have hprev_lt : j - 1 < G.ellipticSeqLength hconn hell := by omega
  have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj0
  have hstep := G.ellipticMinusOne_step hconn hmin hell hgor hprev_lt hj_sq
  rw [hj_sub] at hstep
  obtain ⟨_, hFF, hB_eq, hZprev_eq, _, _⟩ := hstep
  have hZF1 : Zprev F = 1 := (G.ellipticMinusOneVertex_spec hconn hell hj_sq).2.2.1
  have hj_sq' : G.inter Z Z = -1 :=
    G.inter_ellipticCycle_self_eq_neg_one_of_le hconn hmin hell hgor hj_sq (Nat.sub_le j 1) hjm
  have hF_not_B : F ∉ B := by
    have hBeq : B = Bprev.erase F := hB_eq
    rw [hBeq]; exact Finset.notMem_erase F Bprev
  have hF_adj_B : 0 < G.inter (basisCycle F) (reducedCycle B) := by
    refine (G.inter_ellipticCycle_basisCycle_pos_iff hconn hell hF_not_B).mpr ?_
    have h1 : G.inter Zprev (basisCycle F) = -1 :=
      (G.ellipticMinusOneVertex_spec hconn hell hj_sq).2.1
    have hZeq : Zprev = Z + basisCycle F := hZprev_eq
    rw [hZeq, G.inter_add_left, G.inter_basisCycle_basisCycle, hFF] at h1
    change 0 < G.inter Z (basisCycle F); omega
  have huniq := G.existsUnique_adj_ellipticSupport_of_pos hconn hmin hell hgor hj0 hjm hj_sq'
  let n := D F
  let R : ↥B → ℤ := fun b ↦ (D - n • Zprev) b.1
  have hR_zero : ∀ b : ↥B, (G.restrict B).inter R (basisCycle b) = 0 := fun b ↦ by
    have hsub : G.inter (D - n • Zprev) (basisCycle b.1) = 0 := by
      rw [G.inter_sub_left, G.inter_smul_left, hD_zero b.1 b.2,
        G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn hmin hell hgor (by omega) b.2]
      ring
    rw [← hsub, ← G.inter_liftCycle_basisCycle R b, G.inter_basisCycle_right,
      G.inter_basisCycle_right]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huB : u ∈ B
    · simp [R, huB]
    · by_cases huF : u = F
      · simp [huF, hF_not_B, n, hZF1]
      · simp [huB, G.interMatrix_eq_zero_of_unique_adj hF_not_B hF_adj_B huniq huB huF b.2]
  intro v hv
  by_cases hvF : v = F
  · change (D - n • Zprev) v = 0; rw [hvF]; simp [n, hZF1]
  · have hvB : v ∈ B := by
      have hBeq : B = Bprev.erase F := hB_eq
      rw [hBeq]; exact Finset.mem_erase.mpr ⟨hvF, hv⟩
    exact congrFun ((G.restrict B).eq_zero_of_forall_inter_basisCycle_eq_zero hR_zero) ⟨v, hvB⟩

end EllipticMinusOneChain

/-! ### Concrete families and sharpness witnesses -/

section ConcreteWitnesses

private lemma sum_erase_adj_fin {M : Type*} [AddCommGroup M] (m : ℕ) (f : Fin (m + 1) → M)
    (i : Fin (m + 1)) :
    (∑ j ∈ Finset.univ.erase i,
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then f j else 0) =
      (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val < m then f ⟨i.val + 1, by omega⟩ else 0) := by
  have h1 : ∀ j ∈ Finset.univ.erase i,
      (if i.val + 1 = j.val ∨ j.val + 1 = i.val then f j else 0) =
        (if j.val + 1 = i.val then f j else 0) + (if i.val + 1 = j.val then f j else 0) := by
    intro j _
    by_cases hlt : j.val + 1 = i.val
    · have hnot : i.val + 1 ≠ j.val := by omega
      simp [hlt, hnot]
    · by_cases hgt : i.val + 1 = j.val <;> simp [hlt, hgt]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hL : (∑ j ∈ Finset.univ.erase i, if j.val + 1 = i.val then f j else 0) =
      if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
    split_ifs with hp
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp [show i.val - 1 + 1 = i.val by omega]
      · intro b _ hne
        by_cases hb : b.val + 1 = i.val
        · exfalso; exact hne (Fin.ext (by simp; omega))
        · simp [hb]
      · intro hnot; exfalso
        exact hnot (Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hb : b.val + 1 ≠ i.val := by omega
      simp [hb]
  have hR : (∑ j ∈ Finset.univ.erase i, if i.val + 1 = j.val then f j else 0) =
      if h : i.val < m then f ⟨i.val + 1, by omega⟩ else 0 := by
    split_ifs with hlt
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp
      · intro b _ hne
        by_cases hb : i.val + 1 = b.val
        · exfalso; exact hne (Fin.ext (by simp; omega))
        · simp [hb]
      · intro hnot; exfalso
        exact hnot (Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hb : i.val + 1 ≠ b.val := by have := b.isLt; omega
      simp [hb]
  rw [hL, hR]

/-- The `(-2)`-chain resolution graph of length `m + 1` on `Fin (m + 1)` with `g(E_m) = 1`,
`E_m^2 = -1`, and `g(E_i) = 0`, `E_i^2 = -2` for `i < m` (`E_i · E_{i+1} = 1`). -/
def ellipticChainGraph (m : ℕ) : ResolutionGraph (Fin (m + 1)) where
  interMatrix := Matrix.of fun i j ↦
    if i = j then if i.val = m then (-1 : ℤ) else -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  genus i := if i.val = m then 1 else 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.of_apply, hij, Ne.symm hij, or_comm]
  interMatrix_diag_neg i := by simp only [Matrix.of_apply, ↓reduceIte]; split_ifs <;> omega
  interMatrix_offDiag_nonneg i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> omega
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.of_apply, hij, Ne.symm hij, or_comm]), fun x hx ↦ ?_⟩
    have hrow : ∀ i : Fin (m + 1),
        (-(Matrix.of fun a b : Fin (m + 1) ↦
          if a = b then if a.val = m then (-1 : ℤ) else -2
          else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0).map
            (Int.cast : ℤ → ℚ) *ᵥ x) i =
        (if i.val = m then (1 : ℚ) else 2) * x i -
        (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) -
        (if h : i.val < m then x ⟨i.val + 1, by omega⟩ else 0) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : -(↑(if i = i then if i.val = m then (-1 : ℤ) else -2
            else if i.val + 1 = i.val ∨ i.val + 1 = i.val then 1 else 0) : ℚ) * x i =
          (if i.val = m then (1 : ℚ) else 2) * x i := by
        simp only [↓reduceIte]; split_ifs <;> ring
      have hoff : ∑ j ∈ Finset.univ.erase i,
          -(↑(if i = j then if i.val = m then (-1 : ℤ) else -2
            else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) : ℚ) * x j =
          (if h : 0 < i.val then -x ⟨i.val - 1, by omega⟩ else 0) +
          (if h : i.val < m then -x ⟨i.val + 1, by omega⟩ else 0) := by
        rw [← sum_erase_adj_fin m (fun j ↦ -x j) i]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [hij, ↓reduceIte]; split_ifs <;> simp
      rw [hdiag, hoff]; split_ifs <;> ring
    have hq : star x ⬝ᵥ (-(Matrix.of fun a b : Fin (m + 1) ↦
        if a = b then if a.val = m then (-1 : ℤ) else -2
        else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0).map
          (Int.cast : ℤ → ℚ)) *ᵥ x =
        x 0 ^ 2 + ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 := by
      simp only [star_trivial, dotProduct]
      rw [Finset.sum_congr rfl fun i _ ↦ congrArg (x i * ·) (hrow i)]
      have hterm : ∀ i : Fin (m + 1),
          x i * ((if i.val = m then (1 : ℚ) else 2) * x i -
            (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) -
            (if h : i.val < m then x ⟨i.val + 1, by omega⟩ else 0)) =
          (if i.val = 0 then x 0 ^ 2 else 0) +
          (if h : i.val < m then x i ^ 2 - x i * x ⟨i.val + 1, by omega⟩ else 0) +
          (if h : 0 < i.val then x i ^ 2 - x i * x ⟨i.val - 1, by omega⟩ else 0) := fun i ↦ by
        by_cases h0 : i.val = 0
        · have hxi : x i = x 0 := congrArg x (Fin.ext h0)
          split_ifs <;> first | omega | (rw [hxi]; ring)
        · split_ifs <;> first | omega | ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hS0 : (∑ i : Fin (m + 1), if i.val = 0 then x 0 ^ 2 else 0) = x 0 ^ 2 := by
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
          simp [hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hS1 : (∑ i : Fin (m + 1),
          if h : i.val < m then x i ^ 2 - x i * x ⟨i.val + 1, by omega⟩ else 0) =
          ∑ k : Fin m, (x k.castSucc ^ 2 - x k.castSucc * x k.succ) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (if h : (Fin.last m).val < m then
            x (Fin.last m) ^ 2 - x (Fin.last m) * x ⟨(Fin.last m).val + 1, by omega⟩ else 0) =
            0 := by simp
        rw [hlast, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
          rfl
      have hS2 : (∑ i : Fin (m + 1),
          if h : 0 < i.val then x i ^ 2 - x i * x ⟨i.val - 1, by omega⟩ else 0) =
          ∑ k : Fin m, (x k.succ ^ 2 - x k.succ * x k.castSucc) := by
        rw [Fin.sum_univ_succ]
        have hzero : (if h : 0 < (0 : Fin (m + 1)).val then
            x 0 ^ 2 - x 0 * x ⟨(0 : Fin (m + 1)).val - 1, by omega⟩ else 0) = 0 := by simp
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpos : 0 < (k.succ).val := Fin.succ_pos k
        simp only [hpos, ↓reduceDIte]
        have hpred : (⟨(k.succ).val - 1, by omega⟩ : Fin (m + 1)) = k.castSucc :=
          Fin.ext (by simp)
        rw [hpred]
      rw [hS0, hS1, hS2, add_assoc, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hq]
    have hnn_sum : 0 ≤ ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hx0 : x 0 = 0
    · have hex : ∃ k : Fin m, x k.castSucc ≠ x k.succ := by
        by_contra hall; push Not at hall
        have hzero_all : ∀ i : Fin (m + 1), x i = 0 := fun ⟨v, hv⟩ ↦ by
          induction v with
          | zero => exact hx0
          | succ v ih =>
            have hv' : v < m := Nat.lt_of_succ_lt_succ hv
            exact (hall ⟨v, hv'⟩).symm.trans (ih (Nat.lt_trans hv' (Nat.lt_succ_self m)))
        exact hx (funext hzero_all)
      obtain ⟨k₀, hk₀⟩ := hex
      linarith [sq_nonneg (x 0), sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀),
        Finset.single_le_sum (f := fun k : Fin m ↦ (x k.castSucc - x k.succ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)]
    · linarith [sq_pos_of_ne_zero hx0]

@[simp] theorem ellipticChainGraph_interMatrix (m : ℕ) (i j : Fin (m + 1)) :
    (ellipticChainGraph m).interMatrix i j =
      if i = j then if i.val = m then (-1 : ℤ) else -2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := rfl

@[simp] theorem ellipticChainGraph_genus (m : ℕ) (i : Fin (m + 1)) :
    (ellipticChainGraph m).genus i = if i.val = m then 1 else 0 := rfl

private lemma ellipticChainGraph_inter_basisCycle (m : ℕ) (D : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (ellipticChainGraph m).inter D (basisCycle i) =
      D i * (if i.val = m then -1 else -2) +
      (if h : 0 < i.val then D ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val < m then D ⟨i.val + 1, by omega⟩ else 0) := by
  rw [(ellipticChainGraph m).inter_basisCycle_right,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : (∑ j ∈ Finset.univ.erase i, D j * (ellipticChainGraph m).interMatrix j i) =
      (if h : 0 < i.val then D ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val < m then D ⟨i.val + 1, by omega⟩ else 0) := by
    rw [← sum_erase_adj_fin m D i]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [ellipticChainGraph_interMatrix, hji, ↓reduceIte, or_comm]; split_ifs <;> simp
  rw [hoff, ellipticChainGraph_interMatrix]; simp only [↓reduceIte]; ring

/-- Connectedness of `ellipticChainGraph m` for every `m : ℕ`. -/
theorem isConnected_ellipticChainGraph (m : ℕ) : (ellipticChainGraph m).IsConnected := by
  have hreach0 : ∀ v : ℕ, (hv : v < m + 1) →
      (ellipticChainGraph m).dualGraph.Reachable 0 ⟨v, hv⟩ := fun v ↦ by
    induction v with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ v ih =>
      intro hv
      have hadj : (ellipticChainGraph m).dualGraph.Adj ⟨v, by omega⟩ ⟨v + 1, hv⟩ :=
        ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, by
          simp [ellipticChainGraph_interMatrix, Fin.ext_iff]⟩
      exact (ih (by omega)).trans hadj.reachable
  exact ⟨fun u v ↦ (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)⟩

/-- Minimality of `ellipticChainGraph m` for every `m : ℕ`. -/
theorem isMinimal_ellipticChainGraph (m : ℕ) : (ellipticChainGraph m).IsMinimal := fun i hi ↦ by
  have hne : i.val ≠ m := by simp only [ellipticChainGraph_genus] at hi; split_ifs at hi; omega
  simp [ellipticChainGraph_interMatrix, hne]

/-- The fundamental cycle of `ellipticChainGraph m` is the reduced cycle `fun _ ↦ 1`. -/
theorem fundamentalCycle_ellipticChainGraph (m : ℕ) :
    (ellipticChainGraph m).fundamentalCycle = fun _ ↦ 1 := by
  refine le_antisymm ?_ fun i ↦ (ellipticChainGraph m).one_le_fundamentalCycle i
  have hpos : (0 : Fin (m + 1) → ℤ) < fun _ ↦ 1 :=
    lt_of_le_of_ne (fun _ ↦ zero_le_one) fun h0 ↦ by have := congrFun h0 0; simp at this
  refine (ellipticChainGraph m).fundamentalCycle_le_of_isConnected
    (isConnected_ellipticChainGraph m) hpos fun i ↦ ?_
  rw [ellipticChainGraph_inter_basisCycle]; split_ifs <;> omega

/-- Ellipticity of `ellipticChainGraph m` for every `m : ℕ`. -/
theorem isElliptic_ellipticChainGraph (m : ℕ) : (ellipticChainGraph m).IsElliptic := by
  rw [isElliptic_iff, fundamentalCycle_ellipticChainGraph]
  have h := (ellipticChainGraph m).two_mul_cycleEuler (fun _ ↦ 1)
  have hinter : (ellipticChainGraph m).inter (fun _ ↦ 1) (fun _ ↦ 1) = -1 := by
    rw [(ellipticChainGraph m).inter_eq_sum_inter_basisCycle]
    have hpt : ∀ i : Fin (m + 1), (1 : ℤ) * (ellipticChainGraph m).inter (fun _ ↦ 1)
        (basisCycle i) = if i = 0 then -1 else 0 := fun i ↦ by
      rw [one_mul, ellipticChainGraph_inter_basisCycle]
      by_cases hi0 : i = 0
      · subst hi0; split_ifs <;> simp_all
      · have hp : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
        (split_ifs <;> simp_all); omega
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]; simp
  have hcan : (ellipticChainGraph m).canonicalInter (fun _ ↦ 1) = 1 := by
    rw [canonicalInter_def]
    have hpt : ∀ i : Fin (m + 1), (1 : ℤ) * (-(ellipticChainGraph m).interMatrix i i +
        2 * ((ellipticChainGraph m).genus i : ℤ) - 2) =
        if i = Fin.last m then 1 else 0 := fun i ↦ by
      by_cases hm : i = Fin.last m
      · subst hm; simp [ellipticChainGraph_interMatrix, ellipticChainGraph_genus]
      · have hne : i.val ≠ m := fun h ↦ hm (Fin.ext h)
        simp [ellipticChainGraph_interMatrix, ellipticChainGraph_genus, hm, hne]
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]; simp
  omega

/-- Numerical Gorensteinness of `ellipticChainGraph m` (`K = -∑_{i=0}^m (i + 1) [E_i]`). -/
theorem hasIntegralCanonicalCycle_ellipticChainGraph (m : ℕ) :
    (ellipticChainGraph m).HasIntegralCanonicalCycle := by
  refine ⟨fun i ↦ -((i.val : ℤ) + 1), fun i ↦ ?_⟩
  rw [ellipticChainGraph_inter_basisCycle, canonicalInter_basisCycle,
    ellipticChainGraph_interMatrix, ellipticChainGraph_genus]
  simp only [↓reduceIte]; split_ifs <;> omega

/-- Symmetric double-chain minimal numerically Gorenstein elliptic resolution graph on `Fin 3`
(`x^2 + y^4 + z^8 = 0`): central elliptic curve `0` (`g = 1`, `E_0^2 = -2`) flanked by two
rational `(-2)`-curves `1, 2`, with `Z_0^2 = -2`. -/
def doubleChainFin3Graph : ResolutionGraph (Fin 3) where
  interMatrix := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -2
  genus i := if i = 0 then 1 else 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  interMatrix_diag_neg i := by fin_cases i <;> decide
  interMatrix_offDiag_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp), fun x hx ↦ ?_⟩
    have hexp : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => (-2 : ℤ) | 0, 1 => 1 | 0, 2 => 1
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 0
        | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -2).map (Int.cast : ℤ → ℚ)) *ᵥ x =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]; ring
    rw [hexp]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2
    · by_cases hx1 : x 1 = 0
      · nlinarith [sq_pos_of_ne_zero (show x 0 - x 1 ≠ 0 by rw [hx1, sub_zero]; exact h0),
          sq_nonneg (x 0 - x 2), sq_nonneg (x 2)]
      · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2),
          sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2),
        sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2),
        sq_nonneg (x 1)]

@[simp] theorem doubleChainFin3Graph_interMatrix (i j : Fin 3) :
    doubleChainFin3Graph.interMatrix i j = match i, j with
      | 0, 0 => -2 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -2 := rfl

@[simp] theorem doubleChainFin3Graph_genus (i : Fin 3) :
    doubleChainFin3Graph.genus i = if i = 0 then 1 else 0 := rfl

/-- Connectedness of `doubleChainFin3Graph`. -/
theorem isConnected_doubleChainFin3Graph : doubleChainFin3Graph.IsConnected := by
  have h0 : ∀ x : Fin 3, doubleChainFin3Graph.dualGraph.Reachable 0 x := fun x ↦ by
    fin_cases x; exacts [SimpleGraph.Reachable.refl 0,
      SimpleGraph.Adj.reachable ⟨by decide, by decide⟩,
      SimpleGraph.Adj.reachable ⟨by decide, by decide⟩]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Minimality of `doubleChainFin3Graph`. -/
theorem isMinimal_doubleChainFin3Graph : doubleChainFin3Graph.IsMinimal := fun i hi ↦ by
  fin_cases i <;> simp_all

/-- The fundamental cycle of `doubleChainFin3Graph` is `![1, 1, 1]`. -/
theorem fundamentalCycle_doubleChainFin3Graph :
    doubleChainFin3Graph.fundamentalCycle = ![1, 1, 1] := by
  refine le_antisymm ?_ fun i ↦ by
    fin_cases i <;> simpa using doubleChainFin3Graph.one_le_fundamentalCycle _
  refine doubleChainFin3Graph.fundamentalCycle_le_of_isConnected isConnected_doubleChainFin3Graph
    (lt_of_le_of_ne (fun i ↦ by fin_cases i <;> simp) (by decide)) fun i ↦ ?_
  fin_cases i <;> simp [ResolutionGraph.inter_basisCycle_right, Fin.sum_univ_three]

/-- Ellipticity of `doubleChainFin3Graph`. -/
theorem isElliptic_doubleChainFin3Graph : doubleChainFin3Graph.IsElliptic := by
  rw [isElliptic_iff, fundamentalCycle_doubleChainFin3Graph]
  have h := doubleChainFin3Graph.two_mul_cycleEuler ![1, 1, 1]
  simp only [inter_def, canonicalInter_def, Fin.sum_univ_three, Fin.isValue,
    doubleChainFin3Graph_interMatrix, doubleChainFin3Graph_genus] at h
  norm_num at h; omega

/-- Numerical Gorensteinness of `doubleChainFin3Graph` (`K = ![-2, -1, -1]`). -/
theorem hasIntegralCanonicalCycle_doubleChainFin3Graph :
    doubleChainFin3Graph.HasIntegralCanonicalCycle := by
  refine ⟨![-2, -1, -1], fun i ↦ ?_⟩
  fin_cases i <;> simp [inter_basisCycle_right, canonicalInter_basisCycle, Fin.sum_univ_three]

/-- Minimal numerically Gorenstein elliptic resolution graph on `Fin 4` consisting of a triangle
`0, 1, 2` of rational curves (`E_0^2 = -3`, `E_1^2 = E_2^2 = -2`) and a rational `(-2)`-curve
`F̃ = 3` attached to `E_1 ≠ F_1 = E_0`. -/
def triangleAttachedFin4Graph : ResolutionGraph (Fin 4) where
  interMatrix := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -3 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0
    | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 1 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -2 | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => -2
  genus _ := 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  interMatrix_diag_neg i := by fin_cases i <;> decide
  interMatrix_offDiag_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp), fun x hx ↦ ?_⟩
    have hexp : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 4 ↦ match i, j with
        | 0, 0 => (-3 : ℤ) | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 1 | 1, 3 => 1
        | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -2 | 2, 3 => 0
        | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => -2).map (Int.cast : ℤ → ℚ)) *ᵥ x =
        3 * (x 0 - (1 / 3 : ℚ) * x 1 - (1 / 3 : ℚ) * x 2) ^ 2 +
        (5 / 3 : ℚ) * (x 1 - (4 / 5 : ℚ) * x 2 - (3 / 5 : ℚ) * x 3) ^ 2 +
        (3 / 5 : ℚ) * (x 2 - (4 / 3 : ℚ) * x 3) ^ 2 + (1 / 3 : ℚ) * x 3 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
        Fin.sum_univ_four, Fin.isValue, Matrix.of_apply]; ring
    rw [hexp]
    set a := x 0 - (1 / 3 : ℚ) * x 1 - (1 / 3 : ℚ) * x 2 with ha_def
    set b := x 1 - (4 / 5 : ℚ) * x 2 - (3 / 5 : ℚ) * x 3 with hb_def
    set c := x 2 - (4 / 3 : ℚ) * x 3 with hc_def
    have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ x 3 ≠ 0 := by
      by_contra! h; apply hx; ext i
      have h3 : x 3 = 0 := h.2.2.2
      have h2 : x 2 = 0 := by linarith [h.2.2.1, hc_def]
      have h1 : x 1 = 0 := by linarith [h.2.1, hb_def]
      have h0 : x 0 = 0 := by linarith [h.1, ha_def]
      fin_cases i <;> simp [h0, h1, h2, h3]
    rcases hne with ha | hb | hc | hd
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg c, sq_nonneg (x 3)]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a, sq_nonneg c, sq_nonneg (x 3)]
    · nlinarith [sq_pos_of_ne_zero hc, sq_nonneg a, sq_nonneg b, sq_nonneg (x 3)]
    · nlinarith [sq_pos_of_ne_zero hd, sq_nonneg a, sq_nonneg b, sq_nonneg c]

@[simp] theorem triangleAttachedFin4Graph_interMatrix (i j : Fin 4) :
    triangleAttachedFin4Graph.interMatrix i j = match i, j with
      | 0, 0 => -3 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0
      | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 1 | 1, 3 => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => -2 | 2, 3 => 0
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => -2 := rfl

@[simp] theorem triangleAttachedFin4Graph_genus (i : Fin 4) :
    triangleAttachedFin4Graph.genus i = 0 := rfl

/-- Connectedness of `triangleAttachedFin4Graph`. -/
theorem isConnected_triangleAttachedFin4Graph : triangleAttachedFin4Graph.IsConnected := by
  have h1 : ∀ x : Fin 4, triangleAttachedFin4Graph.dualGraph.Reachable 1 x := fun x ↦ by
    fin_cases x; exacts [SimpleGraph.Adj.reachable ⟨by decide, by decide⟩,
      SimpleGraph.Reachable.refl 1,
      SimpleGraph.Adj.reachable ⟨by decide, by decide⟩,
      SimpleGraph.Adj.reachable ⟨by decide, by decide⟩]
  exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩

/-- Minimality of `triangleAttachedFin4Graph`. -/
theorem isMinimal_triangleAttachedFin4Graph : triangleAttachedFin4Graph.IsMinimal := fun i _ ↦ by
  fin_cases i <;> decide

/-- Numerical Gorensteinness of `triangleAttachedFin4Graph` (`K = ![-4, -6, -5, -3]`). -/
theorem hasIntegralCanonicalCycle_triangleAttachedFin4Graph :
    triangleAttachedFin4Graph.HasIntegralCanonicalCycle := by
  refine ⟨![-4, -6, -5, -3], fun i ↦ ?_⟩
  fin_cases i <;> simp [inter_basisCycle_right, canonicalInter_basisCycle, Fin.sum_univ_four]

/-- The fundamental cycle of `triangleAttachedFin4Graph` is `![3, 5, 4, 3]`. -/
theorem fundamentalCycle_triangleAttachedFin4Graph :
    triangleAttachedFin4Graph.fundamentalCycle = ![3, 5, 4, 3] := by
  have hant : triangleAttachedFin4Graph.IsAntiNef (![3, 5, 4, 3] : Fin 4 → ℤ) := fun i ↦ by
    fin_cases i <;> simp [inter_basisCycle_right, Fin.sum_univ_four]
  refine le_antisymm (triangleAttachedFin4Graph.fundamentalCycle_le_of_isConnected
    isConnected_triangleAttachedFin4Graph
    (lt_of_le_of_ne (fun i ↦ by fin_cases i <;> decide) (by decide)) hant) ?_
  have h0 := triangleAttachedFin4Graph.fundamentalCycle_isAntiNef 0
  have h1 := triangleAttachedFin4Graph.fundamentalCycle_isAntiNef 1
  have h2 := triangleAttachedFin4Graph.fundamentalCycle_isAntiNef 2
  have h3 := triangleAttachedFin4Graph.fundamentalCycle_isAntiNef 3
  have hp0 : 1 ≤ triangleAttachedFin4Graph.fundamentalCycle 0 :=
    triangleAttachedFin4Graph.one_le_fundamentalCycle 0
  simp only [inter_basisCycle_right, Fin.sum_univ_four, Fin.isValue,
    triangleAttachedFin4Graph_interMatrix] at h0 h1 h2 h3
  set Z := triangleAttachedFin4Graph.fundamentalCycle
  set u0 : ℤ := 3 * Z 0 - Z 1 - Z 2
  set u1 : ℤ := 2 * Z 1 - Z 0 - Z 2 - Z 3
  set u2 : ℤ := 2 * Z 2 - Z 0 - Z 1
  set u3 : ℤ := 2 * Z 3 - Z 1
  have hu0 : 0 ≤ u0 := by omega
  have hu1 : 0 ≤ u1 := by omega
  have hu2 : 0 ≤ u2 := by omega
  have hu3 : 0 ≤ u3 := by omega
  have hZ0 : Z 0 = 4 * u0 + 6 * u1 + 5 * u2 + 3 * u3 := by simp [u0, u1, u2, u3]; ring
  have hZ1 : Z 1 = 6 * u0 + 10 * u1 + 8 * u2 + 5 * u3 := by simp [u0, u1, u2, u3]; ring
  have hZ2 : Z 2 = 5 * u0 + 8 * u1 + 7 * u2 + 4 * u3 := by simp [u0, u1, u2, u3]; ring
  have hZ3 : Z 3 = 3 * u0 + 5 * u1 + 4 * u2 + 3 * u3 := by simp [u0, u1, u2, u3]; ring
  have hpos_u : 1 ≤ u0 ∨ 1 ≤ u1 ∨ 1 ≤ u2 ∨ 1 ≤ u3 := by
    by_contra! hall
    have hz0 : u0 = 0 := by linarith [hu0, hall.1]
    have hz1 : u1 = 0 := by linarith [hu1, hall.2.1]
    have hz2 : u2 = 0 := by linarith [hu2, hall.2.2.1]
    have hz3 : u3 = 0 := by linarith [hu3, hall.2.2.2]
    rw [hz0, hz1, hz2, hz3] at hZ0
    have : Z 0 = 0 := by linarith
    omega
  rcases hpos_u with hu | hu | hu | hu <;>
    (intro i; fin_cases i <;> simp <;> linarith [hu0, hu1, hu2, hu3, hZ0, hZ1, hZ2, hZ3, hu])

/-- Ellipticity of `triangleAttachedFin4Graph`. -/
theorem isElliptic_triangleAttachedFin4Graph : triangleAttachedFin4Graph.IsElliptic := by
  rw [isElliptic_iff, fundamentalCycle_triangleAttachedFin4Graph]
  have h := triangleAttachedFin4Graph.two_mul_cycleEuler ![3, 5, 4, 3]
  simp only [inter_def, canonicalInter_def, Fin.sum_univ_four, Fin.isValue,
    triangleAttachedFin4Graph_interMatrix, triangleAttachedFin4Graph_genus] at h
  norm_num at h; omega

/-- Sharpness witness showing that `F̃^2 = -2` alone does not imply `Z_{j-1}^2 = -1` without
`F̃ · E_{F_j} = 1`: on `triangleAttachedFin4Graph`, `m = 1`, `B_1 = {0, 1, 2}`, `Z_1^2 = -1`,
and the unique outside component `F̃ = 3` satisfies `F̃^2 = -2`, yet `Z_0^2 = -3 ≠ -1`. -/
theorem triangleAttachedFin4Graph_lemma319_counterexample :
    let G := triangleAttachedFin4Graph
    let hconn := isConnected_triangleAttachedFin4Graph
    let hell := isElliptic_triangleAttachedFin4Graph
    G.ellipticSeqLength hconn hell = 1 ∧
      G.ellipticSupport hconn hell 1 = {0, 1, 2} ∧
      G.inter (G.ellipticCycle hconn hell 1) (G.ellipticCycle hconn hell 1) = -1 ∧
      G.interMatrix 3 3 = -2 ∧
      G.inter (G.ellipticCycle hconn hell 0) (G.ellipticCycle hconn hell 0) = -3 := by
  let G := triangleAttachedFin4Graph
  let hconn := isConnected_triangleAttachedFin4Graph
  let hmin := isMinimal_triangleAttachedFin4Graph
  let hell := isElliptic_triangleAttachedFin4Graph
  let hgor := hasIntegralCanonicalCycle_triangleAttachedFin4Graph
  have hK0 : G.antiCanonicalCycle hgor = ![4, 6, 5, 3] :=
    (G.antiCanonicalCycle_eq_iff hgor _).mpr fun i ↦ by
      fin_cases i <;> simp [G, inter_basisCycle_right, canonicalInter_basisCycle, Fin.sum_univ_four]
  have hZ0 : G.ellipticCycle hconn hell 0 = ![3, 5, 4, 3] := by
    rw [G.ellipticCycle_zero, fundamentalCycle_triangleAttachedFin4Graph]
  have hZ0_sq : G.inter (G.ellipticCycle hconn hell 0) (G.ellipticCycle hconn hell 0) = -3 := by
    rw [hZ0]; simp [G, inter_def, Fin.sum_univ_four]
  have hEmin : G.minimallyEllipticCycle hconn hell = ![1, 1, 1, 0] := by
    have hpos : (0 : Fin 4 → ℤ) < ![1, 1, 1, 0] :=
      lt_of_le_of_ne (fun i ↦ by fin_cases i <;> decide) (by decide)
    have hce0 : G.cycleEuler ![1, 1, 1, 0] = 0 := by
      have h := G.two_mul_cycleEuler ![1, 1, 1, 0]
      simp only [G, inter_def, canonicalInter_def, Fin.sum_univ_four, Fin.isValue,
        triangleAttachedFin4Graph_interMatrix, triangleAttachedFin4Graph_genus] at h
      norm_num at h; omega
    have hle := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hpos hce0
    let E := G.minimallyEllipticCycle hconn hell
    have hEpos : 0 < E := G.minimallyEllipticCycle_pos hconn hell
    have hE3 : E 3 = 0 := le_antisymm (by simpa using hle 3) (hEpos.le 3)
    have hE0_le : E 0 ≤ 1 := by simpa using hle 0
    have hE1_le : E 1 ≤ 1 := by simpa using hle 1
    have hE2_le : E 2 ≤ 1 := by simpa using hle 2
    have h0 : 0 ≤ E 0 := hEpos.le 0; have h1 : 0 ≤ E 1 := hEpos.le 1
    have h2 : 0 ≤ E 2 := hEpos.le 2
    have hE_ce := G.two_mul_cycleEuler E
    have hEe0 : G.cycleEuler E = 0 := G.cycleEuler_minimallyEllipticCycle hconn hell
    rw [hEe0] at hE_ce
    simp only [G, inter_def, canonicalInter_def, Fin.sum_univ_four, Fin.isValue,
      triangleAttachedFin4Graph_interMatrix, triangleAttachedFin4Graph_genus, hE3] at hE_ce
    have hne : E 0 ≠ 0 ∨ E 1 ≠ 0 ∨ E 2 ≠ 0 := by
      by_contra! hall; apply hEpos.ne'; ext i; fin_cases i
      exacts [hall.1, hall.2.1, hall.2.2, hE3]
    have hvals : E 0 = 1 ∧ E 1 = 1 ∧ E 2 = 1 := by
      have hc0 : E 0 = 0 ∨ E 0 = 1 := by omega
      have hc1 : E 1 = 0 ∨ E 1 = 1 := by omega
      have hc2 : E 2 = 0 ∨ E 2 = 1 := by omega
      rcases hc0 with h0' | h0' <;> rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
      all_goals simp [h0', h1', h2'] at hE_ce hne
      exact ⟨h0', h1', h2'⟩
    change E = ![1, 1, 1, 0]
    ext i; fin_cases i; exacts [hvals.1, hvals.2.1, hvals.2.2, hE3]
  have hC_last := G.ellipticPartialSum_last_eq_antiCanonicalCycle hconn hmin hell hgor
  rw [hK0] at hC_last
  have hm_pos : 0 < G.ellipticSeqLength hconn hell := by
    by_contra hm0
    have hm0' : G.ellipticSeqLength hconn hell = 0 := by omega
    rw [hm0', ellipticPartialSum_zero, hZ0] at hC_last
    have := congrFun hC_last 0; simp at this
  have hC1_eq : G.ellipticPartialSum hconn hell 1 = ![4, 6, 5, 3] := by
    have hZ1_le : G.ellipticCycle hconn hell 1 ≤ ![1, 1, 1, 0] := by
      have h1 := G.ellipticPartialSum_mono hconn hell (t₁ := 1) hm_pos
      rw [hC_last, ellipticPartialSum_succ, ellipticPartialSum_zero, hZ0] at h1
      intro v; have := h1 v; fin_cases v <;> simp at this ⊢ <;> omega
    have hE_le_Z1 : ![1, 1, 1, 0] ≤ G.ellipticCycle hconn hell 1 := by
      rw [← hEmin]
      exact G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell
        (G.ellipticCycle_pos hconn hmin hell hgor hm_pos)
        (G.cycleEuler_ellipticCycle hconn hmin hell hgor 1)
    have hZ1 : G.ellipticCycle hconn hell 1 = ![1, 1, 1, 0] := le_antisymm hZ1_le hE_le_Z1
    rw [ellipticPartialSum_succ, ellipticPartialSum_zero, hZ0, hZ1]; ext v; fin_cases v <;> decide
  have hm1 : G.ellipticSeqLength hconn hell = 1 := by
    by_contra hne
    have hge2 : 2 ≤ G.ellipticSeqLength hconn hell := by omega
    have hle : G.ellipticPartialSum hconn hell 1 + G.ellipticCycle hconn hell 2 ≤
        G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell) := by
      rw [← ellipticPartialSum_succ]
      exact G.ellipticPartialSum_mono hconn hell hge2
    rw [hC1_eq, hC_last] at hle
    have hZ2_0 : G.ellipticCycle hconn hell 2 ≤ 0 := fun v ↦ by have := hle v; simp at this; omega
    exact (G.ellipticCycle_pos hconn hmin hell hgor hge2).not_ge hZ2_0
  have hZ1 : G.ellipticCycle hconn hell 1 = ![1, 1, 1, 0] := by
    rw [← hm1, G.ellipticCycle_last_eq_minimallyEllipticCycle hconn hmin hell hgor, hEmin]
  have hB1 : G.ellipticSupport hconn hell 1 = {0, 1, 2} := by
    rw [← G.supportCycle_ellipticCycle hconn hell 1, hZ1]
    ext i; fin_cases i <;> decide
  have hZ1_sq : G.inter (G.ellipticCycle hconn hell 1) (G.ellipticCycle hconn hell 1) = -1 := by
    rw [hZ1]; simp [G, inter_def, Fin.sum_univ_four]
  exact ⟨hm1, hB1, hZ1_sq, rfl, hZ0_sq⟩

/-- Non-vacuity witnesses on `[Nontrivial]` resolution graphs: `ellipticChainGraph 2` (`m = 2`,
`Z_0^2 = -1`, `(-2)`-chain), `doubleChainFin3Graph` (`Z_0^2 = -2`), and
`triangleAttachedFin4Graph` (`m = 1`, `Z_1^2 = -1`, `Z_0^2 = -3`, `F̃^2 = -2`). -/
theorem exists_ellipticChain_nonvacuity_witnesses :
    ((ellipticChainGraph 2).IsConnected ∧ (ellipticChainGraph 2).IsMinimal ∧
      (ellipticChainGraph 2).IsElliptic ∧ (ellipticChainGraph 2).HasIntegralCanonicalCycle ∧
      (ellipticChainGraph 2).inter (ellipticChainGraph 2).fundamentalCycle
        (ellipticChainGraph 2).fundamentalCycle = -1) ∧
    (doubleChainFin3Graph.IsConnected ∧ doubleChainFin3Graph.IsMinimal ∧
      doubleChainFin3Graph.IsElliptic ∧ doubleChainFin3Graph.HasIntegralCanonicalCycle ∧
      doubleChainFin3Graph.inter doubleChainFin3Graph.fundamentalCycle
        doubleChainFin3Graph.fundamentalCycle = -2) ∧
    (triangleAttachedFin4Graph.IsConnected ∧ triangleAttachedFin4Graph.IsMinimal ∧
      triangleAttachedFin4Graph.IsElliptic ∧ triangleAttachedFin4Graph.HasIntegralCanonicalCycle) :=
  ⟨⟨isConnected_ellipticChainGraph 2, isMinimal_ellipticChainGraph 2,
      isElliptic_ellipticChainGraph 2, hasIntegralCanonicalCycle_ellipticChainGraph 2, by
        rw [fundamentalCycle_ellipticChainGraph]; simp [inter_def, Fin.sum_univ_three]⟩,
    ⟨isConnected_doubleChainFin3Graph, isMinimal_doubleChainFin3Graph,
      isElliptic_doubleChainFin3Graph, hasIntegralCanonicalCycle_doubleChainFin3Graph, by
        rw [fundamentalCycle_doubleChainFin3Graph]; simp [inter_def, Fin.sum_univ_three]⟩,
    ⟨isConnected_triangleAttachedFin4Graph, isMinimal_triangleAttachedFin4Graph,
      isElliptic_triangleAttachedFin4Graph, hasIntegralCanonicalCycle_triangleAttachedFin4Graph⟩⟩

end ConcreteWitnesses

end ResolutionGraph

end AlgebraicGeometry
