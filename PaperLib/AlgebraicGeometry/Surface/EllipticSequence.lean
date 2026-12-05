module

public import PaperLib.AlgebraicGeometry.Surface.ResolutionGraph

/-!
# Yau's Elliptic Sequence and Numerically Gorenstein Elliptic Graphs

Algebraic theory of numerically Gorenstein minimal elliptic resolution graphs, Yau's elliptic
sequence, and the Tomari–Némethi anti-nef characterization on canonical `ResolutionGraph` carriers.

## Main declarations

* `ResolutionGraph.liftCycle`, `ResolutionGraph.inter_liftCycle`,
  `ResolutionGraph.liftCycle_fundamentalCycle_restrict`,
  `ResolutionGraph.inter_basisCycle_reducedCycle_eq_sum`.
* `ResolutionGraph.antiCanonicalCycle`, `ResolutionGraph.antiCanonicalCycle_isAntiNef`,
  `ResolutionGraph.antiCanonicalCycle_pos`,
  `ResolutionGraph.two_mul_cycleEuler_eq_inter_antiCanonicalCycle`,
  `ResolutionGraph.fundamentalCycle_eq_minimallyEllipticCycle_of_antiCanonicalCycle_eq`.
* `ResolutionGraph.ellipticZeroLocus`, `ResolutionGraph.ellipticNextSupport`,
  `ResolutionGraph.ellipticSeqLength`, `ResolutionGraph.ellipticSupport`,
  `ResolutionGraph.ellipticCycle`, `ResolutionGraph.ellipticPartialSum`,
  `ResolutionGraph.ellipticPrefixSum`, `ResolutionGraph.ellipticTailSum`.
* `ResolutionGraph.ellipticSupport_ssubset_of_lt`,
  `ResolutionGraph.ellipticCycle_last_eq_minimallyEllipticCycle`,
  `ResolutionGraph.inter_ellipticCycle_eq_zero_of_ne`,
  `ResolutionGraph.inter_ellipticCycle_self_mono`,
  `ResolutionGraph.ellipticPartialSum_isAntiNef`,
  `ResolutionGraph.ellipticPartialSum_last_eq_antiCanonicalCycle`,
  `ResolutionGraph.inter_ellipticTailSum_basisCycle_eq_neg_canonicalInter`,
  `ResolutionGraph.cycleEuler_ellipticPartialSum`,
  `ResolutionGraph.cycleEuler_ellipticTailSum`,
  `ResolutionGraph.cycleEuler_ellipticCycle`.
* `ResolutionGraph.isAntiNef_and_le_iff_exists_eq_ellipticPrefixSum`,
  `ResolutionGraph.exists_eq_ellipticPrefixSum_of_isAntiNef_of_le`,
  `ResolutionGraph.eq_zero_or_exists_eq_ellipticPartialSum_of_isAntiNef_of_le`.
* `ResolutionGraph.exists_ellipticSequence_nonvacuity_witnesses`.
-/

@[expose] public section

open scoped Matrix

namespace AlgebraicGeometry

namespace ResolutionGraph

/-! ### Restriction transport and pairing linearity -/

section LiftCycleBasic
variable {ι : Type*} [DecidableEq ι]

/-- Extension by zero of an exceptional cycle on `↥B` to `ι`. -/
def liftCycle (B : Finset ι) (D : ↥B → ℤ) : ExceptionalCycle ι :=
  fun i ↦ if hi : i ∈ B then D ⟨i, hi⟩ else 0

theorem liftCycle_def (B : Finset ι) (D : ↥B → ℤ) :
    liftCycle B D = fun i ↦ if hi : i ∈ B then D ⟨i, hi⟩ else 0 := rfl

@[simp, grind =] theorem liftCycle_apply_of_mem {B : Finset ι} (D : ↥B → ℤ) {i : ι} (hi : i ∈ B) :
    liftCycle B D i = D ⟨i, hi⟩ := by simp [liftCycle, hi]

@[simp, grind =] theorem liftCycle_apply_of_notMem {B : Finset ι} (D : ↥B → ℤ) {i : ι}
    (hi : i ∉ B) : liftCycle B D i = 0 := by simp [liftCycle, hi]

theorem liftCycle_basisCycle {B : Finset ι} (b : ↥B) :
    liftCycle B (basisCycle b) = basisCycle b.1 := by
  ext i; by_cases hi : i ∈ B
  · simp [hi, basisCycle_apply, Subtype.ext_iff]
  · simp [hi, basisCycle_apply, show i ≠ b.1 from fun heq ↦ hi (heq ▸ b.2)]

theorem liftCycle_nonneg {B : Finset ι} {D : ↥B → ℤ} (hD : 0 ≤ D) : 0 ≤ liftCycle B D := fun i ↦ by
  by_cases hi : i ∈ B <;> [simpa [hi] using hD ⟨i, hi⟩; simp [hi]]

theorem liftCycle_pos_iff {B : Finset ι} {D : ↥B → ℤ} : 0 < liftCycle B D ↔ 0 < D := by
  refine ⟨fun h ↦ lt_of_le_of_ne (fun b ↦ by simpa [b.2] using h.le b.1) fun h0 ↦ h.ne' ?_,
    fun h ↦ lt_of_le_of_ne (liftCycle_nonneg h.le) fun h0 ↦ h.ne' ?_⟩
  · ext i; by_cases hi : i ∈ B <;> simp [hi, ← h0]
  · ext b; simpa [b.2] using (congrFun h0 b.1).symm

end LiftCycleBasic

section RestrictionHelpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supportCycle_liftCycle {B : Finset ι} (D : ↥B → ℤ) :
    supportCycle (liftCycle B D) = (supportCycle D).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext i; by_cases hi : i ∈ B <;> simp [hi]

theorem liftCycle_restrict_of_support {B : Finset ι} {D : ι → ℤ} (hD : 0 ≤ D)
    (hsupp : supportCycle D ⊆ B) : liftCycle B (fun b : ↥B ↦ D b.1) = D := by
  ext i; by_cases hi : i ∈ B
  · simp [hi]
  · simp [hi, le_antisymm (not_lt.mp fun hp ↦ hi (hsupp (mem_supportCycle.mpr hp))) (hD i)]

theorem inter_liftCycle (G : ResolutionGraph ι) (B : Finset ι) (C D : ↥B → ℤ) :
    G.inter (liftCycle B C) (liftCycle B D) = (G.restrict B).inter C D := by
  have hsub : ∀ f : ι → ℤ, (∀ i ∉ B, f i = 0) → (∑ i : ι, f i) = ∑ b : ↥B, f b.1 :=
    fun f hf ↦ (Finset.sum_subset (Finset.subset_univ B) fun i _ hi ↦ hf i hi).symm.trans
      (Finset.sum_coe_sort B f).symm
  rw [inter_def, hsub _ fun i hi ↦ by simp [hi]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsub _ fun j hj ↦ by simp [hj]]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [a.2, b.2]

theorem inter_liftCycle_basisCycle (G : ResolutionGraph ι) {B : Finset ι} (D : ↥B → ℤ) (b : ↥B) :
    G.inter (liftCycle B D) (basisCycle b.1) = (G.restrict B).inter D (basisCycle b) := by
  rw [← liftCycle_basisCycle b, G.inter_liftCycle]

theorem canonicalInter_liftCycle (G : ResolutionGraph ι) (B : Finset ι) (D : ↥B → ℤ) :
    G.canonicalInter (liftCycle B D) = (G.restrict B).canonicalInter D := by
  rw [canonicalInter_def, ← (Finset.sum_subset (Finset.subset_univ B) fun i _ hi ↦ by simp [hi]),
    ← Finset.sum_coe_sort B]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [b.2]

theorem cycleEuler_liftCycle (G : ResolutionGraph ι) (B : Finset ι) (D : ↥B → ℤ) :
    G.cycleEuler (liftCycle B D) = (G.restrict B).cycleEuler D := by
  simp only [cycleEuler_def, inter_liftCycle, canonicalInter_liftCycle]

theorem isConnected_restrict (G : ResolutionGraph ι) {B : Finset ι} (hB : B.Nonempty)
    (hconn : G.IsConnectedSubset B) : (G.restrict B).IsConnected := by
  have : Nonempty ↥B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  refine ⟨fun u v ↦ (hconn ⟨u.1, u.2⟩ ⟨v.1, v.2⟩).map (⟨fun x ↦ ⟨x.1, x.2⟩,
    fun h ↦ ⟨fun heq ↦ h.1 (congrArg Subtype.val heq), h.2⟩⟩ :
    G.dualGraph.induce (B : Set ι) →g (G.restrict B).dualGraph)⟩

theorem isMinimal_restrict {G : ResolutionGraph ι} (hmin : G.IsMinimal) (B : Finset ι) :
    (G.restrict B).IsMinimal := fun b hb ↦ hmin b.1 hb

theorem liftCycle_fundamentalCycle_restrict (G : ResolutionGraph ι) (B : Finset ι) :
    liftCycle B (G.restrict B).fundamentalCycle = G.fundamentalCycleOn B := by
  refine le_antisymm ?_ ?_
  · have hZ := G.fundamentalCycleOn_nonneg B; have hsupp := G.supportCycle_fundamentalCycleOn B
    let ZR : ↥B → ℤ := fun b ↦ G.fundamentalCycleOn B b.1
    have hZR_supp : supportCycle ZR = Finset.univ := by
      ext b; simpa [ZR] using mem_supportCycle.mp (hsupp.symm ▸ b.2)
    have hZR_ant : (G.restrict B).IsAntiNefOn Finset.univ ZR := fun b _ ↦ by
      rw [← G.inter_liftCycle_basisCycle, liftCycle_restrict_of_support hZ hsupp.subset]
      exact G.fundamentalCycleOn_isAntiNefOn B b.1 b.2
    have hle := (G.restrict B).fundamentalCycleOn_le (fun b ↦ hZ b.1) hZR_supp.ge hZR_ant
    intro i; by_cases hi : i ∈ B
    · simpa [hi, ZR, fundamentalCycle_def] using hle ⟨i, hi⟩
    · simpa [hi] using hZ i
  · refine G.fundamentalCycleOn_le (liftCycle_nonneg (G.restrict B).fundamentalCycle_nonneg)
      (fun x hx ↦ by simp [supportCycle_liftCycle, hx]) fun i hi ↦ ?_
    rw [G.inter_liftCycle_basisCycle _ ⟨i, hi⟩]
    exact (G.restrict B).fundamentalCycle_isAntiNef ⟨i, hi⟩

theorem inter_neg_left (G : ResolutionGraph ι) (A B : ι → ℤ) : G.inter (-A) B = -G.inter A B := by
  simpa using G.inter_sub_left 0 A B

theorem inter_neg_right (G : ResolutionGraph ι) (A B : ι → ℤ) : G.inter A (-B) = -G.inter A B := by
  rw [G.inter_symm, G.inter_neg_left, G.inter_symm]

theorem inter_sub_right (G : ResolutionGraph ι) (A B C : ι → ℤ) :
    G.inter A (B - C) = G.inter A B - G.inter A C := by
  rw [G.inter_symm, G.inter_sub_left, G.inter_symm B A, G.inter_symm C A]

theorem inter_smul_left (G : ResolutionGraph ι) (n : ℤ) (A B : ι → ℤ) :
    G.inter (n • A) B = n * G.inter A B := by
  simp only [inter_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem inter_smul_right (G : ResolutionGraph ι) (n : ℤ) (A B : ι → ℤ) :
    G.inter A (n • B) = n * G.inter A B := by
  rw [G.inter_symm, G.inter_smul_left, G.inter_symm]

theorem inter_sum_left {α : Type*} (G : ResolutionGraph ι) (s : Finset α) (f : α → ι → ℤ)
    (D : ι → ℤ) : G.inter (∑ a ∈ s, f a) D = ∑ a ∈ s, G.inter (f a) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, G.inter_add_left, ih, Finset.sum_insert ha]

theorem inter_sum_right {α : Type*} (G : ResolutionGraph ι) (C : ι → ℤ) (s : Finset α)
    (f : α → ι → ℤ) : G.inter C (∑ a ∈ s, f a) = ∑ a ∈ s, G.inter C (f a) := by
  rw [G.inter_symm, G.inter_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ G.inter_symm _ _

theorem eq_zero_of_forall_inter_basisCycle_eq_zero (G : ResolutionGraph ι) {D : ι → ℤ}
    (h : ∀ i : ι, G.inter D (basisCycle i) = 0) : D = 0 :=
  (G.inter_self_eq_zero_iff D).mp (by rw [G.inter_eq_sum_inter_basisCycle]; simp [h])

private lemma fundamentalCycleOn_eq_zero_of_notMem (G : ResolutionGraph ι) {B : Finset ι} {v : ι}
    (hv : v ∉ B) : G.fundamentalCycleOn B v = 0 :=
  le_antisymm (not_lt.mp fun hp ↦ hv ((G.supportCycle_fundamentalCycleOn B) ▸
    mem_supportCycle.mpr hp)) (G.fundamentalCycleOn_nonneg B v)

/-- Pairing of a basis cycle `[E_u]` against the reduced cycle `R_B` equals `∑ v ∈ B, E_u · E_v`. -/
theorem inter_basisCycle_reducedCycle_eq_sum (G : ResolutionGraph ι) (B : Finset ι) (u : ι) :
    G.inter (basisCycle u) (reducedCycle B) = ∑ v ∈ B, G.interMatrix u v := by
  rw [G.inter_symm, G.inter_basisCycle_right,
    ← Finset.sum_subset (Finset.subset_univ B) fun v _ hv ↦ by simp [hv]]
  exact Finset.sum_congr rfl fun v hv ↦ by
    simp [reducedCycle_apply, hv, G.interMatrix_isSymm.apply v u]

private lemma inter_fundamentalCycleOn_basisCycle_eq_sum (G : ResolutionGraph ι) (B : Finset ι)
    (u : ι) : G.inter (G.fundamentalCycleOn B) (basisCycle u) =
      ∑ v ∈ B, G.fundamentalCycleOn B v * G.interMatrix u v := by
  rw [G.inter_basisCycle_right, ← Finset.sum_subset (Finset.subset_univ B) fun v _ hv ↦ by
    simp [G.fundamentalCycleOn_eq_zero_of_notMem hv]]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [G.interMatrix_isSymm.apply v u]

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℤ}
    (hpos : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra hall; push Not at hall; exact not_le_of_gt hpos (Finset.sum_nonpos hall)

private lemma inter_fundamentalCycleOn_basisCycle_pos_iff (G : ResolutionGraph ι) {B : Finset ι}
    {u : ι} (hu : u ∉ B) :
    0 < G.inter (basisCycle u) (reducedCycle B) ↔
      0 < G.inter (G.fundamentalCycleOn B) (basisCycle u) := by
  rw [G.inter_basisCycle_reducedCycle_eq_sum, G.inter_fundamentalCycleOn_basisCycle_eq_sum]
  have hnn1 : ∀ v ∈ B, 0 ≤ G.interMatrix u v := fun v hv ↦
    G.interMatrix_offDiag_nonneg u v fun h ↦ hu (h ▸ hv)
  have hnn2 : ∀ v ∈ B, 0 ≤ G.fundamentalCycleOn B v * G.interMatrix u v := fun v hv ↦
    mul_nonneg (G.fundamentalCycleOn_nonneg B v) (hnn1 v hv)
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨v, hvB, hvpos⟩ := exists_pos_of_sum_pos hpos
    exact lt_of_lt_of_le (mul_pos (G.one_le_fundamentalCycleOn_of_mem hvB) hvpos)
      (Finset.single_le_sum hnn2 hvB)
  · obtain ⟨v, hvB, hvpos⟩ := exists_pos_of_sum_pos hpos
    exact lt_of_lt_of_le (pos_of_mul_pos_right hvpos (G.fundamentalCycleOn_nonneg B v))
      (Finset.single_le_sum hnn1 hvB)

end RestrictionHelpers

/-! ### Numerically Gorenstein minimal elliptic graphs -/

section NumericallyGorenstein
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniqueness of the **anti-canonical cycle** `K₀ = -K` when `G.HasIntegralCanonicalCycle`. -/
theorem existsUnique_antiCanonicalCycle (G : ResolutionGraph ι)
    (hgor : G.HasIntegralCanonicalCycle) :
    ∃! K₀ : ι → ℤ, ∀ i : ι, G.inter K₀ (basisCycle i) = -G.canonicalInter (basisCycle i) := by
  obtain ⟨K, hK⟩ := hgor
  refine ⟨-K, fun i ↦ by rw [G.inter_neg_left, hK i], fun K' hK' ↦ sub_eq_zero.mp ?_⟩
  exact G.eq_zero_of_forall_inter_basisCycle_eq_zero fun i ↦ by
    rw [G.inter_sub_left, hK' i, G.inter_neg_left, hK i, sub_self]

/-- The **anti-canonical cycle** `K₀ = -K` of a numerically Gorenstein resolution graph `G`. -/
noncomputable def antiCanonicalCycle (G : ResolutionGraph ι)
    (hgor : G.HasIntegralCanonicalCycle) : ExceptionalCycle ι :=
  (G.existsUnique_antiCanonicalCycle hgor).choose

theorem antiCanonicalCycle_def (G : ResolutionGraph ι) (hgor : G.HasIntegralCanonicalCycle) :
    G.antiCanonicalCycle hgor = (G.existsUnique_antiCanonicalCycle hgor).choose := rfl

@[simp, grind =] theorem inter_antiCanonicalCycle_basisCycle (G : ResolutionGraph ι)
    (hgor : G.HasIntegralCanonicalCycle) (i : ι) :
    G.inter (G.antiCanonicalCycle hgor) (basisCycle i) = -G.canonicalInter (basisCycle i) :=
  (G.existsUnique_antiCanonicalCycle hgor).choose_spec.1 i

theorem antiCanonicalCycle_eq_iff (G : ResolutionGraph ι) (hgor : G.HasIntegralCanonicalCycle)
    (K₀ : ι → ℤ) :
    G.antiCanonicalCycle hgor = K₀ ↔
      ∀ i : ι, G.inter K₀ (basisCycle i) = -G.canonicalInter (basisCycle i) :=
  ⟨by rintro rfl; exact G.inter_antiCanonicalCycle_basisCycle hgor,
    fun h ↦ (G.existsUnique_antiCanonicalCycle hgor).unique
      (G.inter_antiCanonicalCycle_basisCycle hgor) h⟩

theorem inter_antiCanonicalCycle (G : ResolutionGraph ι) (hgor : G.HasIntegralCanonicalCycle)
    (D : ι → ℤ) : G.inter (G.antiCanonicalCycle hgor) D = -G.canonicalInter D := by
  rw [G.inter_eq_sum_inter_basisCycle, canonicalInter_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [G.inter_antiCanonicalCycle_basisCycle hgor i, canonicalInter_basisCycle]; ring

/-- Exact Riemann–Roch identity `2 * χ(D) = K₀ · D - D^2` for numerically Gorenstein graphs. -/
theorem two_mul_cycleEuler_eq_inter_antiCanonicalCycle (G : ResolutionGraph ι)
    (hgor : G.HasIntegralCanonicalCycle) (D : ι → ℤ) :
    2 * G.cycleEuler D = G.inter (G.antiCanonicalCycle hgor) D - G.inter D D := by
  have := G.two_mul_cycleEuler D; rw [G.inter_antiCanonicalCycle hgor D]; omega

/-- On a minimal resolution graph, `0 ≤ G.canonicalInter (basisCycle i)` for every `i : ι`. -/
theorem canonicalInter_basisCycle_nonneg_of_isMinimal {G : ResolutionGraph ι} (hmin : G.IsMinimal)
    (i : ι) : 0 ≤ G.canonicalInter (basisCycle i) := by
  rw [canonicalInter_basisCycle]
  rcases Nat.eq_zero_or_pos (G.genus i) with hg0 | hgp
  · have := hmin i hg0; simp [hg0]; omega
  · have := G.interMatrix_diag_neg i; omega

/-- On a minimal numerically Gorenstein resolution graph, `K₀` is anti-nef (hence `0 ≤ K₀`). -/
theorem antiCanonicalCycle_isAntiNef {G : ResolutionGraph ι} (hmin : G.IsMinimal)
    (hgor : G.HasIntegralCanonicalCycle) : G.IsAntiNef (G.antiCanonicalCycle hgor) := fun i ↦ by
  rw [G.inter_antiCanonicalCycle_basisCycle]
  exact neg_nonpos.mpr (canonicalInter_basisCycle_nonneg_of_isMinimal hmin i)

/-- The Euler characteristic of the anti-canonical cycle vanishes (`χ(K₀) = 0`). -/
@[simp] theorem cycleEuler_antiCanonicalCycle (G : ResolutionGraph ι)
    (hgor : G.HasIntegralCanonicalCycle) : G.cycleEuler (G.antiCanonicalCycle hgor) = 0 := by
  have := G.two_mul_cycleEuler_eq_inter_antiCanonicalCycle hgor (G.antiCanonicalCycle hgor); omega

/-- On a connected minimal elliptic numerically Gorenstein graph, `0 < K₀`. -/
theorem antiCanonicalCycle_pos {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) :
    0 < G.antiCanonicalCycle hgor := by
  let _ : Nonempty ι := hconn.nonempty
  refine lt_of_le_of_ne (G.antiCanonicalCycle_isAntiNef hmin hgor).nonneg fun h0 ↦ ?_
  have hZ := G.two_mul_cycleEuler_eq_inter_antiCanonicalCycle hgor G.fundamentalCycle
  rw [hell, ← h0, G.inter_zero_left, zero_sub] at hZ
  exact (G.inter_self_neg G.fundamentalCycle_pos.ne').ne (by omega)

theorem fundamentalCycle_le_antiCanonicalCycle {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) :
    G.fundamentalCycle ≤ G.antiCanonicalCycle hgor :=
  G.fundamentalCycle_le_of_isConnected hconn (G.antiCanonicalCycle_pos hconn hmin hell hgor)
    (G.antiCanonicalCycle_isAntiNef hmin hgor)

/-- Every vertex outside `supp(E_min)` on a connected elliptic resolution graph is rational. -/
theorem genus_eq_zero_of_notMem_supportCycle_minimallyEllipticCycle {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hell : G.IsElliptic) {v : ι}
    (hv : v ∉ supportCycle (G.minimallyEllipticCycle hconn hell)) : G.genus v = 0 := by
  have hnn := hell.cycleEuler_nonneg hconn (basisCycle_pos v)
  rw [G.cycleEuler_basisCycle] at hnn
  rcases Nat.eq_zero_or_pos (G.genus v) with hg0 | hgp
  · exact hg0
  · exfalso; have hg1 : G.genus v = 1 := by omega
    have hle := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell (basisCycle_pos v)
      (by rw [G.cycleEuler_basisCycle, hg1]; rfl)
    obtain ⟨u, hu⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp
      (G.minimallyEllipticCycle_pos hconn hell)).2
    have huv : u = v := Finset.mem_singleton.mp
      ((supportCycle_basisCycle v) ▸ supportCycle_mono hle hu)
    exact hv (huv ▸ hu)

/-- For any connected `B ⊇ supp(E_min)`, `G.restrict B` is elliptic, `χ(Z_B) = 0`, and
`E_min ≤ Z_B`. -/
theorem isElliptic_restrict_of_supportCycle_subset {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hell : G.IsElliptic) {B : Finset ι}
    (hsupp : supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ B)
    (hBconn : G.IsConnectedSubset B) :
    (G.restrict B).IsElliptic ∧ G.cycleEuler (G.fundamentalCycleOn B) = 0 ∧
      G.minimallyEllipticCycle hconn hell ≤ G.fundamentalCycleOn B := by
  set Emin := G.minimallyEllipticCycle hconn hell
  have hEpos := G.minimallyEllipticCycle_pos hconn hell
  have hBne : B.Nonempty := (pos_iff_nonneg_and_supportCycle_nonempty.mp hEpos).2.mono hsupp
  have hRconn := G.isConnected_restrict hBne hBconn
  let ER : ↥B → ℤ := fun b ↦ Emin b.1
  have hliftER : liftCycle B ER = Emin := liftCycle_restrict_of_support hEpos.le hsupp
  have hRell : (G.restrict B).IsElliptic := by
    rw [(G.restrict B).isElliptic_iff_wagreich hRconn]
    refine ⟨fun D hD ↦ ?_, ⟨ER, liftCycle_pos_iff.mp (hliftER.symm ▸ hEpos), by
      rw [← G.cycleEuler_liftCycle, hliftER, G.cycleEuler_minimallyEllipticCycle]⟩⟩
    rw [← G.cycleEuler_liftCycle]
    exact hell.cycleEuler_nonneg hconn (liftCycle_pos_iff.mpr hD)
  have hZB_e : G.cycleEuler (G.fundamentalCycleOn B) = 0 := by
    rw [← G.liftCycle_fundamentalCycle_restrict B, G.cycleEuler_liftCycle]; exact hRell
  exact ⟨hRell, hZB_e, G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell
    ((G.fundamentalCycleOn_pos_iff B).mpr hBne) hZB_e⟩

theorem liftCycle_minimallyEllipticCycle_restrict {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hell : G.IsElliptic) {B : Finset ι}
    (hsupp : supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ B)
    (hBconn : G.IsConnectedSubset B) :
    liftCycle B ((G.restrict B).minimallyEllipticCycle
      (G.isConnected_restrict ((pos_iff_nonneg_and_supportCycle_nonempty.mp
        (G.minimallyEllipticCycle_pos hconn hell)).2.mono hsupp) hBconn)
      (G.isElliptic_restrict_of_supportCycle_subset hconn hell hsupp hBconn).1) =
      G.minimallyEllipticCycle hconn hell := by
  set hBne := (pos_iff_nonneg_and_supportCycle_nonempty.mp
    (G.minimallyEllipticCycle_pos hconn hell)).2.mono hsupp
  set hRconn := G.isConnected_restrict hBne hBconn
  set hRell := (G.isElliptic_restrict_of_supportCycle_subset hconn hell hsupp hBconn).1
  have hle1 := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell
    (liftCycle_pos_iff.mpr ((G.restrict B).minimallyEllipticCycle_pos hRconn hRell))
    (by rw [G.cycleEuler_liftCycle]; exact (G.restrict B).cycleEuler_minimallyEllipticCycle _ _)
  let ER : ↥B → ℤ := fun b ↦ G.minimallyEllipticCycle hconn hell b.1
  have hliftER : liftCycle B ER = G.minimallyEllipticCycle hconn hell :=
    liftCycle_restrict_of_support (G.minimallyEllipticCycle_pos hconn hell).le hsupp
  have hle2 := (G.restrict B).minimallyEllipticCycle_le_of_cycleEuler_eq_zero hRconn hRell
    (liftCycle_pos_iff.mp (hliftER.symm ▸ G.minimallyEllipticCycle_pos hconn hell))
    (by rw [← G.cycleEuler_liftCycle, hliftER, G.cycleEuler_minimallyEllipticCycle])
  refine le_antisymm ?_ hle1; intro i; by_cases hi : i ∈ B
  · simpa [hi, ER] using hle2 ⟨i, hi⟩
  · simpa [hi] using (G.minimallyEllipticCycle_pos hconn hell).le i

private lemma laufer_step_properties (G : ResolutionGraph ι) {B : Finset ι}
    (hconn : G.IsConnectedSubset B) (hZB_e : G.cycleEuler (G.fundamentalCycleOn B) = 0) :
    ∀ (n : ℕ) (D : ι → ℤ), 0 < D → D < G.fundamentalCycleOn B → G.cycleEuler D = 0 →
      (∑ i : ι, (G.fundamentalCycleOn B i - D i).toNat) = n →
      (∃ D' : ι → ℤ, ∃ v ∈ B, D ≤ D' ∧ G.fundamentalCycleOn B = D' + basisCycle v ∧
        G.cycleEuler D' = 0 ∧ G.genus v = 0 ∧ G.inter D' (basisCycle v) = 1) ∧
      (G.IsMinimal → G.inter (G.fundamentalCycleOn B) (G.fundamentalCycleOn B) ≤ G.inter D D) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hD hDLt hDe hn
    have hant : ¬ G.IsAntiNefOn B D := fun ha ↦ hDLt.not_ge
      (G.fundamentalCycleOn_le_of_isConnectedSubset hconn hD
        ((supportCycle_mono hDLt.le).trans (G.supportCycle_fundamentalCycleOn B).subset) ha)
    rw [isAntiNefOn_iff] at hant; push Not at hant; obtain ⟨v, hvB, hvpos⟩ := hant
    set D₁ := D + basisCycle v
    have hD₁_pos : 0 < D₁ := lt_of_lt_of_le hD (le_add_of_nonneg_right (basisCycle_nonneg v))
    have hD₁_le : D₁ ≤ G.fundamentalCycleOn B := fun j ↦ by
      by_cases hjv : j = v
      · subst hjv
        have hne : D j ≠ G.fundamentalCycleOn B j := fun heq ↦
          not_le_of_gt hvpos ((G.inter_basisCycle_right_mono_of_eq hDLt.le heq).trans
            (G.fundamentalCycleOn_isAntiNefOn B j hvB))
        simpa [D₁] using Int.add_one_le_of_lt (lt_of_le_of_ne (hDLt.le j) hne)
      · simp [D₁, hjv, hDLt.le j]
    have hD₁_ge_ZB := G.cycleEuler_fundamentalCycleOn_le hconn hD₁_pos hD₁_le
    have hadd_e : G.cycleEuler D₁ = G.cycleEuler D + 1 - (G.genus v : ℤ) -
        G.inter D (basisCycle v) := G.cycleEuler_add_basisCycle D v
    have hD₁_e : G.cycleEuler D₁ = 0 := by omega
    have hgv0 : G.genus v = 0 := by omega
    have hv1 : G.inter D (basisCycle v) = 1 := by omega
    have hsq_step : G.IsMinimal → G.inter D₁ D₁ ≤ G.inter D D := fun hmin ↦ by
      have hv2 := hmin v hgv0
      rw [G.inter_add_left, G.inter_add_right, G.inter_add_right, G.inter_symm (basisCycle v) D,
        G.inter_basisCycle_basisCycle, hv1]; omega
    rcases eq_or_lt_of_le hD₁_le with heq | hlt
    · exact ⟨⟨D, v, hvB, le_rfl, heq.symm, hDe, hgv0, hv1⟩, fun hm ↦ heq ▸ hsq_step hm⟩
    · have hlt_n : (∑ k : ι, (G.fundamentalCycleOn B k - D₁ k).toNat) < n := by
        have hnat : ∀ k : ι, (G.fundamentalCycleOn B k - D₁ k).toNat ≤
            (G.fundamentalCycleOn B k - D k).toNat := fun k ↦ Int.toNat_le_toNat
          (sub_le_sub_left (le_add_of_nonneg_right (basisCycle_nonneg v) k) _)
        have hlt_v : (G.fundamentalCycleOn B v - D₁ v).toNat <
            (G.fundamentalCycleOn B v - D v).toNat := by
          have h1 : 0 ≤ G.fundamentalCycleOn B v - D₁ v := sub_nonneg.mpr (hD₁_le v)
          have h2 : D₁ v = D v + 1 := by simp [D₁]
          rw [← Int.ofNat_lt, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg (by omega)]; omega
        rw [← hn]; exact Finset.sum_lt_sum (fun k _ ↦ hnat k) ⟨v, Finset.mem_univ v, hlt_v⟩
      obtain ⟨⟨D', w, hwB, hD₁D', hZBD', hD'e, hgw0, hw1⟩, hsq_rec⟩ :=
        ih _ hlt_n D₁ hD₁_pos hlt hD₁_e rfl
      exact ⟨⟨D', w, hwB, (le_add_of_nonneg_right (basisCycle_nonneg v)).trans hD₁D',
        hZBD', hD'e, hgw0, hw1⟩, fun hm ↦ (hsq_rec hm).trans (hsq_step hm)⟩

/-- **Base-case identity**: on a connected minimal elliptic numerically Gorenstein graph, if
`K₀ = Z₀`, then `Z₀ = E_min`. -/
theorem fundamentalCycle_eq_minimallyEllipticCycle_of_antiCanonicalCycle_eq
    {G : ResolutionGraph ι} (hconn : G.IsConnected) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) (hKZ : G.antiCanonicalCycle hgor = G.fundamentalCycle) :
    G.fundamentalCycle = G.minimallyEllipticCycle hconn hell := by
  let _ : Nonempty ι := hconn.nonempty
  set Emin := G.minimallyEllipticCycle hconn hell
  have hle := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell G.fundamentalCycle_pos
    hell
  refine le_antisymm ?_ hle; by_contra hnot
  have hlt : Emin < G.fundamentalCycle := lt_of_le_of_ne hle fun heq ↦ hnot (le_of_eq heq.symm)
  obtain ⟨⟨D', v, _, _, hZBD', _, hgv0, hv1⟩, _⟩ := G.laufer_step_properties
    hconn.isConnectedSubset_univ hell _ Emin (G.minimallyEllipticCycle_pos hconn hell) hlt
    (G.cycleEuler_minimallyEllipticCycle hconn hell) rfl
  rw [← G.fundamentalCycle_def] at hZBD'
  have h1 : G.inter G.fundamentalCycle (basisCycle v) = 1 + G.interMatrix v v := by
    rw [hZBD', G.inter_add_left, hv1, G.inter_basisCycle_basisCycle]
  have h2 : G.inter G.fundamentalCycle (basisCycle v) = 2 + G.interMatrix v v := by
    rw [← hKZ, G.inter_antiCanonicalCycle_basisCycle, canonicalInter_basisCycle, hgv0]; ring
  omega

end NumericallyGorenstein

/-! ### Yau's elliptic sequence and descent -/

section EllipticSequence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vertices `v ∈ B` orthogonal to `Z_B`: `{v ∈ B | Z_B · E_v = 0}`. -/
noncomputable def ellipticZeroLocus (G : ResolutionGraph ι) (B : Finset ι) : Finset ι :=
  B.filter (fun v ↦ G.inter (G.fundamentalCycleOn B) (basisCycle v) = 0)

theorem ellipticZeroLocus_def (G : ResolutionGraph ι) (B : Finset ι) :
    G.ellipticZeroLocus B =
      B.filter (fun v ↦ G.inter (G.fundamentalCycleOn B) (basisCycle v) = 0) := rfl

@[simp, grind =] theorem mem_ellipticZeroLocus (G : ResolutionGraph ι) {B : Finset ι} {v : ι} :
    v ∈ G.ellipticZeroLocus B ↔
      v ∈ B ∧ G.inter (G.fundamentalCycleOn B) (basisCycle v) = 0 := Finset.mem_filter

theorem ellipticZeroLocus_ssubset (G : ResolutionGraph ι) {B : Finset ι} (hB : B.Nonempty) :
    G.ellipticZeroLocus B ⊂ B := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ B, fun heq ↦ ?_⟩
  have hself : G.inter (G.fundamentalCycleOn B) (G.fundamentalCycleOn B) = 0 := by
    rw [G.inter_eq_sum_inter_basisCycle]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ B
    · rw [(G.mem_ellipticZeroLocus.mp (heq.symm ▸ hv)).2, mul_zero]
    · rw [G.fundamentalCycleOn_eq_zero_of_notMem hv, zero_mul]
  exact (G.inter_self_neg ((G.fundamentalCycleOn_pos_iff B).mpr hB).ne').ne hself

/-- **Next support `B_{i+1}`** in Yau's elliptic sequence: the connected component inside
`G.ellipticZeroLocus B` containing `supp(E_min)`. -/
noncomputable def ellipticNextSupport (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (B : Finset ι) : Finset ι := by
  classical
  let Z0 := G.ellipticZeroLocus B
  exact Z0.filter (fun x ↦ ∃ u ∈ supportCycle (G.minimallyEllipticCycle hconn hell),
    ∃ hu : u ∈ Z0, ∃ hx : x ∈ Z0, (G.dualGraph.induce (Z0 : Set ι)).Reachable ⟨u, hu⟩ ⟨x, hx⟩)

theorem ellipticNextSupport_subset_zeroLocus (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (B : Finset ι) :
    G.ellipticNextSupport hconn hell B ⊆ G.ellipticZeroLocus B := by
  classical
  intro x hx; simp only [ellipticNextSupport] at hx; exact (Finset.mem_filter.mp hx).1

theorem ellipticNextSupport_ssubset (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {B : Finset ι} (hB : B.Nonempty) :
    G.ellipticNextSupport hconn hell B ⊂ B :=
  (G.ellipticNextSupport_subset_zeroLocus hconn hell B).trans_ssubset
    (G.ellipticZeroLocus_ssubset hB)

theorem supportCycle_minimallyEllipticCycle_subset_zeroLocus_iff (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {B : Finset ι}
    (hsupp : supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ B) :
    G.inter (G.fundamentalCycleOn B) (G.minimallyEllipticCycle hconn hell) = 0 ↔
      supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ G.ellipticZeroLocus B := by
  set Emin := G.minimallyEllipticCycle hconn hell
  have hEpos := G.minimallyEllipticCycle_pos hconn hell
  refine ⟨fun h0 v hv ↦ G.mem_ellipticZeroLocus.mpr ⟨hsupp hv, ?_⟩, fun hsub ↦ ?_⟩
  · have hnonpos : ∀ w : ι, Emin w * G.inter (G.fundamentalCycleOn B) (basisCycle w) ≤ 0 :=
      fun w ↦ by
        by_cases hw : w ∈ B
        · exact mul_nonpos_of_nonneg_of_nonpos (hEpos.le w)
            (G.fundamentalCycleOn_isAntiNefOn B w hw)
        · have hw0 : Emin w = 0 := le_antisymm
            (not_lt.mp fun hp ↦ hw (hsupp (mem_supportCycle.mpr hp))) (hEpos.le w)
          simp [hw0]
    rw [G.inter_eq_sum_inter_basisCycle] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun w _ ↦ hnonpos w).mp h0 v (Finset.mem_univ v)
    exact (mul_eq_zero.mp hall).resolve_left (mem_supportCycle.mp hv).ne'
  · rw [G.inter_eq_sum_inter_basisCycle]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ supportCycle Emin
    · rw [(G.mem_ellipticZeroLocus.mp (hsub hv)).2, mul_zero]
    · have hv0 : Emin v = 0 := le_antisymm (not_lt.mp (by simpa using hv)) (hEpos.le v)
      rw [hv0, zero_mul]

/-- Characterization of `G.ellipticNextSupport hconn hell B` when `Z_B · E_min = 0`. -/
theorem ellipticNextSupport_spec (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {B : Finset ι}
    (hsupp : supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ B)
    (h0 : G.inter (G.fundamentalCycleOn B) (G.minimallyEllipticCycle hconn hell) = 0) :
    supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ G.ellipticNextSupport hconn hell B ∧
      G.IsConnectedSubset (G.ellipticNextSupport hconn hell B) ∧
      (∀ S : Finset ι, S ⊆ G.ellipticZeroLocus B →
        supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ S →
        G.IsConnectedSubset S → S ⊆ G.ellipticNextSupport hconn hell B) ∧
      (∀ x ∈ G.ellipticNextSupport hconn hell B, ∀ y ∈ G.ellipticZeroLocus B \
        G.ellipticNextSupport hconn hell B, G.interMatrix x y = 0) := by
  classical
  set S₀ := supportCycle (G.minimallyEllipticCycle hconn hell)
  set Z0 := G.ellipticZeroLocus B; set B' := G.ellipticNextSupport hconn hell B
  have hS₀_Z0 := (G.supportCycle_minimallyEllipticCycle_subset_zeroLocus_iff hconn hell hsupp).mp h0
  have hS₀_conn := G.isConnectedSubset_supportCycle_of_cycleEuler_eq_zero hconn hell
    (G.minimallyEllipticCycle_pos hconn hell) (G.cycleEuler_minimallyEllipticCycle hconn hell)
  have hmem_iff : ∀ x : ι, x ∈ B' ↔ ∃ u ∈ S₀, ∃ hu : u ∈ Z0, ∃ hx : x ∈ Z0,
      (G.dualGraph.induce (Z0 : Set ι)).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := fun x ↦ by
    simp only [B', ellipticNextSupport, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun ⟨u, huS, huZ, hxZ, hr⟩ ↦ ⟨hxZ, u, huS, huZ, hxZ, hr⟩⟩
  have hS₀_B' : S₀ ⊆ B' := fun u hu ↦
    (hmem_iff u).mpr ⟨u, hu, hS₀_Z0 hu, hS₀_Z0 hu, SimpleGraph.Reachable.refl _⟩
  have hwalk_B' : ∀ {a b : ↥(Z0 : Set ι)} (w : (G.dualGraph.induce (Z0 : Set ι)).Walk a b)
      (ha : a.1 ∈ B'), ∃ hb : b.1 ∈ B',
      (G.dualGraph.induce (B' : Set ι)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b w; induction w with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a c b hadj w' ih =>
      intro ha; obtain ⟨u, huS, huZ, _, hr⟩ := (hmem_iff a.1).mp ha
      have hc : c.1 ∈ B' := (hmem_iff c.1).mpr ⟨u, huS, huZ, c.2, hr.trans hadj.reachable⟩
      obtain ⟨hb, hrb⟩ := ih hc
      exact ⟨hb, SimpleGraph.Adj.reachable (G := G.dualGraph.induce (B' : Set ι))
        (u := ⟨a.1, ha⟩) (v := ⟨c.1, hc⟩) hadj |>.trans hrb⟩
  obtain ⟨u₀, hu₀⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp
    (G.minimallyEllipticCycle_pos hconn hell)).2
  have hreach_u₀ : ∀ x : ↥(B' : Set ι),
      (G.dualGraph.induce (B' : Set ι)).Reachable ⟨u₀, hS₀_B' hu₀⟩ x := fun ⟨x, hx⟩ ↦ by
    obtain ⟨u, huS, huZ, hxZ, ⟨w⟩⟩ := (hmem_iff x).mp hx
    have h1 : (G.dualGraph.induce (B' : Set ι)).Reachable ⟨u₀, hS₀_B' hu₀⟩ ⟨u, hS₀_B' huS⟩ :=
      (hS₀_conn ⟨u₀, hu₀⟩ ⟨u, huS⟩).map (⟨fun t ↦ ⟨t.1, hS₀_B' t.2⟩, fun h ↦ h⟩ :
        G.dualGraph.induce (S₀ : Set ι) →g G.dualGraph.induce (B' : Set ι))
    exact h1.trans (hwalk_B' w (hS₀_B' huS)).2
  refine ⟨hS₀_B', fun u v ↦ (hreach_u₀ u).symm.trans (hreach_u₀ v),
    fun S hSZ0 hS₀S hSconn x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact (hmem_iff x).mpr ⟨u₀, hu₀, hS₀_Z0 hu₀, hSZ0 hx,
      (hSconn ⟨u₀, hS₀S hu₀⟩ ⟨x, hx⟩).map (⟨fun t ↦ ⟨t.1, hSZ0 t.2⟩, fun h ↦ h⟩ :
        G.dualGraph.induce (S : Set ι) →g G.dualGraph.induce (Z0 : Set ι))⟩
  · have hyZ0 := (Finset.mem_sdiff.mp hy).1; have hy_not := (Finset.mem_sdiff.mp hy).2
    have hxy : x ≠ y := fun heq ↦ hy_not (heq ▸ hx)
    have hnot_adj : ¬ G.dualGraph.Adj x y := fun hadj ↦ by
      obtain ⟨u, huS, huZ, hxZ, hr⟩ := (hmem_iff x).mp hx
      exact hy_not ((hmem_iff y).mpr ⟨u, huS, huZ, hyZ0, hr.trans
        (SimpleGraph.Adj.reachable (G := G.dualGraph.induce (Z0 : Set ι))
          (u := ⟨x, hxZ⟩) (v := ⟨y, hyZ0⟩) hadj)⟩)
    rw [dualGraph_adj] at hnot_adj; push Not at hnot_adj
    exact le_antisymm (hnot_adj hxy) (G.interMatrix_offDiag_nonneg x y hxy)

/-- Recursive list `(B_0, B_1, ..., B_m)` of supports of Yau's elliptic sequence from `B`. -/
noncomputable def ellipticSupportListFrom (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (B : Finset ι) : List (Finset ι) :=
  if hB : B.Nonempty then
    if G.inter (G.fundamentalCycleOn B) (G.minimallyEllipticCycle hconn hell) = 0 then
      have : (G.ellipticNextSupport hconn hell B).card < B.card :=
        Finset.card_lt_card (G.ellipticNextSupport_ssubset hconn hell hB)
      B :: G.ellipticSupportListFrom hconn hell (G.ellipticNextSupport hconn hell B)
    else [B]
  else [B]
termination_by B.card

theorem ellipticSupportListFrom_ne_nil (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (B : Finset ι) : G.ellipticSupportListFrom hconn hell B ≠ [] := by
  rw [ellipticSupportListFrom]; split_ifs <;> simp

theorem ellipticSupportListFrom_head (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (B : Finset ι) :
    (G.ellipticSupportListFrom hconn hell B).getD 0 ∅ = B := by
  rw [ellipticSupportListFrom]; split_ifs <;> rfl

theorem ellipticSupportListFrom_of_inter_ne_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (B : Finset ι)
    (hne : G.inter (G.fundamentalCycleOn B) (G.minimallyEllipticCycle hconn hell) ≠ 0) :
    G.ellipticSupportListFrom hconn hell B = [B] := by rw [ellipticSupportListFrom]; simp [hne]

theorem ellipticSupportListFrom_of_inter_eq_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {B : Finset ι} (hB : B.Nonempty)
    (h0 : G.inter (G.fundamentalCycleOn B) (G.minimallyEllipticCycle hconn hell) = 0) :
    G.ellipticSupportListFrom hconn hell B =
      B :: G.ellipticSupportListFrom hconn hell (G.ellipticNextSupport hconn hell B) := by
  rw [ellipticSupportListFrom]; simp [hB, h0]

/-- **Length `m` of Yau's elliptic sequence** `{Z_0, ..., Z_m}` (`m + 1` terms). -/
noncomputable def ellipticSeqLength (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : ℕ := (G.ellipticSupportListFrom hconn hell Finset.univ).length - 1

theorem ellipticSeqLength_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    G.ellipticSeqLength hconn hell =
      (G.ellipticSupportListFrom hconn hell Finset.univ).length - 1 := rfl

/-- **Support `B_i` of the `i`-th term** in Yau's elliptic sequence (`∅` for `i > m`). -/
noncomputable def ellipticSupport (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) : Finset ι :=
  (G.ellipticSupportListFrom hconn hell Finset.univ).getD i ∅

theorem ellipticSupport_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) :
    G.ellipticSupport hconn hell i =
      (G.ellipticSupportListFrom hconn hell Finset.univ).getD i ∅ := rfl

/-- **`i`-th cycle `Z_i = Z_{B_i}`** in Yau's elliptic sequence (`0` for `i > m`). -/
noncomputable def ellipticCycle (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) : ExceptionalCycle ι :=
  G.fundamentalCycleOn (G.ellipticSupport hconn hell i)

theorem ellipticCycle_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) :
    G.ellipticCycle hconn hell i = G.fundamentalCycleOn (G.ellipticSupport hconn hell i) := rfl

theorem ellipticCycle_nonneg (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) : 0 ≤ G.ellipticCycle hconn hell i :=
  G.fundamentalCycleOn_nonneg (G.ellipticSupport hconn hell i)

@[simp] theorem supportCycle_ellipticCycle (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) :
    supportCycle (G.ellipticCycle hconn hell i) = G.ellipticSupport hconn hell i :=
  G.supportCycle_fundamentalCycleOn (G.ellipticSupport hconn hell i)

theorem ellipticCycle_eq_zero_of_notMem (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ} {v : ι} (hv : v ∉ G.ellipticSupport hconn hell i) :
    G.ellipticCycle hconn hell i v = 0 :=
  G.fundamentalCycleOn_eq_zero_of_notMem hv

theorem one_le_ellipticCycle_of_mem (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ} {v : ι} (hv : v ∈ G.ellipticSupport hconn hell i) :
    1 ≤ G.ellipticCycle hconn hell i v :=
  G.one_le_fundamentalCycleOn_of_mem hv

theorem ellipticCycle_isAntiNefOn (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) :
    G.IsAntiNefOn (G.ellipticSupport hconn hell i) (G.ellipticCycle hconn hell i) :=
  G.fundamentalCycleOn_isAntiNefOn (G.ellipticSupport hconn hell i)

theorem ellipticCycle_le (G : ResolutionGraph ι) (hconn : G.IsConnected) (hell : G.IsElliptic)
    {i : ℕ} {D : ι → ℤ} (hnn : 0 ≤ D) (hB : G.ellipticSupport hconn hell i ⊆ supportCycle D)
    (hant : G.IsAntiNefOn (G.ellipticSupport hconn hell i) D) :
    G.ellipticCycle hconn hell i ≤ D :=
  G.fundamentalCycleOn_le hnn hB hant

theorem ellipticCycle_le_of_isConnectedSubset (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ}
    (hBconn : G.IsConnectedSubset (G.ellipticSupport hconn hell i)) {D : ι → ℤ} (hD : 0 < D)
    (hsupp : supportCycle D ⊆ G.ellipticSupport hconn hell i)
    (hant : G.IsAntiNefOn (G.ellipticSupport hconn hell i) D) :
    G.ellipticCycle hconn hell i ≤ D :=
  G.fundamentalCycleOn_le_of_isConnectedSubset hBconn hD hsupp hant

theorem inter_ellipticCycle_basisCycle_eq_sum (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (i : ℕ) (u : ι) :
    G.inter (G.ellipticCycle hconn hell i) (basisCycle u) =
      ∑ v ∈ G.ellipticSupport hconn hell i, G.ellipticCycle hconn hell i v * G.interMatrix u v :=
  G.inter_fundamentalCycleOn_basisCycle_eq_sum (G.ellipticSupport hconn hell i) u

theorem inter_ellipticCycle_basisCycle_pos_iff (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ} {u : ι} (hu : u ∉ G.ellipticSupport hconn hell i) :
    0 < G.inter (basisCycle u) (reducedCycle (G.ellipticSupport hconn hell i)) ↔
      0 < G.inter (G.ellipticCycle hconn hell i) (basisCycle u) :=
  G.inter_fundamentalCycleOn_basisCycle_pos_iff hu

/-- **Partial sum `C_t = ∑_{i=0}^t Z_i`** (`0 ≤ t ≤ m`). -/
noncomputable def ellipticPartialSum (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) : ExceptionalCycle ι :=
  ∑ i ∈ Finset.range (t + 1), G.ellipticCycle hconn hell i

theorem ellipticPartialSum_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) :
    G.ellipticPartialSum hconn hell t =
      ∑ i ∈ Finset.range (t + 1), G.ellipticCycle hconn hell i := rfl

/-- **Prefix sum `C_{k-1} = ∑_{i=0}^{k-1} Z_i`** (`k = 0 ↦ 0 = C_{-1}`, `k = t + 1 ↦ C_t`). -/
noncomputable def ellipticPrefixSum (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (k : ℕ) : ExceptionalCycle ι :=
  ∑ i ∈ Finset.range k, G.ellipticCycle hconn hell i

theorem ellipticPrefixSum_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (k : ℕ) :
    G.ellipticPrefixSum hconn hell k = ∑ i ∈ Finset.range k, G.ellipticCycle hconn hell i := rfl

/-- **Tail sum `C'_t = ∑_{i=t}^m Z_i`** (`t = m + 1 ↦ 0 = C'_{m+1}`). -/
noncomputable def ellipticTailSum (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) : ExceptionalCycle ι :=
  ∑ i ∈ Finset.Icc t (G.ellipticSeqLength hconn hell), G.ellipticCycle hconn hell i

theorem ellipticTailSum_def (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) :
    G.ellipticTailSum hconn hell t =
      ∑ i ∈ Finset.Icc t (G.ellipticSeqLength hconn hell), G.ellipticCycle hconn hell i := rfl

theorem ellipticPrefixSum_mono (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.ellipticPrefixSum hconn hell k₁ ≤ G.ellipticPrefixSum hconn hell k₂ := fun v ↦ by
  simp only [ellipticPrefixSum, Finset.sum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun i _ _ ↦ G.ellipticCycle_nonneg hconn hell i v

theorem ellipticPartialSum_mono (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    G.ellipticPartialSum hconn hell t₁ ≤ G.ellipticPartialSum hconn hell t₂ :=
  G.ellipticPrefixSum_mono hconn hell (Nat.add_le_add_right ht 1)

@[simp] theorem ellipticPrefixSum_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : G.ellipticPrefixSum hconn hell 0 = 0 := Finset.sum_range_zero _

@[simp] theorem ellipticPrefixSum_succ (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) :
    G.ellipticPrefixSum hconn hell (t + 1) = G.ellipticPartialSum hconn hell t := rfl

@[simp] theorem ellipticPartialSum_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    G.ellipticPartialSum hconn hell 0 = G.ellipticCycle hconn hell 0 := Finset.sum_range_one _

theorem ellipticPartialSum_succ (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) :
    G.ellipticPartialSum hconn hell (t + 1) =
      G.ellipticPartialSum hconn hell t + G.ellipticCycle hconn hell (t + 1) :=
  Finset.sum_range_succ _ (t + 1)

@[simp] theorem ellipticTailSum_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    G.ellipticTailSum hconn hell 0 =
      G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell) := by
  simp [ellipticTailSum, ellipticPartialSum, Nat.range_succ_eq_Icc_zero]

@[simp] theorem ellipticTailSum_last (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    G.ellipticTailSum hconn hell (G.ellipticSeqLength hconn hell) =
      G.ellipticCycle hconn hell (G.ellipticSeqLength hconn hell) := by simp [ellipticTailSum]

@[simp] theorem ellipticTailSum_of_gt (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {t : ℕ} (ht : G.ellipticSeqLength hconn hell < t) :
    G.ellipticTailSum hconn hell t = 0 := by
  simp [ellipticTailSum, Finset.Icc_eq_empty (not_le.mpr ht)]

theorem ellipticTailSum_eq_add_succ (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {t : ℕ} (ht : t ≤ G.ellipticSeqLength hconn hell) :
    G.ellipticTailSum hconn hell t =
      G.ellipticCycle hconn hell t + G.ellipticTailSum hconn hell (t + 1) := by
  simp only [ellipticTailSum]; rw [← Finset.insert_Icc_add_one_left_eq_Icc ht, Finset.sum_insert]
  simp

theorem ellipticPartialSum_add_tailSum_succ (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {t : ℕ} (ht : t ≤ G.ellipticSeqLength hconn hell) :
    G.ellipticPartialSum hconn hell t + G.ellipticTailSum hconn hell (t + 1) =
      G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell) := by
  induction t with
  | zero =>
    rw [ellipticPartialSum_zero, ← G.ellipticTailSum_eq_add_succ hconn hell (Nat.zero_le _),
      ellipticTailSum_zero]
  | succ t ih =>
    rw [ellipticPartialSum_succ, add_assoc, ← G.ellipticTailSum_eq_add_succ hconn hell ht,
      ih (Nat.le_of_succ_le ht)]

@[simp] theorem ellipticSupport_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : G.ellipticSupport hconn hell 0 = Finset.univ :=
  G.ellipticSupportListFrom_head hconn hell Finset.univ

@[simp] theorem ellipticCycle_zero (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : G.ellipticCycle hconn hell 0 = G.fundamentalCycle := by
  rw [ellipticCycle, ellipticSupport_zero, fundamentalCycle_def]

theorem ellipticSeqLength_succ (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    G.ellipticSeqLength hconn hell + 1 =
      (G.ellipticSupportListFrom hconn hell Finset.univ).length :=
  Nat.sub_add_cancel (List.length_pos_of_ne_nil
    (G.ellipticSupportListFrom_ne_nil hconn hell Finset.univ))

@[simp] theorem ellipticSupport_of_gt (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ} (hi : G.ellipticSeqLength hconn hell < i) :
    G.ellipticSupport hconn hell i = ∅ := by
  have hlen : (G.ellipticSupportListFrom hconn hell Finset.univ).length ≤ i := by
    rw [← G.ellipticSeqLength_succ hconn hell]; omega
  have haux : ∀ (L : List (Finset ι)) (k : ℕ), L.length ≤ k → L.getD k ∅ = ∅ := by
    intro L; induction L with
    | nil => simp
    | cons _ _ ih => intro k hk; cases k with
      | zero => simp at hk
      | succ m => simpa using ih m (by simp at hk; omega)
  exact haux _ i hlen

@[simp] theorem ellipticCycle_of_gt (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) {i : ℕ} (hi : G.ellipticSeqLength hconn hell < i) :
    G.ellipticCycle hconn hell i = 0 := by
  rw [ellipticCycle, G.ellipticSupport_of_gt hconn hell hi, fundamentalCycleOn_empty]

private lemma gorenstein_step_on_finset {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) {B : Finset ι}
    (hsupp : supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ B)
    (hBconn : G.IsConnectedSubset B) {K : ι → ℤ} (hK_nn : 0 ≤ K) (hK_supp : supportCycle K ⊆ B)
    (hK_can : ∀ v ∈ B, G.inter K (basisCycle v) = -G.canonicalInter (basisCycle v)) :
    let ZB := G.fundamentalCycleOn B
    let K' := K - ZB
    0 ≤ K' ∧
      ((K' = 0 ∧ ZB = G.minimallyEllipticCycle hconn hell ∧
          G.inter ZB (G.minimallyEllipticCycle hconn hell) < 0) ∨
        (0 < K' ∧ G.inter ZB (G.minimallyEllipticCycle hconn hell) = 0 ∧
          supportCycle K' ⊆ G.ellipticNextSupport hconn hell B ∧
          ∀ v ∈ G.ellipticNextSupport hconn hell B,
            G.inter K' (basisCycle v) = -G.canonicalInter (basisCycle v))) := by
  set Emin := G.minimallyEllipticCycle hconn hell
  have hEpos := G.minimallyEllipticCycle_pos hconn hell
  have hBne : B.Nonempty := (pos_iff_nonneg_and_supportCycle_nonempty.mp hEpos).2.mono hsupp
  have hRconn := G.isConnected_restrict hBne hBconn; have hRmin := isMinimal_restrict hmin B
  obtain ⟨hRell, hZB_e, _⟩ := G.isElliptic_restrict_of_supportCycle_subset hconn hell hsupp hBconn
  let KR : ↥B → ℤ := fun b ↦ K b.1
  have hliftKR : liftCycle B KR = K := liftCycle_restrict_of_support hK_nn hK_supp
  have hKR_anti : ∀ b : ↥B, (G.restrict B).inter KR (basisCycle b) =
      -(G.restrict B).canonicalInter (basisCycle b) := fun b ↦ by
    rw [← G.inter_liftCycle_basisCycle, hliftKR, hK_can b.1 b.2,
      ← liftCycle_basisCycle b, G.canonicalInter_liftCycle]
  have hRgor : (G.restrict B).HasIntegralCanonicalCycle :=
    ⟨-KR, fun b ↦ by rw [(G.restrict B).inter_neg_left, hKR_anti b, neg_neg]⟩
  have hKR_eq : (G.restrict B).antiCanonicalCycle hRgor = KR :=
    ((G.restrict B).antiCanonicalCycle_eq_iff hRgor KR).mpr hKR_anti
  have hZB_le_K : G.fundamentalCycleOn B ≤ K := by
    rw [← G.liftCycle_fundamentalCycle_restrict B, ← hliftKR]
    have hle := hKR_eq ▸ (G.restrict B).fundamentalCycle_le_antiCanonicalCycle
      hRconn hRmin hRell hRgor
    intro i; by_cases hi : i ∈ B <;> [simpa [hi] using hle ⟨i, hi⟩; simp [hi]]
  have hK_e : G.cycleEuler K = 0 := by
    rw [← hliftKR, G.cycleEuler_liftCycle, ← hKR_eq, (G.restrict B).cycleEuler_antiCanonicalCycle]
  set ZB := G.fundamentalCycleOn B; set K' := K - ZB
  have hK'_nn : 0 ≤ K' := fun i ↦ sub_nonneg.mpr (hZB_le_K i)
  have hK_ZB : G.inter K ZB = G.inter ZB ZB := by
    let ZBR : ↥B → ℤ := fun b ↦ ZB b.1
    have hliftZB : liftCycle B ZBR = ZB := liftCycle_restrict_of_support
      (G.fundamentalCycleOn_nonneg B) (G.supportCycle_fundamentalCycleOn B).subset
    have h1 : G.inter K ZB = -G.canonicalInter ZB := by
      rw [← hliftKR, ← hliftZB, G.inter_liftCycle, G.canonicalInter_liftCycle, ← hKR_eq,
        (G.restrict B).inter_antiCanonicalCycle]
    have h2 := G.two_mul_cycleEuler ZB; omega
  have hK'_ZB : G.inter K' ZB = 0 := by rw [G.inter_sub_left, hK_ZB, sub_self]
  have hK'_supp_B : supportCycle K' ⊆ B :=
    (supportCycle_mono (fun i ↦ sub_le_self (K i) (G.fundamentalCycleOn_nonneg B i))).trans hK_supp
  have hK'_zero : supportCycle K' ⊆ G.ellipticZeroLocus B := fun v hv ↦ by
    refine G.mem_ellipticZeroLocus.mpr ⟨hK'_supp_B hv, ?_⟩
    have hnonpos : ∀ w : ι, K' w * G.inter ZB (basisCycle w) ≤ 0 := fun w ↦ by
      by_cases hw : w ∈ B
      · exact mul_nonpos_of_nonneg_of_nonpos (hK'_nn w) (G.fundamentalCycleOn_isAntiNefOn B w hw)
      · have hw0 : K' w = 0 := le_antisymm
          (not_lt.mp fun hp ↦ hw (hK'_supp_B (mem_supportCycle.mpr hp))) (hK'_nn w)
        simp [hw0]
    have hsum0 : ∑ w : ι, K' w * G.inter ZB (basisCycle w) = 0 := by
      rw [← G.inter_eq_sum_inter_basisCycle, G.inter_symm, hK'_ZB]
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun w _ ↦ hnonpos w).mp hsum0 v
      (Finset.mem_univ v)
    exact (mul_eq_zero.mp hall).resolve_left (mem_supportCycle.mp hv).ne'
  have hK'_e : G.cycleEuler K' = 0 := by
    have he := G.cycleEuler_add ZB K'
    rw [add_sub_cancel, hK_e, hZB_e, G.inter_symm ZB K', hK'_ZB] at he; omega
  refine ⟨hK'_nn, ?_⟩
  rcases eq_or_lt_of_le hK'_nn with h0 | hpos
  · left
    have hKZ : K = ZB := sub_eq_zero.mp h0.symm
    have hKR_ZR : (G.restrict B).antiCanonicalCycle hRgor = (G.restrict B).fundamentalCycle := by
      rw [hKR_eq]; ext b
      simpa [b.2] using congrFun (hliftKR.trans
        (hKZ.trans (G.liftCycle_fundamentalCycle_restrict B).symm)) b.1
    have hZR_ER :=
      (G.restrict B).fundamentalCycle_eq_minimallyEllipticCycle_of_antiCanonicalCycle_eq
        hRconn hRell hRgor hKR_ZR
    have hZB_E : ZB = Emin := by
      change G.fundamentalCycleOn B = Emin
      rw [← G.liftCycle_fundamentalCycle_restrict B, hZR_ER,
        G.liftCycle_minimallyEllipticCycle_restrict hconn hell hsupp hBconn]
    exact ⟨h0.symm, hZB_E, by rw [hZB_E]; exact G.inter_self_neg hEpos.ne'⟩
  · right
    have hE_le_K' := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hpos hK'_e
    have hZB_E0 := (G.supportCycle_minimallyEllipticCycle_subset_zeroLocus_iff hconn hell
      hsupp).mpr ((supportCycle_mono hE_le_K').trans hK'_zero)
    have hK'_conn := G.isConnectedSubset_supportCycle_of_cycleEuler_eq_zero hconn hell hpos hK'_e
    have hspec := G.ellipticNextSupport_spec hconn hell hsupp hZB_E0
    refine ⟨hpos, hZB_E0, hspec.2.2.1 _ hK'_zero (supportCycle_mono hE_le_K') hK'_conn,
      fun v hv ↦ ?_⟩
    obtain ⟨hvB, hv0⟩ := G.mem_ellipticZeroLocus.mp
      (G.ellipticNextSupport_subset_zeroLocus hconn hell B hv)
    rw [G.inter_sub_left, hK_can v hvB, hv0, sub_zero]

private lemma ellipticSupportListFrom_invariant {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) :
    ∀ (c : ℕ) (B : Finset ι) (K : ι → ℤ), B.card = c →
      supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ B → G.IsConnectedSubset B →
      0 ≤ K → supportCycle K ⊆ B →
      (∀ v ∈ B, G.inter K (basisCycle v) = -G.canonicalInter (basisCycle v)) →
      let L := G.ellipticSupportListFrom hconn hell B
      (∀ i < L.length, supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ L.getD i ∅ ∧
        G.IsConnectedSubset (L.getD i ∅)) ∧
      (∀ i, i + 1 < L.length → L.getD (i + 1) ∅ = G.ellipticNextSupport hconn hell (L.getD i ∅) ∧
        L.getD (i + 1) ∅ ⊂ L.getD i ∅) ∧
      G.fundamentalCycleOn (L.getD (L.length - 1) ∅) = G.minimallyEllipticCycle hconn hell ∧
      (∑ i ∈ Finset.Icc 0 (L.length - 1), G.fundamentalCycleOn (L.getD i ∅)) = K ∧
      ∀ t < L.length, ∀ v ∈ L.getD t ∅,
        G.inter (∑ i ∈ Finset.Icc t (L.length - 1), G.fundamentalCycleOn (L.getD i ∅))
          (basisCycle v) = -G.canonicalInter (basisCycle v) := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro B K hc hsupp hBconn hK_nn hK_supp hK_can
    have hBne : B.Nonempty := (pos_iff_nonneg_and_supportCycle_nonempty.mp
      (G.minimallyEllipticCycle_pos hconn hell)).2.mono hsupp
    obtain ⟨hK'_nn, hcases⟩ :=
      gorenstein_step_on_finset hconn hmin hell hsupp hBconn hK_nn hK_supp hK_can
    rcases hcases with ⟨hK'0, hZB_E, hZB_neg⟩ | ⟨_, hZB_E0, hK'_supp, hK'_can⟩
    · have hL := G.ellipticSupportListFrom_of_inter_ne_zero hconn hell B hZB_neg.ne
      have hKZ : K = G.fundamentalCycleOn B := sub_eq_zero.mp hK'0
      dsimp only; rw [hL]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp at hi, by simpa using hZB_E,
        by simpa using hKZ.symm, fun t ht v hv ↦ ?_⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact ⟨hsupp, hBconn⟩
      · have ht0 : t = 0 := by simp at ht; omega
        subst ht0; simp only [List.length_singleton, Nat.sub_self, Finset.Icc_self,
          Finset.sum_singleton, List.getD_cons_zero]
        exact hKZ ▸ hK_can v (by simpa using hv)
    · set B' := G.ellipticNextSupport hconn hell B
      have hssub := G.ellipticNextSupport_ssubset hconn hell hBne
      have hspec := G.ellipticNextSupport_spec hconn hell hsupp hZB_E0
      have hL := G.ellipticSupportListFrom_of_inter_eq_zero hconn hell hBne hZB_E0
      set L' := G.ellipticSupportListFrom hconn hell B'
      have hL'_pos : 0 < L'.length :=
        List.length_pos_of_ne_nil (G.ellipticSupportListFrom_ne_nil hconn hell B')
      obtain ⟨h1, h2, h3, h4_sum, h4⟩ := ih B'.card (hc ▸ Finset.card_lt_card hssub) B'
        (K - G.fundamentalCycleOn B) rfl hspec.1 hspec.2.1 hK'_nn hK'_supp hK'_can
      dsimp only at h1 h2 h3 h4_sum h4 ⊢; rw [hL]
      have hlen : (B :: L').length - 1 = L'.length := by simp
      have hshift_gen : ∀ s : ℕ, (∑ i ∈ Finset.Icc (s + 1) L'.length,
          G.fundamentalCycleOn ((B :: L').getD i ∅)) =
          ∑ j ∈ Finset.Icc s (L'.length - 1), G.fundamentalCycleOn (L'.getD j ∅) := fun s ↦ by
        refine Finset.sum_nbij' (fun i ↦ i - 1) (fun j ↦ j + 1)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; omega)
          (fun j _ ↦ by omega) fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨k, rfl⟩; simp
      have hsum0 : (∑ i ∈ Finset.Icc 0 ((B :: L').length - 1),
          G.fundamentalCycleOn ((B :: L').getD i ∅)) = K := by
        rw [hlen, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le L'.length),
          Finset.sum_insert (by simp), List.getD_cons_zero, hshift_gen 0, h4_sum, add_sub_cancel]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, hsum0, fun t ht v hv ↦ ?_⟩
      · cases i with
        | zero => exact ⟨hsupp, hBconn⟩
        | succ j => exact h1 j (by simp at hi; omega)
      · cases i with
        | zero =>
          have hhd : L'.getD 0 ∅ = B' := G.ellipticSupportListFrom_head hconn hell B'
          exact ⟨by rw [List.getD_cons_succ, hhd, List.getD_cons_zero],
            by rw [List.getD_cons_succ, hhd, List.getD_cons_zero]; exact hssub⟩
        | succ j => simpa only [List.getD_cons_succ] using h2 j (by simp at hi; omega)
      · rw [hlen]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL'_pos)
        rw [hk] at h3 ⊢; exact h3
      · cases t with
        | zero => rw [hsum0]; exact hK_can v (by simpa using hv)
        | succ s => rw [hlen, hshift_gen s]; exact h4 s (by simp at ht; omega) v (by simpa using hv)

private lemma ellipticSeq_univ_invariant {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) :
    let L := G.ellipticSupportListFrom hconn hell Finset.univ
    (∀ i < L.length, supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ L.getD i ∅ ∧
      G.IsConnectedSubset (L.getD i ∅)) ∧
    (∀ i, i + 1 < L.length → L.getD (i + 1) ∅ = G.ellipticNextSupport hconn hell (L.getD i ∅) ∧
      L.getD (i + 1) ∅ ⊂ L.getD i ∅) ∧
    G.fundamentalCycleOn (L.getD (L.length - 1) ∅) = G.minimallyEllipticCycle hconn hell ∧
    (∑ i ∈ Finset.Icc 0 (L.length - 1), G.fundamentalCycleOn (L.getD i ∅)) =
      G.antiCanonicalCycle hgor ∧
    ∀ t < L.length, ∀ v ∈ L.getD t ∅,
      G.inter (∑ i ∈ Finset.Icc t (L.length - 1), G.fundamentalCycleOn (L.getD i ∅))
        (basisCycle v) = -G.canonicalInter (basisCycle v) :=
  G.ellipticSupportListFrom_invariant hconn hmin hell Finset.univ.card Finset.univ
    (G.antiCanonicalCycle hgor) rfl (Finset.subset_univ _) hconn.isConnectedSubset_univ
    (G.antiCanonicalCycle_isAntiNef hmin hgor).nonneg (Finset.subset_univ _)
    (fun v _ ↦ G.inter_antiCanonicalCycle_basisCycle hgor v)

/-- For `i ≤ m`, `B_i` is connected and contains `supp(E_min)` (hence is nonempty). -/
theorem supportCycle_minimallyEllipticCycle_subset_ellipticSupport {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {i : ℕ} (hi : i ≤ G.ellipticSeqLength hconn hell) :
    supportCycle (G.minimallyEllipticCycle hconn hell) ⊆ G.ellipticSupport hconn hell i ∧
      G.IsConnectedSubset (G.ellipticSupport hconn hell i) :=
  (G.ellipticSeq_univ_invariant hconn hmin hell hgor).1 i
    (by rw [← G.ellipticSeqLength_succ hconn hell]; omega)

theorem ellipticSupport_nonempty {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i : ℕ}
    (hi : i ≤ G.ellipticSeqLength hconn hell) : (G.ellipticSupport hconn hell i).Nonempty :=
  (pos_iff_nonneg_and_supportCycle_nonempty.mp (G.minimallyEllipticCycle_pos hconn hell)).2.mono
    (G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell hgor hi).1

theorem ellipticCycle_pos {G : ResolutionGraph ι} (hconn : G.IsConnected) (hmin : G.IsMinimal)
    (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i : ℕ}
    (hi : i ≤ G.ellipticSeqLength hconn hell) : 0 < G.ellipticCycle hconn hell i :=
  (G.fundamentalCycleOn_pos_iff _).mpr (G.ellipticSupport_nonempty hconn hmin hell hgor hi)

/-- Recurrence `B_{i+1} = G.ellipticNextSupport hconn hell B_i` for `i < m`. -/
theorem ellipticSupport_succ_eq_next {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i : ℕ}
    (hi : i < G.ellipticSeqLength hconn hell) :
    G.ellipticSupport hconn hell (i + 1) =
      G.ellipticNextSupport hconn hell (G.ellipticSupport hconn hell i) :=
  ((G.ellipticSeq_univ_invariant hconn hmin hell hgor).2.1 i
    (by rw [← G.ellipticSeqLength_succ hconn hell]; omega)).1

/-- **Strict support filtration**: `B_j ⊂ B_i` whenever `i < j ≤ m`. -/
theorem ellipticSupport_ssubset_of_lt {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i j : ℕ}
    (hij : i < j) (hj : j ≤ G.ellipticSeqLength hconn hell) :
    G.ellipticSupport hconn hell j ⊂ G.ellipticSupport hconn hell i := by
  have hstep : ∀ k < G.ellipticSeqLength hconn hell,
      G.ellipticSupport hconn hell (k + 1) ⊂ G.ellipticSupport hconn hell k := fun k hk ↦
    ((G.ellipticSeq_univ_invariant hconn hmin hell hgor).2.1 k
      (by rw [← G.ellipticSeqLength_succ hconn hell]; omega)).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact hstep i (by omega)
  | succ d ih => exact (hstep (i + d + 1) (by omega)).trans (ih (by omega) (by omega))

theorem ellipticSupport_anti {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i j : ℕ}
    (hij : i ≤ j) : G.ellipticSupport hconn hell j ⊆ G.ellipticSupport hconn hell i := by
  by_cases hj : j ≤ G.ellipticSeqLength hconn hell
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.refl _
    · exact (G.ellipticSupport_ssubset_of_lt hconn hmin hell hgor hlt hj).subset
  · rw [G.ellipticSupport_of_gt hconn hell (not_le.mp hj)]; exact Finset.empty_subset _

theorem ellipticCycle_anti {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i j : ℕ}
    (hij : i ≤ j) : G.ellipticCycle hconn hell j ≤ G.ellipticCycle hconn hell i :=
  G.fundamentalCycleOn_mono (G.ellipticSupport_anti hconn hmin hell hgor hij)

/-- **Terminal cycle identity**: the last term `Z_m` of Yau's elliptic sequence equals Laufer's
minimally elliptic cycle. -/
theorem ellipticCycle_last_eq_minimallyEllipticCycle {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) :
    G.ellipticCycle hconn hell (G.ellipticSeqLength hconn hell) =
      G.minimallyEllipticCycle hconn hell :=
  (G.ellipticSeq_univ_invariant hconn hmin hell hgor).2.2.1

/-- For `i < j ≤ m` and `v ∈ B_j`, `Z_i · E_v = 0`. -/
theorem inter_ellipticCycle_basisCycle_eq_zero_of_lt {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {i j : ℕ} (hij : i < j) {v : ι}
    (hv : v ∈ G.ellipticSupport hconn hell j) :
    G.inter (G.ellipticCycle hconn hell i) (basisCycle v) = 0 := by
  by_cases hj : j ≤ G.ellipticSeqLength hconn hell
  · have hv1 := G.ellipticSupport_anti hconn hmin hell hgor hij hv
    rw [G.ellipticSupport_succ_eq_next hconn hmin hell hgor (lt_of_lt_of_le hij hj)] at hv1
    exact (G.mem_ellipticZeroLocus.mp (G.ellipticNextSupport_subset_zeroLocus hconn hell _ hv1)).2
  · rw [G.ellipticSupport_of_gt hconn hell (not_le.mp hj)] at hv; simp at hv

/-- **Mutual orthogonality** of distinct terms in Yau's elliptic sequence (`Z_i · Z_j = 0` for
`i ≠ j`). -/
theorem inter_ellipticCycle_eq_zero_of_ne {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i j : ℕ}
    (hne : i ≠ j) :
    G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell j) = 0 := by
  have hlt : ∀ a b : ℕ, a < b →
      G.inter (G.ellipticCycle hconn hell a) (G.ellipticCycle hconn hell b) = 0 := fun a b hab ↦ by
    rw [G.inter_eq_sum_inter_basisCycle]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ G.ellipticSupport hconn hell b
    · rw [G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn hmin hell hgor hab hv, mul_zero]
    · rw [G.ellipticCycle_eq_zero_of_notMem hconn hell hv, zero_mul]
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hlt i j hab
  · rw [G.inter_symm]; exact hlt j i hba

/-- **Vanishing Euler characteristic** of every cycle `Z_t` in Yau's elliptic sequence. -/
theorem cycleEuler_ellipticCycle {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) (t : ℕ) :
    G.cycleEuler (G.ellipticCycle hconn hell t) = 0 := by
  by_cases ht : t ≤ G.ellipticSeqLength hconn hell
  · obtain ⟨hsupp, hBconn⟩ :=
      G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell hgor ht
    exact (G.isElliptic_restrict_of_supportCycle_subset hconn hell hsupp hBconn).2.1
  · rw [G.ellipticCycle_of_gt hconn hell (not_le.mp ht), cycleEuler_zero]

/-- **Self-intersection monotonicity** along Yau's elliptic sequence: `Z_i^2 ≤ Z_j^2` for
`i ≤ j ≤ m`. -/
theorem inter_ellipticCycle_self_mono {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ G.ellipticSeqLength hconn hell) :
    G.inter (G.ellipticCycle hconn hell i) (G.ellipticCycle hconn hell i) ≤
      G.inter (G.ellipticCycle hconn hell j) (G.ellipticCycle hconn hell j) := by
  rcases eq_or_lt_of_le (G.ellipticCycle_anti hconn hmin hell hgor hij) with heq | hstrict
  · rw [heq]
  · obtain ⟨_, hBconn⟩ := G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport
      hconn hmin hell hgor (hij.trans hj)
    exact (G.laufer_step_properties hBconn (G.cycleEuler_ellipticCycle hconn hmin hell hgor i) _
      _ (G.ellipticCycle_pos hconn hmin hell hgor hj) hstrict
      (G.cycleEuler_ellipticCycle hconn hmin hell hgor j) rfl).2 hmin

/-- **Global anti-canonical decomposition**: the full partial sum `C_m = ∑_{i=0}^m Z_i` equals the
anti-canonical cycle `K₀`. -/
theorem ellipticPartialSum_last_eq_antiCanonicalCycle {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) :
    G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell) =
      G.antiCanonicalCycle hgor := by
  rw [← G.ellipticTailSum_zero hconn hell]
  exact (G.ellipticSeq_univ_invariant hconn hmin hell hgor).2.2.2.1

/-- **Subgraph anti-canonical property**: for `0 ≤ t ≤ m`, the tail sum `C'_t` represents the
anti-canonical pairing on `B_t`. -/
theorem inter_ellipticTailSum_basisCycle_eq_neg_canonicalInter {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {t : ℕ} (ht : t ≤ G.ellipticSeqLength hconn hell)
    {v : ι} (hv : v ∈ G.ellipticSupport hconn hell t) :
    G.inter (G.ellipticTailSum hconn hell t) (basisCycle v) =
      -G.canonicalInter (basisCycle v) :=
  (G.ellipticSeq_univ_invariant hconn hmin hell hgor).2.2.2.2 t
    (by rw [← G.ellipticSeqLength_succ hconn hell]; omega) v hv

theorem supportCycle_ellipticTailSum {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) {t : ℕ}
    (ht : t ≤ G.ellipticSeqLength hconn hell) :
    supportCycle (G.ellipticTailSum hconn hell t) = G.ellipticSupport hconn hell t := by
  ext v; simp only [mem_supportCycle, ellipticTailSum, Finset.sum_apply]
  refine ⟨fun hpos ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hnot
    have h0 : ∑ i ∈ Finset.Icc t (G.ellipticSeqLength hconn hell),
        G.ellipticCycle hconn hell i v = 0 := Finset.sum_eq_zero fun i hi ↦
      G.ellipticCycle_eq_zero_of_notMem hconn hell fun hmem ↦
        hnot (G.ellipticSupport_anti hconn hmin hell hgor (Finset.mem_Icc.mp hi).1 hmem)
    omega
  · exact lt_of_lt_of_le
      (mem_supportCycle.mp ((G.supportCycle_ellipticCycle hconn hell t).symm ▸ hv))
      (Finset.single_le_sum (fun i _ ↦ G.ellipticCycle_nonneg hconn hell i v)
        (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))

theorem ellipticTailSum_nonneg (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (t : ℕ) : 0 ≤ G.ellipticTailSum hconn hell t := fun v ↦ by
  simp only [ellipticTailSum, Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ ↦ G.ellipticCycle_nonneg hconn hell i v

/-- **Anti-nefness of partial sums**: `C_t` is anti-nef on `G` for all `t : ℕ`. -/
theorem ellipticPartialSum_isAntiNef {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) (t : ℕ) :
    G.IsAntiNef (G.ellipticPartialSum hconn hell t) := by
  set m := G.ellipticSeqLength hconn hell
  by_cases htm : t < m
  · intro v; by_cases hv : v ∈ G.ellipticSupport hconn hell (t + 1)
    · rw [ellipticPartialSum, G.inter_sum_left]
      exact (Finset.sum_eq_zero fun i hi ↦ G.inter_ellipticCycle_basisCycle_eq_zero_of_lt
        hconn hmin hell hgor (by simp at hi; omega) hv).le
    · have hsplit := G.ellipticPartialSum_add_tailSum_succ hconn hell htm.le
      rw [G.ellipticPartialSum_last_eq_antiCanonicalCycle hconn hmin hell hgor] at hsplit
      have hdisj : Disjoint (supportCycle (G.ellipticTailSum hconn hell (t + 1)))
          (supportCycle (basisCycle v)) := by
        rw [G.supportCycle_ellipticTailSum hconn hmin hell hgor htm, supportCycle_basisCycle]
        exact Finset.disjoint_singleton_right.mpr hv
      have hge := G.inter_nonneg_of_nonneg_of_disjoint_support
        (G.ellipticTailSum_nonneg hconn hell (t + 1)) (basisCycle_nonneg v) hdisj
      have hle := G.antiCanonicalCycle_isAntiNef hmin hgor v
      rw [eq_sub_of_add_eq hsplit, G.inter_sub_left]; omega
  · have heq : G.ellipticPartialSum hconn hell t = G.ellipticPartialSum hconn hell m := by
      simp only [ellipticPartialSum]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot ↦ ?_).symm
      exact G.ellipticCycle_of_gt hconn hell (by simp at hi hnot; omega)
    rw [heq, G.ellipticPartialSum_last_eq_antiCanonicalCycle hconn hmin hell hgor]
    exact G.antiCanonicalCycle_isAntiNef hmin hgor

theorem ellipticPrefixSum_isAntiNef {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) (k : ℕ) :
    G.IsAntiNef (G.ellipticPrefixSum hconn hell k) := by
  cases k with
  | zero => intro v; simp
  | succ t => exact G.ellipticPartialSum_isAntiNef hconn hmin hell hgor t

private lemma cycleEuler_sum_ellipticCycle {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle)
    (s : Finset ℕ) : G.cycleEuler (∑ i ∈ s, G.ellipticCycle hconn hell i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, G.cycleEuler_add, G.cycleEuler_ellipticCycle hconn hmin hell hgor a,
      ih, G.inter_sum_right, Finset.sum_eq_zero fun b hb ↦
        G.inter_ellipticCycle_eq_zero_of_ne hconn hmin hell hgor (ne_of_mem_of_not_mem hb ha).symm]
    simp

/-- **Vanishing Euler characteristic** of every partial sum `C_t` (`χ(C_t) = 0`). -/
theorem cycleEuler_ellipticPartialSum {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) (t : ℕ) :
    G.cycleEuler (G.ellipticPartialSum hconn hell t) = 0 :=
  G.cycleEuler_sum_ellipticCycle hconn hmin hell hgor _

/-- **Vanishing Euler characteristic** of every tail sum `C'_t` (`χ(C'_t) = 0`). -/
theorem cycleEuler_ellipticTailSum {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) (t : ℕ) :
    G.cycleEuler (G.ellipticTailSum hconn hell t) = 0 :=
  G.cycleEuler_sum_ellipticCycle hconn hmin hell hgor _

/-! ### Tomari–Némethi characterization of anti-nef cycles -/

private lemma tomari_nemethi_from {G : ResolutionGraph ι} (hconn : G.IsConnected)
    (hmin : G.IsMinimal) (hell : G.IsElliptic) (hgor : G.HasIntegralCanonicalCycle) :
    ∀ (r : ℕ) (t : ℕ) (D : ι → ℤ), t ≤ G.ellipticSeqLength hconn hell + 1 →
      G.ellipticSeqLength hconn hell + 1 - t = r →
      0 ≤ D → D ≤ G.ellipticTailSum hconn hell t →
      G.IsAntiNefOn (G.ellipticSupport hconn hell t) D →
      ∃ k : ℕ, t ≤ k ∧ k ≤ G.ellipticSeqLength hconn hell + 1 ∧
        D = ∑ i ∈ Finset.Ico t k, G.ellipticCycle hconn hell i := by
  set m := G.ellipticSeqLength hconn hell
  intro r; induction r with
  | zero =>
    intro t D ht hr hD_nn hD_le _
    have htm : t = m + 1 := by omega
    subst htm; rw [G.ellipticTailSum_of_gt hconn hell (Nat.lt_succ_self m)] at hD_le
    exact ⟨m + 1, le_rfl, le_rfl, by simp [le_antisymm hD_le hD_nn]⟩
  | succ r ih =>
    intro t D ht hr hD_nn hD_le hD_ant
    have htm : t ≤ m := by omega
    rcases eq_or_lt_of_le hD_nn with rfl | hD_pos
    · exact ⟨t, le_rfl, ht, by simp⟩
    · have hD_supp : supportCycle D ⊆ G.ellipticSupport hconn hell t :=
        (supportCycle_mono hD_le).trans
          (G.supportCycle_ellipticTailSum hconn hmin hell hgor htm).subset
      obtain ⟨_, hBt_conn⟩ :=
        G.supportCycle_minimallyEllipticCycle_subset_ellipticSupport hconn hmin hell hgor htm
      have hZt_le := G.ellipticCycle_le_of_isConnectedSubset hconn hell hBt_conn hD_pos
        hD_supp hD_ant
      set D' := D - G.ellipticCycle hconn hell t
      have hD'_le : D' ≤ G.ellipticTailSum hconn hell (t + 1) := by
        have htail := G.ellipticTailSum_eq_add_succ hconn hell htm
        intro v; have := hD_le v; have := congrFun htail v
        simp only [D', Pi.sub_apply, Pi.add_apply] at *; omega
      have hD'_ant : G.IsAntiNefOn (G.ellipticSupport hconn hell (t + 1)) D' := fun v hv ↦ by
        rw [G.inter_sub_left,
          G.inter_ellipticCycle_basisCycle_eq_zero_of_lt hconn hmin hell hgor (Nat.lt_succ_self t)
            hv, sub_zero]
        exact hD_ant v (G.ellipticSupport_anti hconn hmin hell hgor (Nat.le_succ t) hv)
      obtain ⟨k, htk, hkm, hD'_eq⟩ := ih (t + 1) D' (by omega) (by omega)
        (fun v ↦ sub_nonneg.mpr (hZt_le v)) hD'_le hD'_ant
      refine ⟨k, by omega, hkm, ?_⟩
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : t < k),
        Finset.sum_insert (by simp), ← hD'_eq]
      ext v; simp [D']

/-- **Tomari–Némethi anti-nef characterization**: on a connected minimal numerically Gorenstein
elliptic resolution graph, a cycle `D ≤ C_m` is anti-nef if and only if
`D = G.ellipticPrefixSum hconn hell k` for some `0 ≤ k ≤ m + 1`. -/
theorem isAntiNef_and_le_iff_exists_eq_ellipticPrefixSum {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) (D : ι → ℤ) :
    (D ≤ G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell) ∧ G.IsAntiNef D) ↔
      ∃ k ≤ G.ellipticSeqLength hconn hell + 1, D = G.ellipticPrefixSum hconn hell k := by
  set m := G.ellipticSeqLength hconn hell
  refine ⟨fun ⟨hD_le, hD_ant⟩ ↦ ?_, fun ⟨k, hk, hDk⟩ ↦ ?_⟩
  · obtain ⟨k, _, hkm, hDeq⟩ := G.tomari_nemethi_from hconn hmin hell hgor (m + 1) 0 D
      (Nat.zero_le _) (Nat.sub_zero _) hD_ant.nonneg (by rwa [G.ellipticTailSum_zero hconn hell])
      (by rw [G.ellipticSupport_zero hconn hell]; exact (G.isAntiNefOn_univ_iff D).mpr hD_ant)
    exact ⟨k, hkm, by simpa [ellipticPrefixSum] using hDeq⟩
  · subst hDk; refine ⟨?_, G.ellipticPrefixSum_isAntiNef hconn hmin hell hgor k⟩
    exact G.ellipticPrefixSum_mono hconn hell hk

/-- Any anti-nef cycle `D ≤ C_m` equals `G.ellipticPrefixSum hconn hell k` for some
`k ≤ m + 1`. -/
theorem exists_eq_ellipticPrefixSum_of_isAntiNef_of_le {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {D : ι → ℤ}
    (hD_le : D ≤ G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell))
    (hD_ant : G.IsAntiNef D) :
    ∃ k ≤ G.ellipticSeqLength hconn hell + 1, D = G.ellipticPrefixSum hconn hell k :=
  (G.isAntiNef_and_le_iff_exists_eq_ellipticPrefixSum hconn hmin hell hgor D).mp ⟨hD_le, hD_ant⟩

/-- Any anti-nef cycle `D ≤ C_m` is either `0` (`C_{-1}`) or `C_t` for some `0 ≤ t ≤ m`. -/
theorem eq_zero_or_exists_eq_ellipticPartialSum_of_isAntiNef_of_le {G : ResolutionGraph ι}
    (hconn : G.IsConnected) (hmin : G.IsMinimal) (hell : G.IsElliptic)
    (hgor : G.HasIntegralCanonicalCycle) {D : ι → ℤ}
    (hD_le : D ≤ G.ellipticPartialSum hconn hell (G.ellipticSeqLength hconn hell))
    (hD_ant : G.IsAntiNef D) :
    D = 0 ∨ ∃ t ≤ G.ellipticSeqLength hconn hell, D = G.ellipticPartialSum hconn hell t := by
  obtain ⟨k, hk, rfl⟩ :=
    G.exists_eq_ellipticPrefixSum_of_isAntiNef_of_le hconn hmin hell hgor hD_le hD_ant
  cases k with
  | zero => exact Or.inl (G.ellipticPrefixSum_zero hconn hell)
  | succ t => exact Or.inr ⟨t, Nat.le_of_succ_le_succ hk, rfl⟩

end EllipticSequence

/-! ### Non-vacuity witnesses -/

section NonvacuityWitnesses

private def gorensteinEllipticFin2Graph : ResolutionGraph (Fin 2) where
  interMatrix := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 | 0, 1 => 1
    | 1, 0 => 1 | 1, 1 => -1
  genus i := if i = 1 then 1 else 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  interMatrix_diag_neg i := by fin_cases i <;> decide
  interMatrix_offDiag_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp), fun x hx ↦ ?_⟩
    have hexp : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (-2 : ℤ) | 0, 1 => 1
        | 1, 0 => 1 | 1, 1 => -1).map (Int.cast : ℤ → ℚ)) *ᵥ x =
        x 0 ^ 2 + (x 0 - x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]; ring
    rw [hexp]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero (show x 0 - x 1 ≠ 0 by simp [h0, h1])]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1)]

/-- Non-vacuity witnesses on `[Nontrivial]` resolution graphs:
* `a2ResolutionGraph` (`Fin 2`) has `antiCanonicalCycle = 0` and is not elliptic;
* `ellipticFin3ResolutionGraph` (`Fin 3`) has `ellipticSeqLength = 0` and is not numerically
  Gorenstein;
* there exists a connected minimal numerically Gorenstein elliptic resolution graph on `Fin 2`
  with nontrivial elliptic sequence length `m = 1` and `C_1 = K₀`. -/
theorem exists_ellipticSequence_nonvacuity_witnesses :
    (a2ResolutionGraph.antiCanonicalCycle hasIntegralCanonicalCycle_a2ResolutionGraph = 0 ∧
      ¬ a2ResolutionGraph.IsElliptic) ∧
    (ellipticFin3ResolutionGraph.ellipticSeqLength isConnected_ellipticFin3ResolutionGraph
        isElliptic_ellipticFin3ResolutionGraph = 0 ∧
      ¬ ellipticFin3ResolutionGraph.HasIntegralCanonicalCycle) ∧
    ∃ (G : ResolutionGraph (Fin 2)) (hconn : G.IsConnected) (hell : G.IsElliptic)
      (hgor : G.HasIntegralCanonicalCycle),
      G.IsMinimal ∧ G.ellipticSeqLength hconn hell = 1 ∧
        G.ellipticPartialSum hconn hell 1 = G.antiCanonicalCycle hgor := by
  refine ⟨⟨?_, not_isElliptic_a2ResolutionGraph⟩,
    ⟨?_, not_hasIntegralCanonicalCycle_ellipticFin3ResolutionGraph⟩, ?_⟩
  · exact (a2ResolutionGraph.antiCanonicalCycle_eq_iff
      hasIntegralCanonicalCycle_a2ResolutionGraph 0).mpr fun i ↦ by fin_cases i <;> simp
  · have hne : ellipticFin3ResolutionGraph.inter ellipticFin3ResolutionGraph.fundamentalCycle
        (ellipticFin3ResolutionGraph.minimallyEllipticCycle isConnected_ellipticFin3ResolutionGraph
          isElliptic_ellipticFin3ResolutionGraph) ≠ 0 := by
      rw [fundamentalCycle_ellipticFin3ResolutionGraph,
        minimallyEllipticCycle_ellipticFin3ResolutionGraph]
      simp [inter_def, Fin.sum_univ_three]
    rw [ellipticSeqLength_def, ellipticSupportListFrom_of_inter_ne_zero _ _ _ _
      (by rwa [← fundamentalCycle_def])]
    rfl
  · let G := gorensteinEllipticFin2Graph
    have hconn : G.IsConnected := ⟨fun u v ↦ by
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ⟨by decide, by decide⟩
      · exact SimpleGraph.Adj.reachable ⟨by decide, by decide⟩
      · exact SimpleGraph.Reachable.refl 1⟩
    have hmin : G.IsMinimal := fun i hi ↦ by
      fin_cases i <;> simp_all [G, gorensteinEllipticFin2Graph]
    have hZ0 : G.fundamentalCycle = ![1, 1] := by
      refine le_antisymm ?_ fun i ↦ by fin_cases i <;> simpa using G.one_le_fundamentalCycle _
      refine G.fundamentalCycle_le_of_isConnected hconn
        (lt_of_le_of_ne (fun i ↦ by fin_cases i <;> decide) (by decide)) fun i ↦ ?_
      fin_cases i <;>
        simp [G, gorensteinEllipticFin2Graph, inter_basisCycle_right, Fin.sum_univ_two]
    have hell : G.IsElliptic := by
      rw [isElliptic_iff, hZ0]
      have h : 2 * G.cycleEuler ![1, 1] = 0 := by
        rw [G.two_mul_cycleEuler]
        simp [G, gorensteinEllipticFin2Graph, inter_def, canonicalInter_def, Fin.sum_univ_two]
      omega
    have hgor : G.HasIntegralCanonicalCycle := ⟨![-1, -2], fun i ↦ by
      fin_cases i <;> simp [G, gorensteinEllipticFin2Graph, inter_basisCycle_right,
        canonicalInter_basisCycle, Fin.sum_univ_two]⟩
    have hK0 : G.antiCanonicalCycle hgor = ![1, 2] :=
      (G.antiCanonicalCycle_eq_iff hgor _).mpr fun i ↦ by
        fin_cases i <;> simp [G, gorensteinEllipticFin2Graph, inter_basisCycle_right,
          canonicalInter_basisCycle, Fin.sum_univ_two]
    have hClast := G.ellipticPartialSum_last_eq_antiCanonicalCycle hconn hmin hell hgor
    have hm_pos : 0 < G.ellipticSeqLength hconn hell := by
      by_contra hm0
      have hm0' : G.ellipticSeqLength hconn hell = 0 := by omega
      rw [hm0', ellipticPartialSum_zero, ellipticCycle_zero, hZ0, hK0] at hClast
      have := congrFun hClast 1; simp at this
    have hm_le1 : G.ellipticSeqLength hconn hell ≤ 1 := by
      by_contra hgt
      have hssub1 := G.ellipticSupport_ssubset_of_lt hconn hmin hell hgor (i := 0) (j := 1)
        (by omega) (by omega)
      have hssub2 := G.ellipticSupport_ssubset_of_lt hconn hmin hell hgor (i := 1) (j := 2)
        (by omega) (by omega)
      have hne2 := G.ellipticSupport_nonempty hconn hmin hell hgor (i := 2) (by omega)
      have hc0 : (G.ellipticSupport hconn hell 0).card = 2 := by simp
      have hc1 := Finset.card_lt_card hssub1
      have hc2 := Finset.card_lt_card hssub2
      have hc3 := Finset.card_pos.mpr hne2
      omega
    have hm1 : G.ellipticSeqLength hconn hell = 1 := by omega
    exact ⟨G, hconn, hell, hgor, hmin, hm1, hm1 ▸ hClast⟩

end NonvacuityWitnesses

end ResolutionGraph

end AlgebraicGeometry
