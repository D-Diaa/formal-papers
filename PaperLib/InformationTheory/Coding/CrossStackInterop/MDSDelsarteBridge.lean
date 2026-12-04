module

public import PaperLib.InformationTheory.Coding.ClassicalBounds.DistanceBounds
public import PaperLib.InformationTheory.Coding.CrossStackInterop.MacWilliamsBridge
public import PaperLib.InformationTheory.Coding.LinearProgramming
public import PaperLib.InformationTheory.Coding.MDSWeightDistribution
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Cross-Stack Bridge: Classical Distance Bounds, MDS / Reed–Solomon Duality, and Delsarte LP Bounds

This module builds on `MacWilliamsBridge` to unify the classical coding-theory
distance bounds, MacWilliams-derived MDS duality and exact weight distributions, Reed–Solomon /
GRS instantiation, and Delsarte's Krawtchouk linear-programming bound across `TauCeti`,
`InformationTheory.CodingBounds`, `InformationTheory.mdsWeightCount`, and `CodingTheory`:

1. **Unified classical distance bounds for linear codes**:
   bridges the Singleton bound (`TauCeti.finrank_add_hammingMinDist_le_card_add_one` and
   `InformationTheory.CodingBounds.singleton_bound_of_pairwise_dist`), the Hamming sphere-packing
   bound and perfect-code characterization (`hamming_spherePacking_linearCode_bridge`,
   `isPerfectCode_linearCode_iff_spherePacking_eq`), the Plotkin bound in both real-floor and
   natural-division forms (`plotkin_bound_linearCode_bridge`), the Griesmer bound and its
   implication of the Singleton bound (`griesmer_implies_singleton_bound`,
   `griesmer_bound_linearCode_bridge`), and both nonlinear and linear Gilbert–Varshamov existence
   theorems (`gilbert_varshamov_existence_bridge`).
2. **MacWilliams derivation of MDS duality, exact closed-form MDS weight distribution, and
   Reed–Solomon / GRS bridges**:
   proves the equivalent `(q - 1) * ∑ (-1)^j * (w - 1).choose j * q^(w - d - j)` closed form of
   `InformationTheory.mdsWeightCount` (`mdsWeightCount_eq_mul_sub_one_sum`), derives the MDS
   binomial-moment identities `∑_w A_w(C) * (n - w).choose r = n.choose r * q^(k - r)` directly
   from the bridged MacWilliams identity (`mds_binomial_moment_of_macWilliams`), inverts them by
   binomial inversion to obtain the exact MDS weight distribution
   (`mds_weightDistribution_from_macWilliams`), proves full MDS duality + dual weight distribution
   + trace-orthogonal additive dual agreement (`mds_dual_isMDS_weightDistribution`), and
   instantiates the entire pipeline on generalized Reed–Solomon and Reed–Solomon codes and their
   duals (`grs_attains_singleton_mds_bridge`, `reedSolomon_attains_singleton_mds_bridge`).
3. **Delsarte Krawtchouk linear-programming bound from MacWilliams dual weight nonnegativity**:
   proves `codeDistCount (linearCodeFinset C) w = |C| * A_w(C)`, identifies the Krawtchouk
   transform of the weight distribution with `|C| * A_j(C⊥) ≥ 0` (and its trace-orthogonal
   additive dual counterpart), and derives Delsarte's Krawtchouk LP upper bound directly from
   nonnegativity of the MacWilliams dual weight distribution
   (`krawtchouk_macWilliams_delsarteLP_bound`), together with tight concrete witnesses on the
   `[5, 3, 3]_5` Reed–Solomon code, the `[4, 2, 3]_3` ternary tetracode, and the `[3, 2, 2]_2`
   binary single parity-check code.

## Main declarations

All public declarations live in `namespace InformationTheory.CodingInterop`:

* `singleton_bound_linearCode_bridge`, `hamming_spherePacking_linearCode_bridge`,
  `isPerfectCode_linearCode_iff_spherePacking_eq`, `plotkin_bound_linearCode_bridge`,
  `griesmer_implies_singleton_bound`, `griesmer_bound_linearCode_bridge`,
  `gilbert_varshamov_existence_bridge`, `classical_distance_bounds_linearCode_summary`
* `mdsWeightCount_eq_mul_sub_one_sum`, `mds_binomial_moment_of_macWilliams`,
  `mds_weightDistribution_from_macWilliams`, `mds_dual_isMDS_weightDistribution`
* `grs_attains_singleton_mds_bridge`, `reedSolomon_attains_singleton_mds_bridge`
* `codeDistCount_linearCodeFinset`, `krawtchouk_sum_weightDistribution_eq_card_mul_dual`,
  `krawtchouk_sum_weightDistribution_nonneg`, `krawtchouk_sum_codeDistCount_eq_sq_card_mul_dual`,
 * `krawtchouk_macWilliams_delsarteLP_bound`,
  `krawtchouk_macWilliams_delsarteLP_bound_of_hammingMinDist`
* `witness_reedSolomon_zmod_five_mds_dual_weightDistribution`,
  `witness_tetracode_krawtchouk_delsarteLP_tight`,
  `witness_binary_singleParityCheck_delsarteLP_tight`
-/

public section

namespace InformationTheory.CodingInterop

open Finset MvPolynomial TauCeti

/-! ### Unified Classical Distance Bounds Bridge -/

section ClassicalBoundsBridge

private lemma one_le_hammingMinDist_of_ne_bot {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    1 ≤ (C : Set (ι → F)).hammingMinDist := by
  have hne : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply hC
    ext x
    change x ∈ C.toAddSubgroup ↔ x ∈ (⊥ : TauCeti.LinearCode F ι)
    rw [hbot, AddSubgroup.mem_bot, Submodule.mem_bot]
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hne).mpr fun x _ hx0 ↦
    hammingNorm_pos_iff.mpr hx0

private lemma one_le_finrank_of_ne_bot {ι F : Type*} [Finite ι] [Field F] [Finite F]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    1 ≤ Module.finrank F C := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite F
  have hcard2 : 2 ≤ (InformationTheory.CodingBounds.linearCodeFinset C).card :=
    InformationTheory.CodingBounds.two_le_card_linearCodeFinset_iff.mpr hC
  rw [InformationTheory.CodingBounds.card_linearCodeFinset] at hcard2
  by_contra hlt
  have h0 : Module.finrank F C = 0 := by omega
  rw [h0, pow_zero] at hcard2
  omega

/-- **Singleton bound cross-stack bridge for linear codes**: unifies the dimension–distance form
`k + d ≤ n + 1` (`TauCeti.finrank_add_hammingMinDist_le_card_add_one`), the cardinality form
`|C| ≤ q^(n - d + 1)` (`Set.natCard_le_pow_card_sub_hammingMinDist_add_one`), the `Finset` form
over `InformationTheory.CodingBounds.linearCodeFinset C`, and the equivalence of `IsMDSCode` and
`TauCeti.IsMDS`. -/
theorem singleton_bound_linearCode_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    (Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι + 1) ∧
    (Nat.card C ≤ Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)) ∧
    ((InformationTheory.CodingBounds.linearCodeFinset C).card ≤
      Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)) ∧
    (InformationTheory.CodingBounds.IsMDSCode (InformationTheory.CodingBounds.linearCodeFinset C) ↔
      TauCeti.IsMDS C) := by
  have hfin : Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι + 1 :=
    TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  have hcard_ge : 2 ≤ (InformationTheory.CodingBounds.linearCodeFinset C).card :=
    InformationTheory.CodingBounds.two_le_card_linearCodeFinset_iff.mpr hC
  have hnt : (C : Set (ι → F)).Nontrivial := by
    rw [← InformationTheory.CodingBounds.coe_linearCodeFinset C]
    exact Finset.one_lt_card.mp (by omega)
  have hnat : Nat.card C ≤
      Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) :=
    Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
  have hfinset : (InformationTheory.CodingBounds.linearCodeFinset C).card ≤
      Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) := by
    rw [InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard]
    exact hnat
  exact ⟨hfin, hnat, hfinset, InformationTheory.CodingBounds.isMDSCode_linearCodeFinset_iff C⟩

/-- **Hamming sphere-packing bound cross-stack bridge for linear codes**: unifies the `Finset`
sphere-packing bound, the `Nat.card` bound, and the `q^k` linear-dimension form at the unique
decoding radius `t = uniqueDecodingRadius d`. -/
theorem hamming_spherePacking_linearCode_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) :
    let t := InformationTheory.CodingBounds.uniqueDecodingRadius (C : Set (ι → F)).hammingMinDist
    ((InformationTheory.CodingBounds.linearCodeFinset C).card *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) t ≤
      Fintype.card F ^ Fintype.card ι) ∧
    (Nat.card C * TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) t ≤
      Fintype.card F ^ Fintype.card ι) ∧
    (Fintype.card F ^ Module.finrank F C *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) t ≤
      Fintype.card F ^ Fintype.card ι) := by
  dsimp only
  have hsp := InformationTheory.CodingBounds.hamming_spherePacking_bound
    (InformationTheory.CodingBounds.linearCodeFinset C)
  rw [InformationTheory.CodingBounds.coe_linearCodeFinset] at hsp
  have hnat : Nat.card C * TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι)
      (InformationTheory.CodingBounds.uniqueDecodingRadius (C : Set (ι → F)).hammingMinDist) ≤
      Fintype.card F ^ Fintype.card ι := by
    rwa [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard]
  have hdim : Fintype.card F ^ Module.finrank F C *
      TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι)
        (InformationTheory.CodingBounds.uniqueDecodingRadius (C : Set (ι → F)).hammingMinDist) ≤
      Fintype.card F ^ Fintype.card ι := by
    rwa [← InformationTheory.CodingBounds.card_linearCodeFinset]
  exact ⟨hsp, hnat, hdim⟩

/-- **Perfect linear code characterization via sphere-packing equality**: for a nontrivial linear
code `C` of length `n`, `TauCeti.IsPerfectCode (C : Set (ι → F)) t` holds iff `2 * t + 1 ≤ d(C)`
and `q^k * V_q(n, t) = q^n`. -/
theorem isPerfectCode_linearCode_iff_spherePacking_eq {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) (t : ℕ) :
    TauCeti.IsPerfectCode (C : Set (ι → F)) t ↔
      2 * t + 1 ≤ (C : Set (ι → F)).hammingMinDist ∧
        Fintype.card F ^ Module.finrank F C *
          TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) t =
        Fintype.card F ^ Fintype.card ι := by
  have hcard_ge : 2 ≤ (InformationTheory.CodingBounds.linearCodeFinset C).card :=
    InformationTheory.CodingBounds.two_le_card_linearCodeFinset_iff.mpr hC
  have hnt : (C : Set (ι → F)).Nontrivial := by
    rw [← InformationTheory.CodingBounds.coe_linearCodeFinset C]
    exact Finset.one_lt_card.mp (by omega)
  rw [TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq,
    ← TauCeti.two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hnt t]
  have hcard : Nat.card (C : Set (ι → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = _
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard,
      InformationTheory.CodingBounds.card_linearCodeFinset]
  rw [hcard]

/-- **Plotkin bound cross-stack bridge for linear codes**: in the Plotkin regime
`(q - 1) * n < q * d`, unifies the natural-number Plotkin bound (`TauCeti.plotkin_natCard_le`)
and the real-floor Plotkin bound (`InformationTheory.CodingBounds.plotkin_bound`) on `C`. -/
theorem plotkin_bound_linearCode_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : TauCeti.LinearCode F ι}
    (hplot : (Fintype.card F - 1) * Fintype.card ι <
      Fintype.card F * (C : Set (ι → F)).hammingMinDist) :
    ((1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card ι : ℝ) <
      ((C : Set (ι → F)).hammingMinDist : ℝ)) ∧
    (Fintype.card F ^ Module.finrank F C ≤
      (Fintype.card F * (C : Set (ι → F)).hammingMinDist) /
        (Fintype.card F * (C : Set (ι → F)).hammingMinDist -
          (Fintype.card F - 1) * Fintype.card ι)) ∧
    ((InformationTheory.CodingBounds.linearCodeFinset C).card ≤
      Nat.floor (((C : Set (ι → F)).hammingMinDist : ℝ) /
        (((C : Set (ι → F)).hammingMinDist : ℝ) -
          (1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card ι : ℝ)))) := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hq1
  have hreal : (1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card ι : ℝ) <
      ((C : Set (ι → F)).hammingMinDist : ℝ) := by
    have hmul : ((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) <
        (Fintype.card F : ℝ) * ((C : Set (ι → F)).hammingMinDist : ℝ) := by
      have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) <
          (Fintype.card F : ℝ) * ((C : Set (ι → F)).hammingMinDist : ℝ) := by
        exact_mod_cast hplot
      rwa [Nat.cast_sub hq1, Nat.cast_one] at hcast
    have hdiv : (1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card ι : ℝ) =
        (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ)) / (Fintype.card F : ℝ) := by
      field_simp [hq_pos.ne']
    rw [hdiv, div_lt_iff₀ hq_pos]
    linarith
  have hnat : Fintype.card F ^ Module.finrank F C ≤
      (Fintype.card F * (C : Set (ι → F)).hammingMinDist) /
        (Fintype.card F * (C : Set (ι → F)).hammingMinDist -
          (Fintype.card F - 1) * Fintype.card ι) := by
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset,
      InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard]
    exact TauCeti.plotkin_natCard_le hplot
  have hfloor := InformationTheory.CodingBounds.plotkin_bound
    (C := InformationTheory.CodingBounds.linearCodeFinset C) hq1
    (by rwa [InformationTheory.CodingBounds.coe_linearCodeFinset])
  rw [InformationTheory.CodingBounds.coe_linearCodeFinset] at hfloor
  exact ⟨hreal, hnat, hfloor⟩

/-- **Griesmer implies Singleton**: for any `q ≥ 1`, `k ≥ 1`, and `d ≥ 1`,
`k + d - 1 ≤ griesmerBound q k d`. -/
theorem griesmer_implies_singleton_bound {q k d : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    k + d - 1 ≤ TauCeti.griesmerBound q k d := by
  rw [TauCeti.griesmerBound_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one]
  have hrest : m ≤ ∑ j ∈ Finset.Ico (0 + 1) m.succ, (d + q ^ j - 1) / q ^ j := by
    calc m = ∑ _j ∈ Finset.Ico (0 + 1) m.succ, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ Finset.Ico (0 + 1) m.succ, (d + q ^ j - 1) / q ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hqj : 0 < q ^ j := pow_pos (by omega) j
        have hge : 1 * q ^ j ≤ d + q ^ j - 1 := by omega
        exact (Nat.le_div_iff_mul_le hqj).mpr hge
  omega

/-- **Griesmer bound cross-stack bridge for linear codes**: for any nonzero linear code `C`,
`k + d - 1 ≤ griesmerBound q k d ≤ n`, showing explicitly that the Griesmer bound refines the
Singleton bound. -/
theorem griesmer_bound_linearCode_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist - 1 ≤
        TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (ι → F)).hammingMinDist ∧
      TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C)
          (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι :=
  ⟨griesmer_implies_singleton_bound Fintype.card_pos (one_le_finrank_of_ne_bot hC)
      (one_le_hammingMinDist_of_ne_bot hC),
    TauCeti.griesmerBound_le_card hC⟩

/-- **Gilbert–Varshamov existence bridge (nonlinear + linear)**: pairs the nonlinear greedy
Gilbert–Varshamov bound (`InformationTheory.CodingBounds.gilbert_varshamov_bound`) with the linear
Varshamov–Gilbert bound (`TauCeti.LinearCode.exists_linearCode_hammingMinDist_varshamov_gilbert`)
over any finite field `F` and finite coordinate set `ι`. -/
theorem gilbert_varshamov_existence_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {k d : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hd1 : 1 ≤ d)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) (d - 1) <
      Fintype.card F ^ Fintype.card ι)
    (hvg : d = 1 ∨ TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι - 1) (d - 2) <
      Fintype.card F ^ (Fintype.card ι - k)) :
    (∃ B : Finset (ι → F), 2 ≤ B.card ∧ d ≤ (B : Set (ι → F)).hammingMinDist ∧
      Fintype.card F ^ Fintype.card ι ≤
        B.card * TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) (d - 1)) ∧
    (∃ C : TauCeti.LinearCode F ι, Module.finrank F C = k ∧
      d ≤ (C : Set (ι → F)).hammingMinDist ∧
      (InformationTheory.CodingBounds.linearCodeFinset C).card = Fintype.card F ^ k) := by
  refine ⟨InformationTheory.CodingBounds.gilbert_varshamov_bound hd1 hvol, ?_⟩
  obtain ⟨C, hdim, hdist⟩ :=
    TauCeti.LinearCode.exists_linearCode_hammingMinDist_varshamov_gilbert hk1 hk hd1 hvg
  refine ⟨C, hdim, hdist, ?_⟩
  rw [InformationTheory.CodingBounds.card_linearCodeFinset, hdim]

/-- **Unified classical distance-bounds summary for a nonzero linear code**: simultaneously
packages the Singleton, Hamming sphere-packing, and Griesmer bounds on `C`, together with the
Plotkin bound whenever `(q - 1) * n < q * d`. -/
theorem classical_distance_bounds_linearCode_summary {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    (Module.finrank F C + (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι + 1) ∧
    (Fintype.card F ^ Module.finrank F C *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι)
          (InformationTheory.CodingBounds.uniqueDecodingRadius (C : Set (ι → F)).hammingMinDist) ≤
      Fintype.card F ^ Fintype.card ι) ∧
    (TauCeti.griesmerBound (Fintype.card F) (Module.finrank F C)
        (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι) ∧
    ((Fintype.card F - 1) * Fintype.card ι < Fintype.card F * (C : Set (ι → F)).hammingMinDist →
      Fintype.card F ^ Module.finrank F C ≤
        (Fintype.card F * (C : Set (ι → F)).hammingMinDist) /
          (Fintype.card F * (C : Set (ι → F)).hammingMinDist -
            (Fintype.card F - 1) * Fintype.card ι)) := by
  exact ⟨(singleton_bound_linearCode_bridge hC).1,
    (hamming_spherePacking_linearCode_bridge C).2.2,
    (griesmer_bound_linearCode_bridge hC).2,
    fun hplot ↦ (plotkin_bound_linearCode_bridge hplot).2.1⟩

end ClassicalBoundsBridge

/-! ### MacWilliams Derivation of MDS Duality, Exact MDS Weight Distribution, and Reed–Solomon -/

section MDSMacWilliamsBridge

private lemma alternating_sum_choose_eq (w r : ℕ) (hw : 1 ≤ w) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (w.choose j : ℤ) =
      (-1 : ℤ) ^ r * ((w - 1).choose r : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hw
    have hpascal : (1 + m).choose (r + 1) = m.choose r + m.choose (r + 1) := by
      rw [add_comm 1 m, Nat.choose_succ_succ]
    simp only [Nat.add_sub_cancel_left]
    rw [hpascal, Nat.cast_add]
    ring

/-- **Classical `(q - 1)` closed form of `InformationTheory.mdsWeightCount`**: for `1 ≤ d ≤ w`,
`mdsWeightCount q n d w =`
`(n.choose w) * (q - 1) * ∑_{j=0}^{w-d} (-1)^j * (w - 1).choose j * q^(w - d - j)`. -/
theorem mdsWeightCount_eq_mul_sub_one_sum (q n : ℕ) {d w : ℕ} (hd : 1 ≤ d) (hdw : d ≤ w) :
    InformationTheory.mdsWeightCount q n d w =
      (n.choose w : ℤ) * ((q : ℤ) - 1) *
        ∑ j ∈ Finset.range (w - d + 1),
          (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) * (q : ℤ) ^ (w - d - j) := by
  simp only [InformationTheory.mdsWeightCount_def, hdw, ↓reduceIte, mul_assoc]
  congr 1
  have hw1 : 1 ≤ w := by omega
  have hsum_inner : ∀ r : ℕ,
      ∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (r + 1 - j) - 1) =
        ((q : ℤ) - 1) *
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) * (q : ℤ) ^ (r - j) := by
    intro r
    induction r with
    | zero =>
      simp
    | succ r ih =>
      have hr_shift : ∀ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (r + 1 + 1 - j) - 1) =
            (q : ℤ) * ((-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (r + 1 - j) - 1)) +
              ((q : ℤ) - 1) * ((-1 : ℤ) ^ j * (w.choose j : ℤ)) := by
        intro j hj
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : r + 1 + 1 - j = (r + 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hr_shift, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ih, alternating_sum_choose_eq w r hw1]
      have hlast : r + 1 + 1 - (r + 1) = 1 := by omega
      rw [hlast, pow_one]
      have hpascal : (w.choose (r + 1) : ℤ) =
          ((w - 1).choose r : ℤ) + ((w - 1).choose (r + 1) : ℤ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hw1
        have hp : (1 + m).choose (r + 1) = m.choose r + m.choose (r + 1) := by
          rw [add_comm 1 m, Nat.choose_succ_succ]
        simp only [Nat.add_sub_cancel_left]
        exact_mod_cast hp
      conv_rhs => rw [Finset.sum_range_succ]
      have hmul_rhs :
          (q : ℤ) * (((q : ℤ) - 1) *
              ∑ j ∈ Finset.range (r + 1),
                (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) * (q : ℤ) ^ (r - j)) =
            ((q : ℤ) - 1) *
              ∑ j ∈ Finset.range (r + 1),
                (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) * (q : ℤ) ^ (r + 1 - j) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : r + 1 - j = (r - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hmul_rhs, hpascal, Nat.sub_self, pow_zero, mul_one]
      ring
  have h := hsum_inner (w - d)
  simpa only [mul_assoc] using h

/-- **MacWilliams binomial-moment identity for MDS codes**: for any MDS linear code
`C : TauCeti.LinearCode F ι` of dimension `k = Module.finrank F C` and length `n = Fintype.card ι`,
evaluating the bridged bivariate MacWilliams identity at `(1 + T, 1)` yields
`∑_{w=0}^n A_w(C) * (n - w).choose r = n.choose r * q^(k - r)` for every `r ≤ k`. -/
theorem mds_binomial_moment_of_macWilliams {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} (hC : TauCeti.IsMDS C) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    ∑ w ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution w : ℤ) *
          ((Fintype.card ι - w).choose r : ℤ) =
      ((Fintype.card ι).choose r : ℤ) *
        (Fintype.card F : ℤ) ^ (Module.finrank F C - r) := by
  set n : ℕ := Fintype.card ι
  set q : ℕ := Fintype.card F
  set k : ℕ := Module.finrank F C
  have hq_pos : 0 < q := Fintype.card_pos
  have hk_le_n : k ≤ n := by
    have hle := hC.finrank_add_hammingMinDist
    have hd1 := one_le_hammingMinDist_of_ne_bot hC.ne_bot
    omega
  have hdual_zero : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (C.euclideanDual : Set (ι → F)).weightDistribution j = 0 := by
    intro j hj1 hjk
    by_cases htop : C = ⊤
    · have hdbot : C.euclideanDual = ⊥ := by
        classical
        rw [htop]
        ext y
        simp only [Submodule.mem_euclideanDual', Submodule.mem_top, Submodule.mem_bot,
          forall_const]
        constructor
        · intro hy
          funext i
          have hi := hy (Pi.single i (1 : F))
          simpa [dotProduct, Pi.single_apply] using hi
        · intro hy x
          rw [hy, zero_dotProduct]
      by_contra hne
      obtain ⟨x, hx, hxw⟩ :=
        (Set.weightDistribution_ne_zero_iff (C.euclideanDual : Set (ι → F)).toFinite).mp hne
      rw [hdbot, SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx, hammingNorm_zero] at hxw
      omega
    · have hdual_mds : TauCeti.IsMDS C.euclideanDual := hC.euclideanDual htop
      have hdual_dim : Module.finrank F C.euclideanDual = n - k := by
        have hadd := Submodule.finrank_add_finrank_euclideanDual C
        omega
      have hdual_dist : (C.euclideanDual : Set (ι → F)).hammingMinDist = k + 1 := by
        have hmd := hdual_mds.hammingMinDist_eq
        rw [hdual_dim] at hmd
        omega
      by_contra hne
      obtain ⟨x, hx, hxw⟩ :=
        (Set.weightDistribution_ne_zero_iff (C.euclideanDual : Set (ι → F)).toFinite).mp hne
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, hammingNorm_zero] at hxw
        omega
      have hle := Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hx hx0
      omega
  have hmac := Submodule.natCard_mul_weightEnumerator_euclideanDual C.euclideanDual
  rw [Submodule.euclideanDual_euclideanDual] at hmac
  have heval := congrArg (MvPolynomial.aeval (![1 + Polynomial.X, 1] : Fin 2 → Polynomial ℤ)) hmac
  rw [map_mul, map_natCast, Set.weightEnumerator_def, Set.weightEnumerator_def] at heval
  have hlhs_poly :
      MvPolynomial.aeval (![1 + Polynomial.X, 1] : Fin 2 → Polynomial ℤ)
          (∑ w ∈ Finset.range (n + 1),
            MvPolynomial.C ((C : Set (ι → F)).weightDistribution w : ℤ) *
              X 0 ^ (n - w) * X 1 ^ w) =
        ∑ w ∈ Finset.range (n + 1),
          ((C : Set (ι → F)).weightDistribution w : Polynomial ℤ) *
            (1 + Polynomial.X) ^ (n - w) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrhs_poly :
      MvPolynomial.aeval (![1 + Polynomial.X, 1] : Fin 2 → Polynomial ℤ)
          (MvPolynomial.aeval
              ![X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * X 1, X 0 - X 1]
            (∑ j ∈ Finset.range (n + 1),
              MvPolynomial.C ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) *
                X 0 ^ (n - j) * X 1 ^ j)) =
        ∑ j ∈ Finset.range (n + 1),
          ((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
            ((q : Polynomial ℤ) + Polynomial.X) ^ (n - j) * Polynomial.X ^ j := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, map_add, map_sub, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast, map_one,
      Nat.card_eq_fintype_card]
    ring
  rw [hlhs_poly, hrhs_poly] at heval
  have hcard_dual : Nat.card (Submodule.euclideanDual C) = q ^ (n - k) := by
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard,
      InformationTheory.CodingBounds.card_linearCodeFinset]
    have hadd := Submodule.finrank_add_finrank_euclideanDual C
    have hdim : Module.finrank F C.euclideanDual = n - k := by omega
    rw [hdim]
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff r) heval
  have hcoeff_lhs :
      (((Nat.card (Submodule.euclideanDual C) : Polynomial ℤ) *
          ∑ w ∈ Finset.range (n + 1),
            ((C : Set (ι → F)).weightDistribution w : Polynomial ℤ) *
              (1 + Polynomial.X) ^ (n - w)).coeff r) =
        (q : ℤ) ^ (n - k) *
          ∑ w ∈ Finset.range (n + 1),
            ((C : Set (ι → F)).weightDistribution w : ℤ) * ((n - w).choose r : ℤ) := by
    rw [hcard_dual, Polynomial.coeff_natCast_mul, Nat.cast_pow,
      ← Polynomial.lcoeff_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_natCast_mul,
      add_comm (1 : Polynomial ℤ) Polynomial.X, Polynomial.coeff_X_add_one_pow]
  have hcoeff_rhs :
      ((∑ j ∈ Finset.range (n + 1),
          ((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
            ((q : Polynomial ℤ) + Polynomial.X) ^ (n - j) * Polynomial.X ^ j).coeff r) =
        (n.choose r : ℤ) * (q : ℤ) ^ (n - r) := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have hrest :
        ∑ j ∈ Finset.Ico 1 (n + 1),
          (((C.euclideanDual : Set (ι → F)).weightDistribution j : Polynomial ℤ) *
            ((q : Polynomial ℤ) + Polynomial.X) ^ (n - j) * Polynomial.X ^ j).coeff r = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      by_cases hjk : j ≤ k
      · rw [hdual_zero j hj.1 hjk]
        simp
      · rw [Polynomial.coeff_mul_X_pow']
        simp [show ¬ j ≤ r by omega]
    rw [hrest, add_zero]
    have hA0 : (C.euclideanDual : Set (ι → F)).weightDistribution 0 = 1 :=
      Set.weightDistribution_zero C.euclideanDual.zero_mem
    rw [hA0, Nat.sub_zero, pow_zero, mul_one, Nat.cast_one, one_mul,
      add_comm (q : Polynomial ℤ) Polynomial.X, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_X_add_C_pow]
    simp [mul_comm]
  rw [hcoeff_lhs, hcoeff_rhs] at hcoeff
  have hpow_split : (q : ℤ) ^ (n - r) = (q : ℤ) ^ (n - k) * (q : ℤ) ^ (k - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow_split] at hcoeff
  have hmul : (q : ℤ) ^ (n - k) *
      ∑ w ∈ Finset.range (n + 1),
        ((C : Set (ι → F)).weightDistribution w : ℤ) * ((n - w).choose r : ℤ) =
      (q : ℤ) ^ (n - k) * ((n.choose r : ℤ) * (q : ℤ) ^ (k - r)) := by
    linarith
  exact mul_left_cancel₀ (pow_ne_zero (n - k) (Nat.cast_ne_zero.mpr hq_pos.ne')) hmul

/-- **MacWilliams-derived closed-form MDS weight distribution**: proved directly from
`mds_binomial_moment_of_macWilliams` by binomial inversion on the MDS binomial moments, giving
both `InformationTheory.mdsWeightCount` and the classical `(q - 1)` alternating form for every
nonzero weight `1 ≤ w ≤ n`. -/
theorem mds_weightDistribution_from_macWilliams {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} (hC : TauCeti.IsMDS C) {w : ℕ}
    (hw1 : 1 ≤ w) (hwn : w ≤ Fintype.card ι) :
    ((C : Set (ι → F)).weightDistribution w : ℤ) =
      InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι)
        (Fintype.card ι - Module.finrank F C + 1) w := by
  set n : ℕ := Fintype.card ι
  set q : ℕ := Fintype.card F
  set k : ℕ := Module.finrank F C
  set d : ℕ := n - k + 1
  have hd_eq : (C : Set (ι → F)).hammingMinDist = d := hC.hammingMinDist_eq
  have hk_le_n : k ≤ n := by
    have hle := hC.finrank_add_hammingMinDist
    have hd1 := one_le_hammingMinDist_of_ne_bot hC.ne_bot
    omega
  have hzero_lt : ∀ u : ℕ, 1 ≤ u → u < d →
      (C : Set (ι → F)).weightDistribution u = 0 := by
    intro u hu1 hud
    by_contra hne
    obtain ⟨x, hx, hxw⟩ :=
      (Set.weightDistribution_ne_zero_iff (C : Set (ι → F)).toFinite).mp hne
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hxw
      omega
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
    omega
  by_cases hdw : d ≤ w
  · simp only [InformationTheory.mdsWeightCount_def, hdw, ↓reduceIte]
    have hmom_s : ∀ s ∈ Finset.Icc d w,
        ∑ u ∈ Finset.Icc d s,
            ((C : Set (ι → F)).weightDistribution u : ℤ) * ((n - u).choose (s - u) : ℤ) =
          (n.choose s : ℤ) * ((q : ℤ) ^ (s - d + 1) - 1) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hsn : s ≤ n := by omega
      have hnr : n - s ≤ k := by omega
      have hmom := mds_binomial_moment_of_macWilliams hC hnr
      have hns_sym : n.choose (n - s) = n.choose s := Nat.choose_symm hsn
      have hkr : k - (n - s) = s - d + 1 := by omega
      rw [hns_sym, hkr] at hmom
      have hsplit :
          ∑ u ∈ Finset.range (n + 1),
              ((C : Set (ι → F)).weightDistribution u : ℤ) * ((n - u).choose (n - s) : ℤ) =
            (n.choose s : ℤ) +
              ∑ u ∈ Finset.Icc d s,
                ((C : Set (ι → F)).weightDistribution u : ℤ) * ((n - u).choose (s - u) : ℤ) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
        have hA0 : (C : Set (ι → F)).weightDistribution 0 = 1 :=
          Set.weightDistribution_zero C.zero_mem
        rw [hA0, Nat.sub_zero, hns_sym, Nat.cast_one, one_mul]
        congr 1
        have hsub : Finset.Icc d s ⊆ Finset.Ico 1 (n + 1) := by
          intro u hu
          rw [Finset.mem_Icc] at hu
          rw [Finset.mem_Ico]
          omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_Icc] at hu
          have hsym : (n - u).choose (n - s) = (n - u).choose (s - u) := by
            have hle_us : n - s ≤ n - u := by omega
            rw [← Nat.choose_symm hle_us]
            congr 1
            omega
          rw [hsym]
        · intro u hu hnot
          rw [Finset.mem_Ico] at hu
          rw [Finset.mem_Icc] at hnot
          by_cases hud : u < d
          · rw [hzero_lt u hu.1 hud, Nat.cast_zero, zero_mul]
          · have hsu : s < u := by omega
            have hlt : n - u < n - s := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      linarith
    have hinv :
        ∑ s ∈ Finset.Icc d w,
            (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
              (∑ u ∈ Finset.Icc d s,
                ((C : Set (ι → F)).weightDistribution u : ℤ) * ((n - u).choose (s - u) : ℤ)) =
          ((C : Set (ι → F)).weightDistribution w : ℤ) := by
      have hswap :
          ∑ s ∈ Finset.Icc d w,
              (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
                (∑ u ∈ Finset.Icc d s,
                  ((C : Set (ι → F)).weightDistribution u : ℤ) * ((n - u).choose (s - u) : ℤ)) =
            ∑ u ∈ Finset.Icc d w,
              ((C : Set (ι → F)).weightDistribution u : ℤ) *
                ∑ s ∈ Finset.Icc u w,
                  (-1 : ℤ) ^ (w - s) *
                    (((n - u).choose (s - u) : ℤ) * ((n - s).choose (w - s) : ℤ)) := by
        simp_rw [Finset.mul_sum]
        have hlhs_filter :
            ∀ s ∈ Finset.Icc d w,
              ∑ u ∈ Finset.Icc d s,
                  (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
                    (((C : Set (ι → F)).weightDistribution u : ℤ) *
                      ((n - u).choose (s - u) : ℤ)) =
                ∑ u ∈ Finset.Icc d w,
                  if u ≤ s then
                    (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
                      (((C : Set (ι → F)).weightDistribution u : ℤ) *
                        ((n - u).choose (s - u) : ℤ))
                  else 0 := by
          intro s hs
          rw [Finset.mem_Icc] at hs
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext u
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega
        rw [Finset.sum_congr rfl hlhs_filter, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_Icc] at hu
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun s _ ↦ by ring
        ext s
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      rw [hswap]
      have hinner : ∀ u ∈ Finset.Icc d w,
          ∑ s ∈ Finset.Icc u w,
              (-1 : ℤ) ^ (w - s) *
                (((n - u).choose (s - u) : ℤ) * ((n - s).choose (w - s) : ℤ)) =
            if u = w then 1 else 0 := by
        intro u hu
        rw [Finset.mem_Icc] at hu
        have hchoose_prod : ∀ s ∈ Finset.Icc u w,
            ((n - u).choose (s - u) : ℤ) * ((n - s).choose (w - s) : ℤ) =
              ((n - u).choose (w - u) : ℤ) * ((w - u).choose (w - s) : ℤ) := by
          intro s hs
          rw [Finset.mem_Icc] at hs
          have h1 : (n - u).choose (w - u) * (w - u).choose (s - u) =
              (n - u).choose (s - u) * (n - u - (s - u)).choose (w - u - (s - u)) :=
            Nat.choose_mul (n := n - u) (k := w - u) (s := s - u) (by omega)
          have h2 : n - u - (s - u) = n - s := by omega
          have h3 : w - u - (s - u) = w - s := by omega
          have h4 : (w - u).choose (s - u) = (w - u).choose (w - s) := by
            rw [← Nat.choose_symm (by omega : s - u ≤ w - u), h3]
          rw [h2, h3, h4] at h1
          exact_mod_cast h1.symm
        calc ∑ s ∈ Finset.Icc u w,
              (-1 : ℤ) ^ (w - s) *
                (((n - u).choose (s - u) : ℤ) * ((n - s).choose (w - s) : ℤ))
            = ∑ s ∈ Finset.Icc u w,
                ((n - u).choose (w - u) : ℤ) *
                  ((-1 : ℤ) ^ (w - s) * ((w - u).choose (w - s) : ℤ)) := by
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              rw [hchoose_prod s hs]
              ring
          _ = ((n - u).choose (w - u) : ℤ) *
                ∑ s ∈ Finset.Icc u w, (-1 : ℤ) ^ (w - s) * ((w - u).choose (w - s) : ℤ) := by
              rw [← Finset.mul_sum]
          _ = ((n - u).choose (w - u) : ℤ) *
                ∑ j ∈ Finset.range (w - u + 1), (-1 : ℤ) ^ j * ((w - u).choose j : ℤ) := by
              congr 1
              refine Finset.sum_bij (fun s _ ↦ w - s) ?_ ?_ ?_ ?_
              · intro s hs
                rw [Finset.mem_Icc] at hs
                rw [Finset.mem_range]
                omega
              · intro s₁ hs₁ s₂ hs₂ heq
                rw [Finset.mem_Icc] at hs₁ hs₂
                omega
              · intro j hj
                rw [Finset.mem_range] at hj
                refine ⟨w - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro s _
                rfl
          _ = if u = w then 1 else 0 := by
              split_ifs with huw
              · subst huw
                simp
              · have halt : ∑ j ∈ Finset.range (w - u + 1),
                    (-1 : ℤ) ^ j * ((w - u).choose j : ℤ) = 0 := by
                  have h := Int.alternating_sum_range_choose_of_ne (by omega : w - u ≠ 0)
                  simpa [mul_comm] using h
                rw [halt, mul_zero]
      have hsum_delta :
          ∑ u ∈ Finset.Icc d w,
              ((C : Set (ι → F)).weightDistribution u : ℤ) *
                (if u = w then 1 else 0) =
            ((C : Set (ι → F)).weightDistribution w : ℤ) := by
        simp [hdw]
      rw [← hsum_delta]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hinner u hu]
    rw [← hinv]
    have hsubst :
        ∑ s ∈ Finset.Icc d w,
            (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
              (∑ u ∈ Finset.Icc d s,
                ((C : Set (ι → F)).weightDistribution u : ℤ) * ((n - u).choose (s - u) : ℤ)) =
          ∑ s ∈ Finset.Icc d w,
            (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
              ((n.choose s : ℤ) * ((q : ℤ) ^ (s - d + 1) - 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [hmom_s s hs]
    rw [hsubst, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ w - s) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨w - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have hchoose : (n.choose s : ℤ) * ((n - s).choose (w - s) : ℤ) =
          (n.choose w : ℤ) * (w.choose (w - s) : ℤ) := by
        have h1 : n.choose w * w.choose s = n.choose s * (n - s).choose (w - s) :=
          Nat.choose_mul (n := n) (k := w) (s := s) hs.2
        have h2 : w.choose s = w.choose (w - s) := (Nat.choose_symm hs.2).symm
        rw [h2] at h1
        exact_mod_cast h1.symm
      have hexp : w - d + 1 - (w - s) = s - d + 1 := by omega
      rw [hexp]
      calc (-1 : ℤ) ^ (w - s) * ((n - s).choose (w - s) : ℤ) *
            ((n.choose s : ℤ) * ((q : ℤ) ^ (s - d + 1) - 1))
          = (-1 : ℤ) ^ (w - s) * ((n.choose s : ℤ) * ((n - s).choose (w - s) : ℤ)) *
              ((q : ℤ) ^ (s - d + 1) - 1) := by ring
        _ = (-1 : ℤ) ^ (w - s) * ((n.choose w : ℤ) * (w.choose (w - s) : ℤ)) *
              ((q : ℤ) ^ (s - d + 1) - 1) := by rw [hchoose]
        _ = (n.choose w : ℤ) *
              ((-1 : ℤ) ^ (w - s) * (w.choose (w - s) : ℤ) * ((q : ℤ) ^ (s - d + 1) - 1)) := by
            ring
  · have hw_lt : w < d := Nat.lt_of_not_ge hdw
    rw [InformationTheory.mdsWeightCount_eq_zero_of_lt q n hw_lt, hzero_lt w hw1 hw_lt,
      Nat.cast_zero]

/-- **MDS duality and exact closed-form weight-distribution bridge**: for any proper MDS linear
code `C : TauCeti.LinearCode F ι` (`TauCeti.IsMDS C`, `C ≠ ⊤`) of length `n = Fintype.card ι` and
dimension `k = Module.finrank F C`, establishes simultaneously:
(1) `C.euclideanDual` is MDS (`TauCeti.IsMDS` and `InformationTheory.CodingBounds.IsMDSCode`),
(2) `Module.finrank F C.euclideanDual = n - k` and
    `(C.euclideanDual : Set (ι → F)).hammingMinDist = k + 1`,
(3) exact closed-form `InformationTheory.mdsWeightCount` weight distributions for both `C` and
    `C.euclideanDual` (derived via MacWilliams), and
(4) exact equality of the weight distribution of the trace-orthogonal additive dual with that of
    `C.euclideanDual`. -/
theorem mds_dual_isMDS_weightDistribution {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod (ringChar F)) F] {C : TauCeti.LinearCode F ι}
    (hC : TauCeti.IsMDS C) (htop : C ≠ ⊤) :
    TauCeti.IsMDS C.euclideanDual ∧
    InformationTheory.CodingBounds.IsMDSCode
      (InformationTheory.CodingBounds.linearCodeFinset C.euclideanDual) ∧
    Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C ∧
    (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C + 1 ∧
    (∀ w, 1 ≤ w → w ≤ Fintype.card ι →
      ((C : Set (ι → F)).weightDistribution w : ℤ) =
        InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι)
          (Fintype.card ι - Module.finrank F C + 1) w) ∧
    (∀ w, 1 ≤ w → w ≤ Fintype.card ι →
      ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) =
        InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι)
          (Module.finrank F C + 1) w) ∧
    (∀ w,
      ((((finiteFieldTraceBilinearModule F).coordinatePower ι).orthogonalComplement
          (linearCodeToAdditiveCode C) : AddSubgroup (ι → F)) :
        Set (ι → F)).weightDistribution w =
        (C.euclideanDual : Set (ι → F)).weightDistribution w) := by
  have hdual_mds : TauCeti.IsMDS C.euclideanDual := hC.euclideanDual htop
  have hdual_finset : InformationTheory.CodingBounds.IsMDSCode
      (InformationTheory.CodingBounds.linearCodeFinset C.euclideanDual) :=
    (InformationTheory.CodingBounds.isMDSCode_linearCodeFinset_iff C.euclideanDual).mpr hdual_mds
  have hdim_add := Submodule.finrank_add_finrank_euclideanDual C
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    omega
  have hdual_dist : (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C + 1 := by
    have hmd := hdual_mds.hammingMinDist_eq
    rw [hdual_dim] at hmd
    omega
  have hdual_sub : Fintype.card ι - Module.finrank F C.euclideanDual + 1 =
      Module.finrank F C + 1 := by
    omega
  refine ⟨hdual_mds, hdual_finset, hdual_dim, hdual_dist,
    fun w hw1 hwn ↦ mds_weightDistribution_from_macWilliams hC hw1 hwn, ?_, ?_⟩
  · intro w hw1 hwn
    have h := mds_weightDistribution_from_macWilliams hdual_mds hw1 hwn
    rwa [hdual_sub] at h
  · intro w
    rw [dualCode_agrees_with_additiveDual, weightDistribution_linearCodeToAdditiveCode]

/-- **Generalized Reed–Solomon MDS & dual weight-distribution bridge**: for injective evaluation
points `α : ι → F`, nonzero column multipliers `v : ι → Fˣ`, and `1 ≤ k < |ι|`, both
`grsCode α v k` and its Euclidean dual `grsCode α (grsDualMultiplier hα v) (|ι| - k)` attain the
Singleton bound and have the exact closed-form `mdsWeightCount` weight distributions. -/
theorem grs_attains_singleton_mds_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod (ringChar F)) F] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) :
    let C := TauCeti.grsCode α v k
    let D := TauCeti.grsCode α (TauCeti.grsDualMultiplier hα v) (Fintype.card ι - k)
    TauCeti.IsMDS C ∧
    InformationTheory.CodingBounds.IsMDSCode (InformationTheory.CodingBounds.linearCodeFinset C) ∧
    C.euclideanDual = D ∧
    TauCeti.IsMDS D ∧
    (∀ w, 1 ≤ w → w ≤ Fintype.card ι →
      ((C : Set (ι → F)).weightDistribution w : ℤ) =
        InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι)
          (Fintype.card ι - k + 1) w) ∧
    (∀ w, 1 ≤ w → w ≤ Fintype.card ι →
      ((D : Set (ι → F)).weightDistribution w : ℤ) =
        InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι) (k + 1) w) := by
  dsimp only
  have hmds : TauCeti.IsMDS (TauCeti.grsCode α v k) :=
    TauCeti.isMDS_grsCode hα v hk1 hkn.le
  have hdim : Module.finrank F (TauCeti.grsCode α v k) = k :=
    TauCeti.finrank_grsCode hα v hkn.le
  have htop : TauCeti.grsCode α v k ≠ ⊤ := by
    intro h
    have hfin := congrArg (fun S : TauCeti.LinearCode F ι ↦ Module.finrank F S) h
    rw [hdim, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    omega
  have hdual_eq : (TauCeti.grsCode α v k).euclideanDual =
      TauCeti.grsCode α (TauCeti.grsDualMultiplier hα v) (Fintype.card ι - k) :=
    TauCeti.euclideanDual_grsCode hα v hkn.le
  obtain ⟨hdual_mds, _, _, _, hwC, hwD, _⟩ := mds_dual_isMDS_weightDistribution hmds htop
  rw [hdim] at hwC hwD
  rw [hdual_eq] at hdual_mds hwD
  exact ⟨hmds, (InformationTheory.CodingBounds.isMDSCode_linearCodeFinset_iff _).mpr hmds,
    hdual_eq, hdual_mds, hwC, hwD⟩

/-- **Reed–Solomon Singleton-attainment & generalized dual bridge**: for injective evaluation
points `α : ι → F` and `1 ≤ k < |ι|`, `TauCeti.reedSolomonCode α k` attains the Singleton bound
in both `TauCeti.IsMDS` and `InformationTheory.CodingBounds.IsMDSCode`, its Euclidean dual is the
generalized Reed–Solomon code `TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (|ι| - k)` (which is
also MDS), and both codes satisfy the exact closed-form `mdsWeightCount` weight distribution. -/
theorem reedSolomon_attains_singleton_mds_bridge {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod (ringChar F)) F] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) :
    let C := TauCeti.reedSolomonCode α k
    let D := TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (Fintype.card ι - k)
    TauCeti.IsMDS C ∧
    InformationTheory.CodingBounds.IsMDSCode (InformationTheory.CodingBounds.linearCodeFinset C) ∧
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1 ∧
    C.euclideanDual = D ∧
    TauCeti.IsMDS D ∧
    (∀ w, 1 ≤ w → w ≤ Fintype.card ι →
      ((C : Set (ι → F)).weightDistribution w : ℤ) =
        InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι)
          (Fintype.card ι - k + 1) w) ∧
    (∀ w, 1 ≤ w → w ≤ Fintype.card ι →
      ((D : Set (ι → F)).weightDistribution w : ℤ) =
        InformationTheory.mdsWeightCount (Fintype.card F) (Fintype.card ι) (k + 1) w) := by
  dsimp only
  have hmds : TauCeti.IsMDS (TauCeti.reedSolomonCode α k) :=
    TauCeti.isMDS_reedSolomonCode hα hk1 hkn.le
  have hdim : Module.finrank F (TauCeti.reedSolomonCode α k) = k :=
    TauCeti.finrank_reedSolomonCode hα hkn.le
  have htop : TauCeti.reedSolomonCode α k ≠ ⊤ := by
    intro h
    have hfin := congrArg (fun S : TauCeti.LinearCode F ι ↦ Module.finrank F S) h
    rw [hdim, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    omega
  have hdual_eq : (TauCeti.reedSolomonCode α k).euclideanDual =
      TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (Fintype.card ι - k) :=
    TauCeti.euclideanDual_reedSolomonCode hα hkn.le
  obtain ⟨hdual_mds, _, _, _, hwC, hwD, _⟩ := mds_dual_isMDS_weightDistribution hmds htop
  rw [hdim] at hwC hwD
  rw [hdual_eq] at hdual_mds hwD
  exact ⟨hmds, (InformationTheory.CodingBounds.isMDSCode_linearCodeFinset_iff _).mpr hmds,
    hmds.finrank_add_hammingMinDist, hdual_eq, hdual_mds, hwC, hwD⟩

end MDSMacWilliamsBridge

/-! ### MacWilliams Krawtchouk Nonnegativity & Delsarte LP Bound Bridge -/

section DelsarteLPBridge

/-- For any finite linear code `C : TauCeti.LinearCode F ι`, the ordered distance count
`TauCeti.codeDistCount (linearCodeFinset C) w` equals `|C| * A_w(C)` by translation invariance
of Hamming distance. -/
theorem codeDistCount_linearCodeFinset {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) (w : ℕ) :
    TauCeti.codeDistCount (InformationTheory.CodingBounds.linearCodeFinset C) w =
      (InformationTheory.CodingBounds.linearCodeFinset C).card *
        (C : Set (ι → F)).weightDistribution w := by
  classical
  set B : Finset (ι → F) := InformationTheory.CodingBounds.linearCodeFinset C
  rw [TauCeti.codeDistCount_def]
  have hslice :
      ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = w).card =
        ∑ x ∈ B, (B.filter fun y ↦ hammingDist x y = w).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hslice]
  have hconst : ∀ x ∈ B, (B.filter fun y ↦ hammingDist x y = w).card =
      (C : Set (ι → F)).weightDistribution w := by
    intro x hx
    have hxC : x ∈ C := (InformationTheory.CodingBounds.mem_linearCodeFinset).mp hx
    have hwd : (C : Set (ι → F)).weightDistribution w =
        (B.filter fun c ↦ hammingNorm c = w).card := by
      rw [Set.weightDistribution_def]
      have hset : ({c : ι → F | c ∈ (C : Set (ι → F)) ∧ hammingNorm c = w} : Set (ι → F)) =
          ((B.filter fun c ↦ hammingNorm c = w : Finset (ι → F)) : Set (ι → F)) := by
        ext c
        simp [B, InformationTheory.CodingBounds.mem_linearCodeFinset]
      change Nat.card ({c : ι → F | c ∈ (C : Set (ι → F)) ∧ hammingNorm c = w} : Set (ι → F)) = _
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hwd]
    refine Finset.card_bij (fun y _ ↦ y - x) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      have hyC : y ∈ C := (InformationTheory.CodingBounds.mem_linearCodeFinset).mp hy.1
      refine ⟨(InformationTheory.CodingBounds.mem_linearCodeFinset).mpr (C.sub_mem hyC hxC), ?_⟩
      rw [← hy.2, hammingDist_eq_hammingNorm, neg_add_eq_sub]
    · intro y₁ _ y₂ _ heq
      exact sub_left_inj.mp heq
    · intro c hc
      rw [Finset.mem_filter] at hc
      have hcC : c ∈ C := (InformationTheory.CodingBounds.mem_linearCodeFinset).mp hc.1
      refine ⟨c + x, Finset.mem_filter.mpr
        ⟨(InformationTheory.CodingBounds.mem_linearCodeFinset).mpr (C.add_mem hcC hxC), ?_⟩,
        add_sub_cancel_right c x⟩
      rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, add_sub_cancel_right, hc.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- **Krawtchouk–MacWilliams identity**: the Krawtchouk transform of the weight distribution of a
linear code `C` equals `|C|` times the dual weight distribution `A_j(C⊥)` (and simultaneously
equals `|C|` times the trace-orthogonal additive dual weight distribution). -/
theorem krawtchouk_sum_weightDistribution_eq_card_mul_dual {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod (ringChar F)) F]
    (C : TauCeti.LinearCode F ι) (j : ℕ) :
    (∑ w ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution w : ℤ) *
          TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w =
      (Nat.card C : ℤ) * ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ)) ∧
    (∑ w ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution w : ℤ) *
          TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w =
      (Nat.card (linearCodeToAdditiveCode C) : ℤ) *
        ((((finiteFieldTraceBilinearModule F).coordinatePower ι).orthogonalComplement
            (linearCodeToAdditiveCode C) : AddSubgroup (ι → F)) :
          Set (ι → F)).weightDistribution j) := by
  have hlin : ∑ w ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution w : ℤ) *
        TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w =
      (Nat.card C : ℤ) * ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) := by
    have h := TauCeti.natCard_mul_weightDistribution_euclideanDual j C
    rw [Nat.card_eq_fintype_card (α := F)] at h
    exact h.symm
  refine ⟨hlin, ?_⟩
  rw [dualCode_agrees_with_additiveDual, weightDistribution_linearCodeToAdditiveCode,
    natCard_linearCodeToAdditiveCode]
  exact hlin

/-- **MacWilliams dual weight nonnegativity**: for every `j : ℕ`, the Krawtchouk transform
`∑_{w=0}^n A_w(C) * K_j(w; q, n)` is nonnegative because it equals `|C| * A_j(C⊥) ≥ 0`. -/
theorem krawtchouk_sum_weightDistribution_nonneg {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) (j : ℕ) :
    (0 : ℤ) ≤ ∑ w ∈ Finset.range (Fintype.card ι + 1),
      ((C : Set (ι → F)).weightDistribution w : ℤ) *
        TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w := by
  have h := (TauCeti.natCard_mul_weightDistribution_euclideanDual j C).symm
  rw [Nat.card_eq_fintype_card (α := F)] at h
  rw [h]
  positivity

/-- **Exact bridge to `KrawtchoukPositivity`**: for any linear code `C`, the distance-count
Krawtchouk sum equals `|C|^2 * A_j(C⊥)`, directly explaining
`TauCeti.sum_codeDistCount_mul_krawtchouk_nonneg` from the MacWilliams identity. -/
theorem krawtchouk_sum_codeDistCount_eq_sq_card_mul_dual {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] (C : TauCeti.LinearCode F ι) (j : ℕ) :
    ∑ w ∈ Finset.range (Fintype.card ι + 1),
        (TauCeti.codeDistCount (InformationTheory.CodingBounds.linearCodeFinset C) w : ℤ) *
          TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w =
      (Nat.card C : ℤ) ^ 2 * ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) := by
  have hmac := (TauCeti.natCard_mul_weightDistribution_euclideanDual j C).symm
  rw [Nat.card_eq_fintype_card (α := F)] at hmac
  calc ∑ w ∈ Finset.range (Fintype.card ι + 1),
        (TauCeti.codeDistCount (InformationTheory.CodingBounds.linearCodeFinset C) w : ℤ) *
          TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w
      = ∑ w ∈ Finset.range (Fintype.card ι + 1),
          (Nat.card C : ℤ) *
            (((C : Set (ι → F)).weightDistribution w : ℤ) *
              TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [codeDistCount_linearCodeFinset,
          InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard, Nat.cast_mul, mul_assoc]
    _ = (Nat.card C : ℤ) *
          ∑ w ∈ Finset.range (Fintype.card ι + 1),
            ((C : Set (ι → F)).weightDistribution w : ℤ) *
              TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w := by
        rw [← Finset.mul_sum]
    _ = (Nat.card C : ℤ) *
          ((Nat.card C : ℤ) * ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ)) := by
        rw [hmac]
    _ = (Nat.card C : ℤ) ^ 2 * ((C.euclideanDual : Set (ι → F)).weightDistribution j : ℤ) := by
        ring

/-- **Delsarte Krawtchouk linear-programming bound directly from MacWilliams dual weight
nonnegativity**: for any finite linear code `C : TauCeti.LinearCode F ι` whose nonzero codewords
have Hamming weight at least `d`, and any LP test coefficients `α : ℕ → ℝ` satisfying `0 < α 0`,
`0 ≤ α j` for `1 ≤ j ≤ n`, and `∑_{j=0}^n α j * K_j(w; q, n) ≤ 0` for all `d ≤ w ≤ n`, we have
`|C| ≤ (∑_{j=0}^n α j * K_j(0; q, n)) / α 0` (proven directly from `|C| * A_j(C⊥) ≥ 0` and
bridged to `InformationTheory.CodingBounds.linearCodeFinset C`). -/
theorem krawtchouk_macWilliams_delsarteLP_bound {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} {d : ℕ} {α : ℕ → ℝ}
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    (hα0 : 0 < α 0)
    (hα_nonneg : ∀ j ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ α j)
    (hpoly : ∀ w ∈ Finset.Icc d (Fintype.card ι),
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w : ℝ) ≤ 0) :
    (Nat.card C : ℝ) ≤
      (∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j 0 : ℝ)) / α 0 ∧
    ((InformationTheory.CodingBounds.linearCodeFinset C).card : ℝ) ≤
      (∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j 0 : ℝ)) / α 0 := by
  set n : ℕ := Fintype.card ι
  set q : ℕ := Fintype.card F
  have hrange : ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range (n + 1), f j = f 0 + ∑ j ∈ Finset.Ico 1 (n + 1), f j := fun f ↦ by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n) f
  let S : ℝ :=
    ∑ j ∈ Finset.range (n + 1), α j *
      ∑ w ∈ Finset.range (n + 1),
        ((C : Set (ι → F)).weightDistribution w : ℝ) * (TauCeti.krawtchouk q n j w : ℝ)
  have hS_lower : α 0 * (Nat.card C : ℝ) ≤ S := by
    have hsplit :
        S = α 0 * ((Nat.card C : ℝ) * ((C.euclideanDual : Set (ι → F)).weightDistribution 0 : ℝ)) +
          ∑ j ∈ Finset.Ico 1 (n + 1), α j *
            ∑ w ∈ Finset.range (n + 1),
              ((C : Set (ι → F)).weightDistribution w : ℝ) * (TauCeti.krawtchouk q n j w : ℝ) := by
      dsimp [S]
      rw [hrange]
      congr 2
      have h0 := (TauCeti.natCard_mul_weightDistribution_euclideanDual 0 C).symm
      rw [Nat.card_eq_fintype_card (α := F)] at h0
      exact_mod_cast h0
    have hA0_dual : ((C.euclideanDual : Set (ι → F)).weightDistribution 0 : ℝ) = 1 := by
      exact_mod_cast Set.weightDistribution_zero C.euclideanDual.zero_mem
    have hrest : 0 ≤ ∑ j ∈ Finset.Ico 1 (n + 1), α j *
        ∑ w ∈ Finset.range (n + 1),
          ((C : Set (ι → F)).weightDistribution w : ℝ) * (TauCeti.krawtchouk q n j w : ℝ) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj.1, Nat.lt_succ_iff.mp hj.2⟩
      have hkr_nonneg : 0 ≤ ∑ w ∈ Finset.range (n + 1),
          ((C : Set (ι → F)).weightDistribution w : ℝ) * (TauCeti.krawtchouk q n j w : ℝ) := by
        exact_mod_cast krawtchouk_sum_weightDistribution_nonneg C j
      exact mul_nonneg (hα_nonneg j hj_mem) hkr_nonneg
    rw [hsplit, hA0_dual, mul_one]
    linarith
  have hS_upper : S ≤ ∑ j ∈ Finset.range (n + 1), α j * (TauCeti.krawtchouk q n j 0 : ℝ) := by
    have hswap :
        S = ∑ w ∈ Finset.range (n + 1),
              ((C : Set (ι → F)).weightDistribution w : ℝ) *
                (∑ j ∈ Finset.range (n + 1), α j * (TauCeti.krawtchouk q n j w : ℝ)) := by
      dsimp [S]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap, hrange]
    have hA0 : ((C : Set (ι → F)).weightDistribution 0 : ℝ) = 1 := by
      exact_mod_cast Set.weightDistribution_zero C.zero_mem
    rw [hA0, one_mul]
    have hrest : ∑ w ∈ Finset.Ico 1 (n + 1),
        ((C : Set (ι → F)).weightDistribution w : ℝ) *
          (∑ j ∈ Finset.range (n + 1), α j * (TauCeti.krawtchouk q n j w : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos fun w hw ↦ ?_
      rw [Finset.mem_Ico] at hw
      by_cases hdw : d ≤ w
      · have hw_mem : w ∈ Finset.Icc d n := Finset.mem_Icc.mpr ⟨hdw, Nat.lt_succ_iff.mp hw.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hpoly w hw_mem)
      · have hzero : (C : Set (ι → F)).weightDistribution w = 0 := by
          by_contra hne
          obtain ⟨c, hc, hcw⟩ :=
            (Set.weightDistribution_ne_zero_iff (C : Set (ι → F)).toFinite).mp hne
          have hc0 : c ≠ 0 := by
            intro h0
            rw [h0, hammingNorm_zero] at hcw
            omega
          have hle := hd c hc hc0
          omega
        rw [hzero, Nat.cast_zero, zero_mul]
    linarith
  have hmain : (Nat.card C : ℝ) ≤
      (∑ j ∈ Finset.range (n + 1), α j * (TauCeti.krawtchouk q n j 0 : ℝ)) / α 0 := by
    rw [le_div_iff₀ hα0]
    linarith
  refine ⟨hmain, ?_⟩
  rwa [InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard]

/-- Minimum-distance corollary of `krawtchouk_macWilliams_delsarteLP_bound` for a nonzero linear
code `C` with `d ≤ (C : Set (ι → F)).hammingMinDist`. -/
theorem krawtchouk_macWilliams_delsarteLP_bound_of_hammingMinDist {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F ι} {d : ℕ} {α : ℕ → ℝ}
    (hd : d ≤ (C : Set (ι → F)).hammingMinDist)
    (hα0 : 0 < α 0)
    (hα_nonneg : ∀ j ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ α j)
    (hpoly : ∀ w ∈ Finset.Icc d (Fintype.card ι),
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j w : ℝ) ≤ 0) :
    (Nat.card C : ℝ) ≤
      (∑ j ∈ Finset.range (Fintype.card ι + 1),
        α j * (TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) j 0 : ℝ)) / α 0 := by
  refine (krawtchouk_macWilliams_delsarteLP_bound ?_ hα0 hα_nonneg hpoly).1
  intro c hc hc0
  exact hd.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0)

end DelsarteLPBridge

/-! ### Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the concrete Reed–Solomon
witness without leaking a global instance. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness on the `[5, 3, 3]_5` Reed–Solomon code over `ZMod 5` and its `[5, 2, 4]_5`
generalized Reed–Solomon dual: verifies MDS Singleton attainment, dual identification, and exact
weight distributions `(1, 0, 0, 40, 40, 44)` and `(1, 0, 0, 0, 20, 4)`. -/
theorem witness_reedSolomon_zmod_five_mds_dual_weightDistribution :
    let C := TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3
    let D := TauCeti.grsCode (id : ZMod 5 → ZMod 5)
      (TauCeti.grsNodalUnit Function.injective_id) 2
    TauCeti.IsMDS C ∧
    C.euclideanDual = D ∧
    TauCeti.IsMDS D ∧
    (C : Set (ZMod 5 → ZMod 5)).weightDistribution 3 = 40 ∧
    (C : Set (ZMod 5 → ZMod 5)).weightDistribution 4 = 40 ∧
    (C : Set (ZMod 5 → ZMod 5)).weightDistribution 5 = 44 ∧
    (D : Set (ZMod 5 → ZMod 5)).weightDistribution 4 = 20 ∧
    (D : Set (ZMod 5 → ZMod 5)).weightDistribution 5 = 4 := by
  let _ := zmodRingCharAlgebra 5
  dsimp only
  obtain ⟨hmds, _, _, hdual, hmdsD, hwC, hwD⟩ :=
    reedSolomon_attains_singleton_mds_bridge (α := (id : ZMod 5 → ZMod 5))
      Function.injective_id (k := 3) (by decide) (by simp)
  have hwC3 : ((TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3 :
      Set (ZMod 5 → ZMod 5)).weightDistribution 3 : ℤ) = 40 := by
    have h := hwC 3 (by decide) (by simp)
    rw [h, ZMod.card, InformationTheory.mdsWeightCount_def]
    decide
  have hwC4 : ((TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3 :
      Set (ZMod 5 → ZMod 5)).weightDistribution 4 : ℤ) = 40 := by
    have h := hwC 4 (by decide) (by simp)
    rw [h, ZMod.card, InformationTheory.mdsWeightCount_def]
    decide
  have hwC5 : ((TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3 :
      Set (ZMod 5 → ZMod 5)).weightDistribution 5 : ℤ) = 44 := by
    have h := hwC 5 (by decide) (by simp)
    rw [h, ZMod.card, InformationTheory.mdsWeightCount_def]
    decide
  have hwD4 : ((TauCeti.grsCode (id : ZMod 5 → ZMod 5)
      (TauCeti.grsNodalUnit Function.injective_id) 2 :
      Set (ZMod 5 → ZMod 5)).weightDistribution 4 : ℤ) = 20 := by
    have h := hwD 4 (by decide) (by simp)
    rw [ZMod.card] at h
    rw [h, InformationTheory.mdsWeightCount_def]
    decide
  have hwD5 : ((TauCeti.grsCode (id : ZMod 5 → ZMod 5)
      (TauCeti.grsNodalUnit Function.injective_id) 2 :
      Set (ZMod 5 → ZMod 5)).weightDistribution 5 : ℤ) = 4 := by
    have h := hwD 5 (by decide) (by simp)
    rw [ZMod.card] at h
    rw [h, InformationTheory.mdsWeightCount_def]
    decide
  exact ⟨hmds, by simpa using hdual, by simpa using hmdsD,
    by exact_mod_cast hwC3, by exact_mod_cast hwC4, by exact_mod_cast hwC5,
    by exact_mod_cast hwD4, by exact_mod_cast hwD5⟩

/-- Tight non-vacuity witness for `krawtchouk_macWilliams_delsarteLP_bound` on the `[4, 2, 3]_3`
ternary tetracode using `α j = if j ≤ 1 then 1 else 0`, which gives `|C| = 9 ≤ 9`. -/
theorem witness_tetracode_krawtchouk_delsarteLP_tight :
    let α : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 0
    Nat.card TauCeti.tetracode = 9 ∧
    (∑ j ∈ Finset.range 5,
      α j * (TauCeti.krawtchouk 3 4 j 0 : ℝ)) / α 0 = 9 ∧
    (Nat.card TauCeti.tetracode : ℝ) ≤
      (∑ j ∈ Finset.range 5,
        α j * (TauCeti.krawtchouk 3 4 j 0 : ℝ)) / α 0 := by
  dsimp only
  set α : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 0
  have hcard : Nat.card TauCeti.tetracode = 9 := by
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard,
      InformationTheory.CodingBounds.card_linearCodeFinset,
      TauCeti.finrank_tetracode]
    simp
  have hkr0 : TauCeti.krawtchouk 3 4 0 0 = 1 := TauCeti.krawtchouk_zero 3 4 0
  have hkr10 : TauCeti.krawtchouk 3 4 1 0 = 8 := by
    simp [TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hkr13 : TauCeti.krawtchouk 3 4 1 3 = -1 := by
    simp [TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hkr14 : TauCeti.krawtchouk 3 4 1 4 = -4 := by
    simp [TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hrhs : (∑ j ∈ Finset.range 5,
      α j * (TauCeti.krawtchouk 3 4 j 0 : ℝ)) / α 0 = 9 := by
    simp [α, Finset.sum_range_succ, hkr0, hkr10]
    norm_num
  have hbound : (Nat.card TauCeti.tetracode : ℝ) ≤
      (∑ j ∈ Finset.range 5, α j * (TauCeti.krawtchouk 3 4 j 0 : ℝ)) / α 0 := by
    have h := krawtchouk_macWilliams_delsarteLP_bound_of_hammingMinDist
      (C := TauCeti.tetracode) (d := 3) (α := α)
      (by rw [TauCeti.hammingMinDist_tetracode])
      (by simp [α])
      (by intro j _; dsimp [α]; split_ifs <;> norm_num)
      (by
        intro w hw
        rw [Finset.mem_Icc] at hw
        have hw' : w = 3 ∨ w = 4 := by
          simp only [Fintype.card_fin] at hw
          omega
        rcases hw' with rfl | rfl
        · simp [α, Finset.sum_range_succ, TauCeti.krawtchouk_zero, hkr13]
        · simp [α, Finset.sum_range_succ, TauCeti.krawtchouk_zero, hkr14])
    simpa [ZMod.card, Fintype.card_fin] using h
  exact ⟨hcard, hrhs, hbound⟩

/-- Tight non-vacuity witness for `krawtchouk_macWilliams_delsarteLP_bound` on the `[3, 2, 2]_2`
binary single parity-check code using `α j = if j ≤ 1 then 1 else 0`, giving `|C| = 4 ≤ 4`. -/
theorem witness_binary_singleParityCheck_delsarteLP_tight :
    let C := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
    let α : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 0
    Nat.card C = 4 ∧
    (∑ j ∈ Finset.range 4,
      α j * (TauCeti.krawtchouk 2 3 j 0 : ℝ)) / α 0 = 4 ∧
    (Nat.card C : ℝ) ≤
      (∑ j ∈ Finset.range 4,
        α j * (TauCeti.krawtchouk 2 3 j 0 : ℝ)) / α 0 := by
  dsimp only
  set C := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
  set α : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 0
  have hcard : Nat.card C = 4 := by
    rw [← InformationTheory.CodingBounds.card_linearCodeFinset_eq_natCard,
      InformationTheory.CodingBounds.card_linearCodeFinset,
      TauCeti.finrank_singleParityCheckCode]
    simp
  have hkr10 : TauCeti.krawtchouk 2 3 1 0 = 3 := by
    simp [TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hkr12 : TauCeti.krawtchouk 2 3 1 2 = -1 := by
    simp [TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hkr13 : TauCeti.krawtchouk 2 3 1 3 = -3 := by
    simp [TauCeti.krawtchouk_def, Finset.sum_range_succ]
  have hrhs : (∑ j ∈ Finset.range 4,
      α j * (TauCeti.krawtchouk 2 3 j 0 : ℝ)) / α 0 = 4 := by
    simp [α, Finset.sum_range_succ, TauCeti.krawtchouk_zero, hkr10]
    norm_num
  have hbound : (Nat.card C : ℝ) ≤
      (∑ j ∈ Finset.range 4, α j * (TauCeti.krawtchouk 2 3 j 0 : ℝ)) / α 0 := by
    have hmin : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
      simp [C]
    have h := krawtchouk_macWilliams_delsarteLP_bound_of_hammingMinDist
      (C := C) (d := 2) (α := α)
      (by omega)
      (by simp [α])
      (by intro j _; dsimp [α]; split_ifs <;> norm_num)
      (by
        intro w hw
        rw [Finset.mem_Icc] at hw
        have hw' : w = 2 ∨ w = 3 := by
          simp only [Fintype.card_fin] at hw
          omega
        rcases hw' with rfl | rfl
        · simp [α, Finset.sum_range_succ, TauCeti.krawtchouk_zero, hkr12]
        · simp [α, Finset.sum_range_succ, TauCeti.krawtchouk_zero, hkr13])
    simpa [ZMod.card, Fintype.card_fin] using h
  exact ⟨hcard, hrhs, hbound⟩

end ConcreteWitnesses

end InformationTheory.CodingInterop
