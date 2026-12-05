module

public import PaperLib.Dynamics.Complex.QuadraticKneading.Coding
public import Mathlib.Data.Finset.Sort

/-!
# Lavaurs' Combinatorial Mandelbrot Pairing and Recursive Structure

Combinatorial construction of the Lavaurs pairing $L = \bigcup_{p \ge 2} L_p$ on minimal-period
angles $S_p \subset (0, 1)$ for `circleMulMap 2`, the wake partial order `WakeLe`, combinatorial
arcs `combinatorialArc`, kneading words `kneadingWord` and `discardedKneadingWord`,
conspicuousness `IsConspicuous`, and parts (1)-(3) of the Lavaurs structure theorem (gap parity,
partition of $S_p$, laminarity, reflection symmetry, and kneading equality $I_a^+(a) = I_b^-(b)$).

## Main declarations
- Minimal-period angles: `PaperLib.Dynamics.minPeriodAngles`,
  `PaperLib.Dynamics.mem_minPeriodAngles_iff`,
  `PaperLib.Dynamics.mem_minPeriodAngles_iff_minimalPeriod`,
  `PaperLib.Dynamics.one_sub_mem_minPeriodAngles_iff`,
  `PaperLib.Dynamics.card_Ioo_floor_ceil_eq_sum_minPeriodAngles`,
  `PaperLib.Dynamics.card_Ioc_floor_floor_eq_sum_minPeriodAngles`.
- Laminarity & pairing: `PaperLib.Dynamics.IsUnlinkedPair`, `PaperLib.Dynamics.IsLaminar`,
  `PaperLib.Dynamics.consecutivePairs`, `PaperLib.Dynamics.lavaursPairingAt`,
  `PaperLib.Dynamics.lavaursPairingLt`, `PaperLib.Dynamics.lavaursPairingLe`,
  `PaperLib.Dynamics.lavaursGap`, `PaperLib.Dynamics.lavaursPairing`,
  `PaperLib.Dynamics.lavaursPeriod`, `PaperLib.Dynamics.WakeLe`,
  `PaperLib.Dynamics.combinatorialArc`, `PaperLib.Dynamics.kneadingWord`,
  `PaperLib.Dynamics.discardedKneadingWord`, `PaperLib.Dynamics.IsConspicuous`.
- Recursive structure (parts (1)-(3)): `PaperLib.Dynamics.even_card_gap_minPeriodAngles`,
  `PaperLib.Dynamics.existsUnique_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.isLaminar_lavaursPairing`,
  `PaperLib.Dynamics.reflect_mem_lavaursPairingAt_iff`,
  `PaperLib.Dynamics.angleCodingPlus_eq_angleCodingMinus_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.smallest_pair_mem_lavaursPairingAt`.

## References
- P. Lavaurs, *Systèmes dynamiques holomorphes : explosion de points périodiques paraboliques*,
  Thèse, Université Paris-Sud, 1989.
- W. Thurston, *On the Geometry and Dynamics of Iterated Rational Maps*, in *Complex Dynamics*,
  A K Peters/CRC Press, 2009, pp. 3–130 (DOI: 10.1201/b10617-3).
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006 (ISBN 978-0-691-12488-9).
- D. Schleicher, *Internal Addresses of the Mandelbrot Set and Galois Groups of Polynomials*,
  Arnold Math. J. 3 (2016), no. 1, 1–35 (DOI: 10.1007/s40598-016-0042-x).
-/

public section

namespace PaperLib.Dynamics
open _root_.Dynamics Function Set

/-! ### Minimal-period angles for the angle-doubling map -/

section MinimalPeriodAngles
/-- Finite set $S_p \subset (0, 1)$ of angles of minimal period $p \ge 2$ under `circleMulMap 2`
(empty for $p < 2$). -/
noncomputable def minPeriodAngles (p : ℕ) : Finset ℝ :=
  if p < 2 then ∅ else ((Finset.Ioo 0 (2 ^ p - 1)).filter fun j ↦
    ∀ q ∈ Finset.Ico 1 p, ¬ (2 ^ p - 1) ∣ j * (2 ^ q - 1)).image
      fun j : ℕ ↦ (j : ℝ) / ((2 : ℝ) ^ p - 1)

lemma minPeriodAngles_def (p : ℕ) : minPeriodAngles p = if p < 2 then ∅ else
    ((Finset.Ioo 0 (2 ^ p - 1)).filter fun j ↦
      ∀ q ∈ Finset.Ico 1 p, ¬ (2 ^ p - 1) ∣ j * (2 ^ q - 1)).image
        fun j : ℕ ↦ (j : ℝ) / ((2 : ℝ) ^ p - 1) := by rfl

@[simp] theorem minPeriodAngles_zero : minPeriodAngles 0 = ∅ := by simp [minPeriodAngles_def]

@[simp] theorem minPeriodAngles_one : minPeriodAngles 1 = ∅ := by simp [minPeriodAngles_def]

theorem minPeriodAngles_lt_two_empty {q : ℕ} (hq : q < 2) : minPeriodAngles q = ∅ := by
  interval_cases q <;> [exact minPeriodAngles_zero; exact minPeriodAngles_one]

private lemma two_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))

private lemma two_pow_sub_one_nat_pos {m : ℕ} (hm : 1 ≤ m) : 0 < 2 ^ m - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

private lemma iterate_circleMulMap_two_coe_eq_self_iff_exists_int {m : ℕ} (θ : ℝ) :
    (circleMulMap 2)^[m] (θ : UnitAddCircle) = (θ : UnitAddCircle) ↔
      ∃ k : ℤ, ((2 : ℝ) ^ m - 1) * θ = k := by
  rw [circleMulMap_iterate, circleMulMap_coe, UnitAddCircle.coe_eq_coe_iff_exists_int_sub]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by push_cast at hk; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by push_cast; linarith⟩⟩

private lemma iterate_circleMulMap_two_coe_eq_self_iff {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (circleMulMap 2)^[m] (θ : UnitAddCircle) = (θ : UnitAddCircle) ↔
      ∃ j : ℕ, 0 < j ∧ j < 2 ^ m - 1 ∧ θ = (j : ℝ) / ((2 : ℝ) ^ m - 1) := by
  rw [iterate_circleMulMap_two_coe_eq_self_iff_exists_int]; have hpow := two_pow_sub_one_pos hm
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, _, _, hθj⟩ ↦ ⟨j, by rw [hθj]; push_cast; field_simp⟩⟩
  have hk0 : 0 < k := by exact_mod_cast (hk ▸ mul_pos hpow hθ.1 : (0 : ℝ) < k)
  have hkm : (k : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith [mul_lt_mul_of_pos_left hθ.2 hpow]
  have hk_lt : k < ((2 ^ m - 1 : ℕ) : ℤ) := by exact_mod_cast hkm
  refine ⟨k.toNat, by omega, by omega, ?_⟩
  rw [show ((k.toNat : ℕ) : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk0.le, ← hk]; field_simp

private lemma minimalPeriod_circleMulMap_two_ne_one {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    minimalPeriod (circleMulMap 2) (θ : UnitAddCircle) ≠ 1 := fun h1 ↦ by
  obtain ⟨j, _, _, _⟩ := (iterate_circleMulMap_two_coe_eq_self_iff le_rfl hθ).mp
    (h1 ▸ iterate_minimalPeriod); omega

private lemma dvd_iff_iterate_eq_self {p q j : ℕ} (hp : 2 ≤ p) :
    (2 ^ p - 1) ∣ j * (2 ^ q - 1) ↔
      (circleMulMap 2)^[q] (((j : ℝ) / ((2 : ℝ) ^ p - 1) : ℝ) : UnitAddCircle) =
        (((j : ℝ) / ((2 : ℝ) ^ p - 1) : ℝ) : UnitAddCircle) := by
  rw [iterate_circleMulMap_two_coe_eq_self_iff_exists_int]
  have hpowp := two_pow_sub_one_pos (by omega : 1 ≤ p)
  have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow; have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hc : ((j * (2 ^ q - 1) : ℕ) : ℝ) = (((2 ^ p - 1) * k : ℕ) : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1p, Nat.cast_sub h1q] at hc
    push_cast at hc ⊢; rw [mul_div_assoc', div_eq_iff hpowp.ne']; linarith
  · have hmul : ((2 : ℝ) ^ q - 1) * j = k * ((2 : ℝ) ^ p - 1) := by
      have h' := congr_arg (· * ((2 : ℝ) ^ p - 1)) hk
      rw [mul_assoc, div_mul_cancel₀ _ hpowp.ne'] at h'; linarith
    have hmulz : (j : ℤ) * ((2 ^ q - 1 : ℕ) : ℤ) = k * ((2 ^ p - 1 : ℕ) : ℤ) := by
      have hr : ((j : ℤ) * ((2 ^ q - 1 : ℕ) : ℤ) : ℝ) = (k * ((2 ^ p - 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; rw [Nat.cast_sub h1q, Nat.cast_sub h1p]; push_cast; linarith
      exact_mod_cast hr
    have hk0 : 0 ≤ k := by
      have : (0 : ℤ) < (2 ^ p - 1 : ℕ) := by exact_mod_cast two_pow_sub_one_nat_pos (by omega)
      nlinarith [Int.natCast_nonneg j, Int.natCast_nonneg (2 ^ q - 1)]
    refine ⟨k.toNat, Int.ofNat.inj ?_⟩
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hk0]; linarith

/-- Explicit image representation of `minPeriodAngles p` for `2 ≤ p`. -/
theorem minPeriodAngles_eq_of_two_le {p : ℕ} (hp : 2 ≤ p) : minPeriodAngles p =
    ((Finset.Ioo 0 (2 ^ p - 1)).filter fun j ↦
      ∀ q ∈ Finset.Ico 1 p, ¬ (2 ^ p - 1) ∣ j * (2 ^ q - 1)).image
      fun j : ℕ ↦ (j : ℝ) / ((2 : ℝ) ^ p - 1) := by
  rw [minPeriodAngles_def]; split_ifs <;> [omega; rfl]

/-- Characterization of $S_p$ as angles in $(0, 1)$ of exact minimal period $p \ge 2$ under
`circleMulMap 2`. -/
theorem mem_minPeriodAngles_iff {p : ℕ} {θ : ℝ} : θ ∈ minPeriodAngles p ↔ 2 ≤ p ∧
    θ ∈ Ioo (0 : ℝ) 1 ∧ (circleMulMap 2)^[p] (θ : UnitAddCircle) = (θ : UnitAddCircle) ∧
      ∀ q, 1 ≤ q → q < p → (circleMulMap 2)^[q] (θ : UnitAddCircle) ≠ (θ : UnitAddCircle) := by
  by_cases hp : p < 2
  · rw [minPeriodAngles_lt_two_empty hp]; simp only [Finset.notMem_empty, false_iff, not_and]; omega
  have hp2 : 2 ≤ p := not_lt.mp hp; have hpow := two_pow_sub_one_pos (by omega : 1 ≤ p)
  rw [minPeriodAngles_eq_of_two_le hp2, Finset.mem_image]; constructor
  · rintro ⟨j, hj, rfl⟩; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico] at hj
    have hjlt : (j : ℝ) < (2 : ℝ) ^ p - 1 := by
      have hlt : (j : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hj.1.2
      rw [Nat.cast_sub Nat.one_le_two_pow] at hlt; simpa using hlt
    have h01 : (j : ℝ) / ((2 : ℝ) ^ p - 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast hj.1.1) hpow, (div_lt_one hpow).mpr hjlt⟩
    exact ⟨hp2, h01, (iterate_circleMulMap_two_coe_eq_self_iff (by omega) h01).mpr
      ⟨j, hj.1.1, hj.1.2, rfl⟩,
      fun q hq1 hqp ↦ (dvd_iff_iterate_eq_self hp2).not.mp (hj.2 q ⟨hq1, hqp⟩)⟩
  · rintro ⟨_, hθ, hfp, hmin⟩
    obtain ⟨j, hj0, hjp, hj⟩ := (iterate_circleMulMap_two_coe_eq_self_iff (by omega) hθ).mp hfp
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj0, hjp⟩, fun q hq ↦ ?_⟩, hj.symm⟩
    rw [Finset.mem_Ico] at hq
    exact (dvd_iff_iterate_eq_self hp2).not.mpr (hj ▸ hmin q hq.1 hq.2)

/-- Membership in `minPeriodAngles p` is equivalent to $2 \le p$, $\theta \in (0, 1)$, and
`Function.minimalPeriod (circleMulMap 2) (θ : UnitAddCircle) = p`. -/
theorem mem_minPeriodAngles_iff_minimalPeriod {p : ℕ} {θ : ℝ} : θ ∈ minPeriodAngles p ↔
    2 ≤ p ∧ θ ∈ Ioo (0 : ℝ) 1 ∧ minimalPeriod (circleMulMap 2) (θ : UnitAddCircle) = p := by
  rw [mem_minPeriodAngles_iff]; constructor
  · rintro ⟨hp, hθ, hfp, hmin⟩
    refine ⟨hp, hθ, le_antisymm (IsPeriodicPt.minimalPeriod_le (by omega) hfp) ?_⟩
    by_contra hlt; exact hmin _ (minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨p, by omega, hfp⟩)
      (lt_of_not_ge hlt) iterate_minimalPeriod
  · rintro ⟨hp, hθ, hmp⟩; exact ⟨hp, hθ, hmp ▸ iterate_minimalPeriod,
      fun q hq1 _ hq ↦ by have := IsPeriodicPt.minimalPeriod_le hq1 hq; omega⟩

/-- Distinct periods give disjoint minimal-period angle sets. -/
theorem pairwiseDisjoint_minPeriodAngles {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) :
    Disjoint (minPeriodAngles p₁) (minPeriodAngles p₂) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
  hne ((mem_minPeriodAngles_iff_minimalPeriod.mp h₁).2.2.symm.trans
    (mem_minPeriodAngles_iff_minimalPeriod.mp h₂).2.2)

private lemma coe_one_sub_unitAddCircle (θ : ℝ) :
    ((1 - θ : ℝ) : UnitAddCircle) = -(θ : UnitAddCircle) := by
  rw [show (1 - θ : ℝ) = -θ + (1 : ℤ) by ring, UnitAddCircle.coe_add_int]; rfl

private lemma iterate_circleMulMap_two_one_sub (k : ℕ) (θ : ℝ) :
    (circleMulMap 2)^[k] ((1 - θ : ℝ) : UnitAddCircle) =
      -((circleMulMap 2)^[k] (θ : UnitAddCircle)) := by
  rw [circleMulMap_iterate, coe_one_sub_unitAddCircle, circleMulMap_neg]

/-- Reflection invariance of minimal-period angles: $1 - \theta \in S_p \iff \theta \in S_p$. -/
@[simp] theorem one_sub_mem_minPeriodAngles_iff {p : ℕ} {θ : ℝ} :
    1 - θ ∈ minPeriodAngles p ↔ θ ∈ minPeriodAngles p := by
  have key : ∀ α : ℝ, 1 - α ∈ minPeriodAngles p → α ∈ minPeriodAngles p := fun α hα ↦ by
    rw [mem_minPeriodAngles_iff] at hα ⊢
    refine ⟨hα.1, ⟨by linarith [hα.2.1.2], by linarith [hα.2.1.1]⟩, ?_, fun q hq1 hqp hq ↦ ?_⟩
    · have h := hα.2.2.1; rw [iterate_circleMulMap_two_one_sub, coe_one_sub_unitAddCircle] at h
      exact neg_inj.mp h
    · apply hα.2.2.2 q hq1 hqp; rw [iterate_circleMulMap_two_one_sub, hq, coe_one_sub_unitAddCircle]
  exact ⟨key θ, fun h ↦ key (1 - θ) (by simpa using h)⟩

/-- The image of $S_p$ under $\theta \mapsto 1 - \theta$ equals $S_p$. -/
@[simp] theorem image_one_sub_minPeriodAngles (p : ℕ) :
    (minPeriodAngles p).image (1 - ·) = minPeriodAngles p := by
  ext θ; simp only [Finset.mem_image]
  exact ⟨fun ⟨α, hα, heq⟩ ↦ heq ▸ one_sub_mem_minPeriodAngles_iff.mpr hα,
    fun hθ ↦ ⟨1 - θ, one_sub_mem_minPeriodAngles_iff.mpr hθ, by ring⟩⟩

private lemma injective_div_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Injective (fun j : ℤ ↦ (j : ℝ) / ((2 : ℝ) ^ m - 1)) := fun _ _ h ↦
  Int.cast_injective ((div_left_inj₀ (two_pow_sub_one_pos hm).ne').mp h)

private lemma card_image_biUnion_minPeriodAngles {m : ℕ} (hm : 1 ≤ m) {S : Finset ℤ}
    {I : Set ℝ} [DecidablePred (· ∈ I)] (hI : I ⊆ Ioo (0 : ℝ) 1)
    (hmem : ∀ j : ℤ, j ∈ S ↔ (j : ℝ) / ((2 : ℝ) ^ m - 1) ∈ I) :
    S.card = ∑ q ∈ (Nat.divisors m).filter (2 ≤ ·), ((minPeriodAngles q).filter (· ∈ I)).card := by
  have hpow := two_pow_sub_one_pos hm
  have himg : S.image (fun j : ℤ ↦ (j : ℝ) / ((2 : ℝ) ^ m - 1)) =
      ((Nat.divisors m).filter (2 ≤ ·)).biUnion (fun q ↦ (minPeriodAngles q).filter (· ∈ I)) := by
    ext θ; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨j, hj, rfl⟩; have hjI := (hmem j).mp hj; have hθ01 := hI hjI
      have hper : IsPeriodicPt (circleMulMap 2) m
          (((j : ℝ) / ((2 : ℝ) ^ m - 1) : ℝ) : UnitAddCircle) :=
        (iterate_circleMulMap_two_coe_eq_self_iff_exists_int _).mpr ⟨j, mul_div_cancel₀ _ hpow.ne'⟩
      set q := minimalPeriod (circleMulMap 2) (((j : ℝ) / ((2 : ℝ) ^ m - 1) : ℝ) : UnitAddCircle)
      have hqm := IsPeriodicPt.minimalPeriod_dvd hper
      have hq_pos := minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨m, by omega, hper⟩
      have hq_ne1 := minimalPeriod_circleMulMap_two_ne_one hθ01
      exact ⟨q, ⟨⟨hqm, by omega⟩, by omega⟩,
        mem_minPeriodAngles_iff_minimalPeriod.mpr ⟨by omega, hθ01, rfl⟩, hjI⟩
    · rintro ⟨q, ⟨⟨hqm, _⟩, _⟩, hqmem, hθI⟩; rw [mem_minPeriodAngles_iff] at hqmem
      obtain ⟨t, rfl⟩ := hqm
      have hper : (circleMulMap 2)^[q * t] (θ : UnitAddCircle) = (θ : UnitAddCircle) := by
        have hp : IsPeriodicPt (circleMulMap 2) q (θ : UnitAddCircle) := hqmem.2.2.1
        rw [mul_comm, iterate_mul]; exact (hp.iterate t).eq
      obtain ⟨j, _, _, hj⟩ := (iterate_circleMulMap_two_coe_eq_self_iff hm hqmem.2.1).mp hper
      exact ⟨(j : ℤ), (hmem j).mpr (hj ▸ hθI), hj.symm⟩
  rw [← Finset.card_image_of_injective _ (injective_div_two_pow_sub_one hm), himg,
    Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ (pairwiseDisjoint_minPeriodAngles hne).mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)

/-- Exact cardinality decomposition for fixed points of `(circleMulMap 2)^[m]` in
$(u, v) \subseteq (0, 1)$. -/
theorem card_Ioo_floor_ceil_eq_sum_minPeriodAngles {m : ℕ} (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    (Finset.Ioo ⌊((2 : ℝ) ^ m - 1) * u⌋ ⌈((2 : ℝ) ^ m - 1) * v⌉).card =
      ∑ q ∈ (Nat.divisors m).filter (2 ≤ ·), ((minPeriodAngles q).filter (· ∈ Ioo u v)).card :=
  card_image_biUnion_minPeriodAngles hm (fun _ h ↦ ⟨hu.trans_lt h.1, h.2.trans_le hv⟩) fun j ↦ by
    have hpow := two_pow_sub_one_pos hm
    simp only [mem_Ioo_floor_ceil_iff, mem_Ioo, lt_div_iff₀ hpow, div_lt_iff₀ hpow]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩

/-- Exact cardinality decomposition for fixed points of `(circleMulMap 2)^[m]` in $(u, v]$ with
$0 \le u$ and $v < 1$. -/
theorem card_Ioc_floor_floor_eq_sum_minPeriodAngles {m : ℕ} (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v < 1) :
    (Finset.Ioc ⌊((2 : ℝ) ^ m - 1) * u⌋ ⌊((2 : ℝ) ^ m - 1) * v⌋).card =
      ∑ q ∈ (Nat.divisors m).filter (2 ≤ ·), ((minPeriodAngles q).filter (· ∈ Ioc u v)).card :=
  card_image_biUnion_minPeriodAngles hm (fun _ h ↦ ⟨hu.trans_lt h.1, h.2.trans_lt hv⟩) fun j ↦ by
    have hpow := two_pow_sub_one_pos hm
    simp only [mem_Ioc_floor_floor_iff, mem_Ioc, lt_div_iff₀ hpow, div_le_iff₀ hpow]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩

private lemma small_div_two_pow_sub_one_mem_minPeriodAngles {p k : ℕ} (hp : 2 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : (k : ℝ) / ((2 : ℝ) ^ p - 1) ∈ minPeriodAngles p := by
  rw [minPeriodAngles_eq_of_two_le hp, Finset.mem_image]
  have h4 : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  refine ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨by positivity, Nat.lt_sub_of_add_lt (by omega)⟩, fun q hq hdvd ↦ ?_⟩, rfl⟩
  rw [Finset.mem_Ico] at hq
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (two_pow_sub_one_nat_pos hq.1)) hdvd
  have hpow : 2 ^ (q + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hq.2
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow; rw [pow_succ'] at hpow
  have hmul : k * (2 ^ q - 1) ≤ 2 * (2 ^ q - 1) := Nat.mul_le_mul_right _ hk2; omega

/-- The smallest angle in $S_p$ ($p \ge 2$) is $1 / (2^p - 1)$. -/
theorem inv_two_pow_sub_one_mem_minPeriodAngles {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℝ) / ((2 : ℝ) ^ p - 1) ∈ minPeriodAngles p := by
  simpa using small_div_two_pow_sub_one_mem_minPeriodAngles hp le_rfl (by omega)

/-- The second smallest angle in $S_p$ ($p \ge 2$) is $2 / (2^p - 1)$. -/
theorem two_div_two_pow_sub_one_mem_minPeriodAngles {p : ℕ} (hp : 2 ≤ p) :
    (2 : ℝ) / ((2 : ℝ) ^ p - 1) ∈ minPeriodAngles p := by
  simpa using small_div_two_pow_sub_one_mem_minPeriodAngles hp (by omega) le_rfl

/-- Every $\theta \in S_p$ ($p \ge 2$) satisfies $1 / (2^p - 1) \le \theta$. -/
theorem inv_two_pow_sub_one_le_of_mem_minPeriodAngles {p : ℕ} (hp : 2 ≤ p) {θ : ℝ}
    (hθ : θ ∈ minPeriodAngles p) : (1 : ℝ) / ((2 : ℝ) ^ p - 1) ≤ θ := by
  rw [minPeriodAngles_eq_of_two_le hp, Finset.mem_image] at hθ; obtain ⟨j, hj, rfl⟩ := hθ
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ioo.mp
    (Finset.mem_filter.mp hj).1).1) (two_pow_sub_one_pos (by omega)).le
end MinimalPeriodAngles

/-! ### Laminarity and consecutive linear-order pairing -/

section LaminarityAndConsecutivePairs
/-- Two chords $(c, d)$ and $(u, v)$ are unlinked if their closed intervals are disjoint or one is
strictly nested inside the open interior of the other. -/
@[expose] def IsUnlinkedPair (p₁ p₂ : ℝ × ℝ) : Prop :=
  Disjoint (Icc p₁.1 p₁.2) (Icc p₂.1 p₂.2) ∨
    Icc p₁.1 p₁.2 ⊆ Ioo p₂.1 p₂.2 ∨ Icc p₂.1 p₂.2 ⊆ Ioo p₁.1 p₁.2

lemma isUnlinkedPair_def (p₁ p₂ : ℝ × ℝ) : IsUnlinkedPair p₁ p₂ =
    (Disjoint (Icc p₁.1 p₁.2) (Icc p₂.1 p₂.2) ∨
      Icc p₁.1 p₁.2 ⊆ Ioo p₂.1 p₂.2 ∨ Icc p₂.1 p₂.2 ⊆ Ioo p₁.1 p₁.2) := by rfl

@[simp, grind =] lemma isUnlinkedPair_iff (p₁ p₂ : ℝ × ℝ) : IsUnlinkedPair p₁ p₂ ↔
    Disjoint (Icc p₁.1 p₁.2) (Icc p₂.1 p₂.2) ∨
      Icc p₁.1 p₁.2 ⊆ Ioo p₂.1 p₂.2 ∨ Icc p₂.1 p₂.2 ⊆ Ioo p₁.1 p₁.2 := Iff.rfl

theorem IsUnlinkedPair.symm {p₁ p₂ : ℝ × ℝ} (h : IsUnlinkedPair p₁ p₂) : IsUnlinkedPair p₂ p₁ := by
  rcases h with h | h | h; exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]

/-- Endpoint inequality characterization of `IsUnlinkedPair` for nonempty intervals. -/
theorem isUnlinkedPair_iff_lt {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsUnlinkedPair (a, b) (c, d) ↔ (b < c ∨ d < a) ∨ (c < a ∧ b < d) ∨ (a < c ∧ d < b) := by
  have hdisj : Disjoint (Icc a b) (Icc c d) ↔ b < c ∨ d < a :=
    ⟨fun hd ↦ by_contradiction fun hn ↦
      disjoint_left.mp hd ⟨le_max_left a c, max_le hab (not_lt.mp fun h ↦ hn (Or.inl h))⟩
        ⟨le_max_right a c, max_le (not_lt.mp fun h ↦ hn (Or.inr h)) hcd⟩,
      fun h ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hsub : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ ≤ v₁ → (Icc u₁ v₁ ⊆ Ioo u₂ v₂ ↔ u₂ < u₁ ∧ v₁ < v₂) :=
    fun huv ↦ ⟨fun h ↦ ⟨(h ⟨le_rfl, huv⟩).1, (h ⟨huv, le_rfl⟩).2⟩,
      fun ⟨h1, h2⟩ _ hx ↦ ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩⟩
  rw [isUnlinkedPair_iff, hdisj, hsub hab, hsub hcd]

/-- Reflection $(a, b) \mapsto (1 - b, 1 - a)$ preserves `IsUnlinkedPair`. -/
theorem isUnlinkedPair_reflect_iff (a b c d : ℝ) :
    IsUnlinkedPair (1 - b, 1 - a) (1 - d, 1 - c) ↔ IsUnlinkedPair (a, b) (c, d) := by
  have himg : ∀ u v : ℝ, Icc (1 - v) (1 - u) = (1 - ·) '' Icc u v := fun u v ↦ by
    ext x; simp only [mem_image, mem_Icc]
    exact ⟨fun _ ↦ ⟨1 - x, by constructor <;> linarith, by ring⟩,
      fun ⟨_, _, _⟩ ↦ by constructor <;> linarith⟩
  have himg_oo : ∀ u v : ℝ, Ioo (1 - v) (1 - u) = (1 - ·) '' Ioo u v := fun u v ↦ by
    ext x; simp only [mem_image, mem_Ioo]
    exact ⟨fun _ ↦ ⟨1 - x, by constructor <;> linarith, by ring⟩,
      fun ⟨_, _, _⟩ ↦ by constructor <;> linarith⟩
  have hinj : Injective (fun x : ℝ ↦ 1 - x) := fun _ _ h ↦ by linarith
  simp only [isUnlinkedPair_iff, himg, himg_oo, disjoint_image_iff hinj,
    image_subset_image_iff hinj]

/-- A collection of chords is laminar if any two distinct chords are unlinked. -/
@[expose] def IsLaminar (C : Set (ℝ × ℝ)) : Prop :=
  ∀ p₁ ∈ C, ∀ p₂ ∈ C, p₁ ≠ p₂ → IsUnlinkedPair p₁ p₂

lemma isLaminar_def (C : Set (ℝ × ℝ)) :
    IsLaminar C = (∀ p₁ ∈ C, ∀ p₂ ∈ C, p₁ ≠ p₂ → IsUnlinkedPair p₁ p₂) := by rfl

@[grind =] lemma isLaminar_iff (C : Set (ℝ × ℝ)) :
    IsLaminar C ↔ ∀ p₁ ∈ C, ∀ p₂ ∈ C, p₁ ≠ p₂ → IsUnlinkedPair p₁ p₂ := Iff.rfl

theorem IsLaminar.mono {C₁ C₂ : Set (ℝ × ℝ)} (hsub : C₁ ⊆ C₂) (h : IsLaminar C₂) :
    IsLaminar C₁ := fun p₁ hp₁ p₂ hp₂ ↦ h p₁ (hsub hp₁) p₂ (hsub hp₂)

/-- Consecutive pairing of `[x₁, x₂, ..., x_{2m}]` into `{(x₁, x₂), ..., (x_{2m-1}, x_{2m})}`. -/
@[expose] noncomputable def consecutivePairs : List ℝ → Finset (ℝ × ℝ)
  | a :: b :: t => insert (a, b) (consecutivePairs t)
  | _ => ∅

@[simp, grind =] lemma consecutivePairs_nil : consecutivePairs [] = ∅ := by rfl

@[simp, grind =] lemma consecutivePairs_singleton (a : ℝ) : consecutivePairs [a] = ∅ := by rfl

@[simp, grind =] lemma consecutivePairs_cons_cons (a b : ℝ) (t : List ℝ) :
    consecutivePairs (a :: b :: t) = insert (a, b) (consecutivePairs t) := by rfl

private lemma even_tail {α : Type*} {x y : α} {t : List α} (h : Even (x :: y :: t).length) :
    Even t.length := by simpa [Nat.even_add] using h

private lemma consecutivePairs_append_of_even : ∀ {l₁ l₂ : List ℝ}, Even l₁.length →
    consecutivePairs (l₁ ++ l₂) = consecutivePairs l₁ ∪ consecutivePairs l₂
  | [], _, _ => by simp
  | [_], _, h => by simp at h
  | _ :: _ :: _, _, h => by simp only [List.cons_append, consecutivePairs_cons_cons,
      consecutivePairs_append_of_even (even_tail h), Finset.insert_union]

/-- Every consecutive pair has both endpoints in the underlying list. -/
theorem mem_consecutivePairs_mem_endpoints :
    ∀ {l : List ℝ} {ab : ℝ × ℝ}, ab ∈ consecutivePairs l → ab.1 ∈ l ∧ ab.2 ∈ l
  | _ :: _ :: _, _, h => by
    rcases Finset.mem_insert.mp h with rfl | ht
    · exact ⟨by simp, by simp⟩
    · have := mem_consecutivePairs_mem_endpoints ht; exact ⟨by simp [this.1], by simp [this.2]⟩

private lemma mem_consecutivePairs_lt :
    ∀ {l : List ℝ} (_ : l.Pairwise (· < ·)) {ab : ℝ × ℝ}, ab ∈ consecutivePairs l → ab.1 < ab.2
  | _ :: y :: _, hl, _, h => by
    simp only [List.pairwise_cons] at hl; rcases Finset.mem_insert.mp h with rfl | ht
    exacts [hl.1 y (by simp), mem_consecutivePairs_lt hl.2.2 ht]

/-- No element of a strictly increasing list lies strictly between a consecutive pair. -/
theorem no_between_of_mem_consecutivePairs :
    ∀ {l : List ℝ} (_ : l.Pairwise (· < ·)) {ab : ℝ × ℝ},
      ab ∈ consecutivePairs l → ∀ z ∈ l, ¬ (ab.1 < z ∧ z < ab.2)
  | _ :: y :: _, hl, _, h, z, hz => by
    simp only [List.pairwise_cons, List.mem_cons] at hl hz
    rcases Finset.mem_insert.mp h with rfl | ht
    · rcases hz with rfl | rfl | hzt
      exacts [fun ⟨h1, _⟩ ↦ lt_irrefl _ h1, fun ⟨_, h2⟩ ↦ lt_irrefl _ h2,
        fun ⟨_, h2⟩ ↦ ((hl.2.1 z hzt).trans h2).false]
    · have h1 := (mem_consecutivePairs_mem_endpoints ht).1
      rcases hz with rfl | rfl | hzt
      exacts [fun ⟨h', _⟩ ↦ ((hl.1 y (by simp)).trans ((hl.2.1 _ h1).trans h')).false,
        fun ⟨h', _⟩ ↦ ((hl.2.1 _ h1).trans h').false,
        no_between_of_mem_consecutivePairs hl.2.2 ht z hzt]

private lemma disjoint_of_mem_consecutivePairs :
    ∀ {l : List ℝ} (_ : l.Pairwise (· < ·)) {p₁ p₂ : ℝ × ℝ},
      p₁ ∈ consecutivePairs l → p₂ ∈ consecutivePairs l → p₁ ≠ p₂ → p₁.2 < p₂.1 ∨ p₂.2 < p₁.1
  | _ :: _ :: _, hl, p₁, p₂, h₁, h₂, hne => by
    simp only [List.pairwise_cons] at hl
    rcases Finset.mem_insert.mp h₁ with rfl | ht₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | ht₂
    exacts [absurd rfl hne, Or.inl (hl.2.1 p₂.1 (mem_consecutivePairs_mem_endpoints ht₂).1),
      Or.inr (hl.2.1 p₁.1 (mem_consecutivePairs_mem_endpoints ht₁).1),
      disjoint_of_mem_consecutivePairs hl.2.2 ht₁ ht₂ hne]

private lemma existsUnique_mem_consecutivePairs_of_even :
    ∀ {l : List ℝ} (_ : l.Pairwise (· < ·)) (_ : Even l.length) {z : ℝ} (_ : z ∈ l),
      ∃! ab ∈ consecutivePairs l, z = ab.1 ∨ z = ab.2
  | [_], _, hev, _, _ => by simp at hev
  | x :: y :: t, hl, hev, z, hz => by
    simp only [List.pairwise_cons, List.mem_cons] at hl hz; have hxy := hl.1 y (by simp)
    rcases hz with rfl | rfl | hzt
    · refine ⟨(z, y), ⟨Finset.mem_insert_self _ _, Or.inl rfl⟩, fun ab ⟨hab, heq⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hab with rfl | ht; · rfl
      have h1 := mem_consecutivePairs_mem_endpoints ht
      exact absurd h1.1 (by rcases heq with rfl | rfl <;> linarith [hl.2.1 _ h1.1, hl.2.1 _ h1.2])
    · refine ⟨(x, z), ⟨Finset.mem_insert_self _ _, Or.inr rfl⟩, fun ab ⟨hab, heq⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hab with rfl | ht; · rfl
      have h1 := mem_consecutivePairs_mem_endpoints ht
      exact absurd h1.1 (by rcases heq with rfl | rfl <;> linarith [hl.2.1 _ h1.1, hl.2.1 _ h1.2])
    · obtain ⟨ab, ⟨hab, heq⟩, huniq⟩ :=
        existsUnique_mem_consecutivePairs_of_even hl.2.2 (even_tail hev) hzt
      refine ⟨ab, ⟨Finset.mem_insert_of_mem hab, heq⟩, fun cd ⟨hcd, heqcd⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hcd with rfl | hcdt
      · exact absurd hzt (by rcases heqcd with rfl | rfl <;> linarith [hl.2.1 _ hzt])
      · exact huniq cd ⟨hcdt, heqcd⟩

private lemma consecutivePairs_reverse_map_one_sub : ∀ {l : List ℝ} (_ : Even l.length),
    consecutivePairs (l.reverse.map (1 - ·)) =
      (consecutivePairs l).image (fun p : ℝ × ℝ ↦ (1 - p.2, 1 - p.1))
  | [], _ => by simp
  | [_], h => by simp at h
  | _ :: _ :: t, h => by
    have hrev : Even (t.reverse.map (1 - ·)).length := by simpa using even_tail h
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.map_append, consecutivePairs_append_of_even hrev,
      consecutivePairs_reverse_map_one_sub (even_tail h)]
    simp [Finset.image_insert, Finset.union_comm]

/-- A sorted `Finset ℝ` list is strictly increasing. -/
theorem pairwise_lt_sort (s : Finset ℝ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private lemma sort_image_one_sub (s : Finset ℝ) :
    ((s.image (1 - ·)).sort (· ≤ ·)) = (s.sort (· ≤ ·)).reverse.map (1 - ·) := by
  have hs := Finset.sortedLT_sort s
  have hrev : ((s.sort (· ≤ ·)).reverse.map (1 - ·)).SortedLT := by
    rw [List.sortedLT_iff_pairwise] at hs ⊢
    exact List.pairwise_map.mpr (hs.reverse.imp fun h ↦ by linarith)
  refine (Finset.sortedLT_sort _).eq_of_mem_iff hrev fun x ↦ ?_
  simp only [Finset.mem_sort, Finset.mem_image, List.mem_map, List.mem_reverse]
end LaminarityAndConsecutivePairs

/-! ### Lavaurs pairing, wake partial order, kneading words, and conspicuousness -/

section LavaursPairingDefs
/-- Lavaurs pairing $L_p$ at period $p \ge 2$ (empty for $p < 2$). -/
noncomputable def lavaursPairingAt (p : ℕ) : Finset (ℝ × ℝ) :=
  if p < 2 then ∅ else
    let prev : Finset (ℝ × ℝ) :=
      (Finset.Ico 2 p).biUnion fun q ↦ if _ : q < p then lavaursPairingAt q else ∅
    (minPeriodAngles p).biUnion fun x ↦ consecutivePairs (((minPeriodAngles p).filter fun y ↦
      ∀ cd ∈ prev, decide (cd.1 < x ∧ x < cd.2) = decide (cd.1 < y ∧ y < cd.2)).sort (· ≤ ·))
termination_by p

@[simp] theorem lavaursPairingAt_zero : lavaursPairingAt 0 = ∅ := by rw [lavaursPairingAt]; simp

@[simp] theorem lavaursPairingAt_one : lavaursPairingAt 1 = ∅ := by rw [lavaursPairingAt]; simp

theorem lavaursPairingAt_lt_two_empty {q : ℕ} (hq : q < 2) : lavaursPairingAt q = ∅ := by
  interval_cases q <;> [exact lavaursPairingAt_zero; exact lavaursPairingAt_one]

/-- Union $L_{<p} = \bigcup_{2 \le q < p} L_q$. -/
noncomputable def lavaursPairingLt (p : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Ico 2 p).biUnion lavaursPairingAt

lemma lavaursPairingLt_def (p : ℕ) :
    lavaursPairingLt p = (Finset.Ico 2 p).biUnion lavaursPairingAt := by rfl

@[grind =] theorem mem_lavaursPairingLt_iff (p : ℕ) (H : ℝ × ℝ) :
    H ∈ lavaursPairingLt p ↔ ∃ q ∈ Finset.Ico 2 p, H ∈ lavaursPairingAt q := by
  simp [lavaursPairingLt_def]

/-- Union $L_{\le p} = \bigcup_{2 \le q \le p} L_q$. -/
noncomputable def lavaursPairingLe (p : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Icc 2 p).biUnion lavaursPairingAt

lemma lavaursPairingLe_def (p : ℕ) :
    lavaursPairingLe p = (Finset.Icc 2 p).biUnion lavaursPairingAt := by rfl

@[grind =] theorem mem_lavaursPairingLe_iff (p : ℕ) (H : ℝ × ℝ) :
    H ∈ lavaursPairingLe p ↔ ∃ q ∈ Finset.Icc 2 p, H ∈ lavaursPairingAt q := by
  simp [lavaursPairingLe_def]

theorem lavaursPairingLt_eq_le_sub_one (p : ℕ) :
    lavaursPairingLt p = lavaursPairingLe (p - 1) := by
  ext cd; simp only [mem_lavaursPairingLt_iff, mem_lavaursPairingLe_iff, Finset.mem_Ico,
    Finset.mem_Icc]
  exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, ⟨hq.1, by omega⟩, h⟩, fun ⟨q, hq, h⟩ ↦ ⟨q, ⟨hq.1, by omega⟩, h⟩⟩

/-- Complementary gap class of $x$ inside $S_p$ with respect to $L_{<p}$. -/
noncomputable def lavaursGap (p : ℕ) (x : ℝ) : Finset ℝ := (minPeriodAngles p).filter fun y ↦
  ∀ cd ∈ lavaursPairingLt p, decide (cd.1 < x ∧ x < cd.2) = decide (cd.1 < y ∧ y < cd.2)

lemma lavaursGap_def (p : ℕ) (x : ℝ) : lavaursGap p x = (minPeriodAngles p).filter fun y ↦
    ∀ cd ∈ lavaursPairingLt p, decide (cd.1 < x ∧ x < cd.2) = decide (cd.1 < y ∧ y < cd.2) := by rfl

@[grind =] theorem mem_lavaursGap_iff (p : ℕ) (x y : ℝ) : y ∈ lavaursGap p x ↔
    y ∈ minPeriodAngles p ∧
      ∀ cd ∈ lavaursPairingLt p, (cd.1 < x ∧ x < cd.2) ↔ (cd.1 < y ∧ y < cd.2) := by
  rw [lavaursGap_def, Finset.mem_filter]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ decide_eq_decide

theorem lavaursGap_eq_iff_mem {p : ℕ} {x y : ℝ} (hy : y ∈ lavaursGap p x) :
    lavaursGap p y = lavaursGap p x := by
  ext z; simp only [mem_lavaursGap_iff] at hy ⊢
  exact and_congr_right fun _ ↦ forall₂_congr fun cd hcd ↦
    ⟨fun h ↦ (hy.2 cd hcd).trans h, fun h ↦ (hy.2 cd hcd).symm.trans h⟩

theorem exists_sep_of_not_mem_lavaursGap {p : ℕ} {x y : ℝ}
    (hy : y ∈ minPeriodAngles p) (hn : y ∉ lavaursGap p x) :
    ∃ cd ∈ lavaursPairingLt p, ¬ ((cd.1 < x ∧ x < cd.2) ↔ (cd.1 < y ∧ y < cd.2)) := by
  by_contra hall; apply hn; refine (mem_lavaursGap_iff p x y).mpr ⟨hy, fun cd hcd ↦ ?_⟩
  by_contra hdiff; exact hall ⟨cd, hcd, hdiff⟩

/-- Unfolding identity for `lavaursPairingAt p` ($2 \le p$) in terms of `lavaursGap p`. -/
theorem lavaursPairingAt_eq_of_two_le {p : ℕ} (hp : 2 ≤ p) : lavaursPairingAt p =
    (minPeriodAngles p).biUnion fun x ↦ consecutivePairs ((lavaursGap p x).sort (· ≤ ·)) := by
  have hprev : ((Finset.Ico 2 p).biUnion fun q ↦
      if _ : q < p then lavaursPairingAt q else ∅) = lavaursPairingLt p := by
    ext cd; simp only [Finset.mem_biUnion, Finset.mem_Ico, mem_lavaursPairingLt_iff]
    exact exists_congr fun q ↦
      ⟨fun ⟨hq, h⟩ ↦ ⟨hq, by rwa [dite_eq_left_of_eq_true (eq_true hq.2)] at h⟩,
       fun ⟨hq, h⟩ ↦ ⟨hq, by rwa [dite_eq_left_of_eq_true (eq_true hq.2)]⟩⟩
  rw [lavaursPairingAt]; split_ifs; · omega
  · dsimp only; rw [hprev]; rfl

/-- Full Lavaurs pairing $L = \bigcup_{p \ge 2} L_p$. -/
noncomputable def lavaursPairing : Set (ℝ × ℝ) := ⋃ p ≥ 2, (lavaursPairingAt p : Set (ℝ × ℝ))

lemma lavaursPairing_def : lavaursPairing = ⋃ p ≥ 2, (lavaursPairingAt p : Set (ℝ × ℝ)) := by rfl

@[grind =] theorem mem_lavaursPairing_iff (H : ℝ × ℝ) :
    H ∈ lavaursPairing ↔ ∃ p ≥ 2, H ∈ lavaursPairingAt p := by simp [lavaursPairing_def]

/-- Combinatorial period $\mathrm{per}(H)$ of a Lavaurs leaf $H = (H^-, H^+)$. -/
noncomputable def lavaursPeriod (H : ℝ × ℝ) : ℕ :=
  minimalPeriod (circleMulMap 2) (H.1 : UnitAddCircle)

lemma lavaursPeriod_def (H : ℝ × ℝ) :
    lavaursPeriod H = minimalPeriod (circleMulMap 2) (H.1 : UnitAddCircle) := by rfl

/-- Wake partial order $H' \succ H$ (`WakeLe H H'`), meaning $[H'^-, H'^+] \subseteq [H^-, H^+]$. -/
@[expose] def WakeLe (H H' : ℝ × ℝ) : Prop := Icc H'.1 H'.2 ⊆ Icc H.1 H.2

lemma wakeLe_def (H H' : ℝ × ℝ) : WakeLe H H' = (Icc H'.1 H'.2 ⊆ Icc H.1 H.2) := by rfl

@[simp, grind =] lemma wakeLe_iff (H H' : ℝ × ℝ) :
    WakeLe H H' ↔ Icc H'.1 H'.2 ⊆ Icc H.1 H.2 := Iff.rfl

theorem wakeLe_iff_endpoints {H H' : ℝ × ℝ} (hH' : H'.1 ≤ H'.2) :
    WakeLe H H' ↔ H.1 ≤ H'.1 ∧ H'.2 ≤ H.2 :=
  ⟨fun h ↦ ⟨(h ⟨le_rfl, hH'⟩).1, (h ⟨hH', le_rfl⟩).2⟩,
    fun ⟨h1, h2⟩ _ hx ↦ ⟨h1.trans hx.1, hx.2.trans h2⟩⟩

theorem WakeLe.refl (H : ℝ × ℝ) : WakeLe H H := Subset.rfl

theorem WakeLe.trans {H₁ H₂ H₃ : ℝ × ℝ} (h₁ : WakeLe H₁ H₂) (h₂ : WakeLe H₂ H₃) :
    WakeLe H₁ H₃ := Subset.trans h₂ h₁

theorem WakeLe.antisymm {H₁ H₂ : ℝ × ℝ} (h₁ : H₁.1 ≤ H₁.2) (h₂ : H₂.1 ≤ H₂.2)
    (hle₁ : WakeLe H₁ H₂) (hle₂ : WakeLe H₂ H₁) : H₁ = H₂ := by
  have e₁ := (wakeLe_iff_endpoints h₂).mp hle₁; have e₂ := (wakeLe_iff_endpoints h₁).mp hle₂
  exact Prod.ext (le_antisymm e₁.1 e₂.1) (le_antisymm e₂.2 e₁.2)

/-- Combinatorial arc $[H, H'] = \{H'' \in L \mid H' \succ H'' \succ H\}$. -/
@[expose] def combinatorialArc (H H' : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {H'' ∈ lavaursPairing | WakeLe H H'' ∧ WakeLe H'' H'}

lemma combinatorialArc_def (H H' : ℝ × ℝ) :
    combinatorialArc H H' = {H'' ∈ lavaursPairing | WakeLe H H'' ∧ WakeLe H'' H'} := by rfl

@[grind =] lemma mem_combinatorialArc_iff (H H' H'' : ℝ × ℝ) :
    H'' ∈ combinatorialArc H H' ↔ H'' ∈ lavaursPairing ∧ WakeLe H H'' ∧ WakeLe H'' H' := Iff.rfl

/-- Finite kneading word $K(H)$ of length `lavaursPeriod H` formed from $I^+_{H^-}(H^-)$. -/
noncomputable def kneadingWord (H : ℝ × ℝ) : List BinarySymbol :=
  List.ofFn fun i : Fin (lavaursPeriod H) ↦ angleCodingPlus H.1 (H.1 : UnitAddCircle) i

lemma kneadingWord_def (H : ℝ × ℝ) : kneadingWord H = List.ofFn fun i : Fin (lavaursPeriod H) ↦
    angleCodingPlus H.1 (H.1 : UnitAddCircle) i := by rfl

@[simp] theorem length_kneadingWord (H : ℝ × ℝ) : (kneadingWord H).length = lavaursPeriod H := by
  simp [kneadingWord_def]

theorem getElem_kneadingWord {H : ℝ × ℝ} {i : ℕ} (hi : i < (kneadingWord H).length) :
    (kneadingWord H)[i] = angleCodingPlus H.1 (H.1 : UnitAddCircle) i := by simp [kneadingWord_def]

theorem getElem?_kneadingWord (H : ℝ × ℝ) (i : ℕ) : (kneadingWord H)[i]? =
    if i < lavaursPeriod H then some (angleCodingPlus H.1 (H.1 : UnitAddCircle) i) else none := by
  split_ifs with hi
  · rw [List.getElem?_eq_getElem (by simpa using hi), getElem_kneadingWord]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hi)]

/-- Discarded kneading word $\widehat{K}(H)$ obtained by deleting the final letter of $K(H)$. -/
noncomputable def discardedKneadingWord (H : ℝ × ℝ) : List BinarySymbol :=
  (kneadingWord H).take (lavaursPeriod H - 1)

lemma discardedKneadingWord_def (H : ℝ × ℝ) :
    discardedKneadingWord H = (kneadingWord H).take (lavaursPeriod H - 1) := by rfl

theorem discardedKneadingWord_isPrefix (H : ℝ × ℝ) :
    discardedKneadingWord H <+: kneadingWord H := List.take_prefix _ _

@[simp] theorem length_discardedKneadingWord (H : ℝ × ℝ) :
    (discardedKneadingWord H).length = lavaursPeriod H - 1 := by
  rw [discardedKneadingWord_def, List.length_take, length_kneadingWord]
  exact Nat.min_eq_left (Nat.sub_le _ _)

theorem getElem_discardedKneadingWord {H : ℝ × ℝ} {i : ℕ}
    (hi : i < (discardedKneadingWord H).length) :
    (discardedKneadingWord H)[i] = angleCodingPlus H.1 (H.1 : UnitAddCircle) i := by
  have hi' : i < lavaursPeriod H - 1 := by simpa using hi
  simp only [discardedKneadingWord_def, List.getElem_take]
  exact getElem_kneadingWord (by rw [length_kneadingWord]; omega)

theorem getElem?_discardedKneadingWord (H : ℝ × ℝ) (i : ℕ) : (discardedKneadingWord H)[i]? =
    if i < lavaursPeriod H - 1 then
      some (angleCodingPlus H.1 (H.1 : UnitAddCircle) i)
    else none := by
  split_ifs with hi
  · rw [List.getElem?_eq_getElem (by simpa using hi), getElem_discardedKneadingWord]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hi)]

/-- Conspicuousness relation $H' \triangleright H$ on $L$. -/
@[expose] def IsConspicuous (H' H : ℝ × ℝ) : Prop :=
  H' ∈ lavaursPairing ∧ H ∈ lavaursPairing ∧ WakeLe H H' ∧
    (H' ≠ H → lavaursPeriod H' < lavaursPeriod H) ∧
    ∀ H'' ∈ combinatorialArc H H', ¬ lavaursPeriod H'' < lavaursPeriod H'

lemma isConspicuous_def (H' H : ℝ × ℝ) : IsConspicuous H' H =
    (H' ∈ lavaursPairing ∧ H ∈ lavaursPairing ∧ WakeLe H H' ∧
      (H' ≠ H → lavaursPeriod H' < lavaursPeriod H) ∧
      ∀ H'' ∈ combinatorialArc H H', ¬ lavaursPeriod H'' < lavaursPeriod H') := by rfl

@[grind =] lemma isConspicuous_iff (H' H : ℝ × ℝ) : IsConspicuous H' H ↔
    H' ∈ lavaursPairing ∧ H ∈ lavaursPairing ∧ WakeLe H H' ∧
      (H' ≠ H → lavaursPeriod H' < lavaursPeriod H) ∧
      ∀ H'' ∈ combinatorialArc H H', ¬ lavaursPeriod H'' < lavaursPeriod H' := Iff.rfl
end LavaursPairingDefs

/-! ### Structure theorem for the Lavaurs pairing (parts (1)-(3)) -/

section LavaursStructureTheorem
/-- Subtracting even proper-divisor summands from an even total sum leaves the top summand even. -/
theorem even_sum_sub_self {p : ℕ} (hp : 2 ≤ p) (f : ℕ → ℕ)
    (htot : Even (∑ q ∈ (Nat.divisors p).filter (2 ≤ ·), f q))
    (hprop : ∀ q ∈ (Nat.divisors p).filter (2 ≤ ·), q < p → Even (f q)) : Even (f p) := by
  have hp_mem : p ∈ (Nat.divisors p).filter (2 ≤ ·) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hp⟩
  rw [← Finset.add_sum_erase _ f hp_mem] at htot
  refine (Nat.even_add.mp htot).mpr (Finset.even_sum _ fun q hq ↦ ?_)
  rw [Finset.mem_erase] at hq
  exact hprop q hq.2 (lt_of_le_of_ne
    (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_filter.mp hq.2).1).1) hq.1)

private structure StageInv (q : ℕ) : Prop where
  mem_lt : ∀ ab ∈ lavaursPairingAt q, ab.1 < ab.2
  mem_left : ∀ ab ∈ lavaursPairingAt q, ab.1 ∈ minPeriodAngles q
  mem_right : ∀ ab ∈ lavaursPairingAt q, ab.2 ∈ minPeriodAngles q
  part : ∀ x ∈ minPeriodAngles q, ∃! ab ∈ lavaursPairingAt q, x = ab.1 ∨ x = ab.2
  laminar : IsLaminar (lavaursPairingLe q : Set (ℝ × ℝ))
  reflect : ∀ a b, (a, b) ∈ lavaursPairingAt q ↔ (1 - b, 1 - a) ∈ lavaursPairingAt q
  kneading : ∀ ab ∈ lavaursPairingAt q,
    angleCodingPlus ab.1 (ab.1 : UnitAddCircle) = angleCodingMinus ab.2 (ab.2 : UnitAddCircle)

private lemma stageInv_lt_two {q : ℕ} (hq : q < 2) : StageInv q := by
  have he := lavaursPairingAt_lt_two_empty hq; have hm := minPeriodAngles_lt_two_empty hq
  have hle : lavaursPairingLe q = ∅ := by
    rw [lavaursPairingLe_def]; ext; simp only [Finset.mem_biUnion, Finset.mem_Icc,
      Finset.notMem_empty, iff_false, not_exists, not_and]; intro r hr; omega
  exact ⟨by simp [he], by simp [he], by simp [he], by simp [hm], by simp [hle, isLaminar_iff],
    by simp [he], by simp [he]⟩

private lemma disj_endpoints_of_mem {q r : ℕ}
    (hq : ∀ ab ∈ lavaursPairingAt q, ab.1 ∈ minPeriodAngles q ∧ ab.2 ∈ minPeriodAngles q)
    (hr : ∀ ab ∈ lavaursPairingAt r, ab.1 ∈ minPeriodAngles r ∧ ab.2 ∈ minPeriodAngles r)
    (hpart : q = r → ∀ x ∈ minPeriodAngles q, ∃! ab ∈ lavaursPairingAt q, x = ab.1 ∨ x = ab.2)
    {ab cd : ℝ × ℝ} (hab : ab ∈ lavaursPairingAt q) (hcd : cd ∈ lavaursPairingAt r)
    (hne : q = r → ab ≠ cd) : ab.1 ≠ cd.1 ∧ ab.1 ≠ cd.2 ∧ ab.2 ≠ cd.1 ∧ ab.2 ≠ cd.2 := by
  by_cases hqr : q = r
  · subst hqr
    have chk : ∀ z, (z = ab.1 ∨ z = ab.2) → ¬ (z = cd.1 ∨ z = cd.2) := fun z hz hzc ↦ by
      obtain ⟨_, _, hu⟩ :=
        hpart rfl z (hz.elim (fun e ↦ e ▸ (hq ab hab).1) (fun e ↦ e ▸ (hq ab hab).2))
      exact hne rfl ((hu ab ⟨hab, hz⟩).trans (hu cd ⟨hcd, hzc⟩).symm)
    exact ⟨fun h ↦ chk _ (Or.inl rfl) (Or.inl h), fun h ↦ chk _ (Or.inl rfl) (Or.inr h),
      fun h ↦ chk _ (Or.inr rfl) (Or.inl h), fun h ↦ chk _ (Or.inr rfl) (Or.inr h)⟩
  · have hd := Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles hqr)
    exact ⟨fun h ↦ hd (hq ab hab).1 (h ▸ (hr cd hcd).1),
      fun h ↦ hd (hq ab hab).1 (h ▸ (hr cd hcd).2),
      fun h ↦ hd (hq ab hab).2 (h ▸ (hr cd hcd).1),
      fun h ↦ hd (hq ab hab).2 (h ▸ (hr cd hcd).2)⟩

/-- If `P` pairs elements of `S` respecting predicate `I`, then `S.filter (· ∈ I)` has even card. -/
theorem even_card_filter_of_partition {S : Finset ℝ} {P : Finset (ℝ × ℝ)}
    {I : Set ℝ} [DecidablePred (· ∈ I)]
    (hpart : ∀ x ∈ S, ∃! ab ∈ P, x = ab.1 ∨ x = ab.2)
    (hlt : ∀ ab ∈ P, ab.1 < ab.2) (hep : ∀ ab ∈ P, ab.1 ∈ S ∧ ab.2 ∈ S)
    (hI : ∀ ab ∈ P, ab.1 ∈ I ↔ ab.2 ∈ I) : Even (S.filter (· ∈ I)).card := by
  have hsets : S.filter (· ∈ I) =
      (P.filter fun ab ↦ ab.1 ∈ I).biUnion fun ab ↦ ({ab.1, ab.2} : Finset ℝ) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hzS, hzI⟩ ↦ ?_, fun ⟨ab, ⟨habP, habI⟩, h⟩ ↦ ?_⟩
    · obtain ⟨ab, ⟨habP, heq⟩, _⟩ := hpart z hzS
      exact ⟨ab, ⟨habP, heq.elim (· ▸ hzI) fun e ↦ (hI ab habP).mpr (e ▸ hzI)⟩, heq⟩
    · exact h.elim (fun e ↦ e ▸ ⟨(hep ab habP).1, habI⟩)
        (fun e ↦ e ▸ ⟨(hep ab habP).2, (hI ab habP).mp habI⟩)
  rw [hsets, Finset.card_biUnion]
  · refine ⟨(P.filter fun ab ↦ ab.1 ∈ I).card, ?_⟩
    rw [← two_mul, Finset.sum_congr rfl fun ab hab ↦
      Finset.card_pair (hlt ab (Finset.mem_filter.mp hab).1).ne]; simp [mul_comm]
  · intro ab₁ hab₁ ab₂ hab₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    obtain ⟨_, _, huniq⟩ := hpart z (hz₁.elim
      (fun e ↦ e ▸ (hep ab₁ (Finset.mem_filter.mp hab₁).1).1)
      (fun e ↦ e ▸ (hep ab₁ (Finset.mem_filter.mp hab₁).1).2))
    exact hne ((huniq ab₁ ⟨(Finset.mem_filter.mp hab₁).1, hz₁⟩).trans
      (huniq ab₂ ⟨(Finset.mem_filter.mp hab₂).1, hz₂⟩).symm)

private lemma mem_Ioo_iff_mem_Ioo_of_unlinked {a b u v : ℝ} (hab : a < b) (huv : u < v)
    (hun : IsUnlinkedPair (a, b) (u, v)) : a ∈ Ioo u v ↔ b ∈ Ioo u v := by
  rcases (isUnlinkedPair_iff_lt hab.le huv.le).mp hun with (h | h) | h | h <;>
    simp only [mem_Ioo] <;> constructor <;> intro hm <;>
    first | exact ⟨h.1.trans hab, h.2⟩ | exact ⟨h.1, hab.trans h.2⟩ | linarith [hm.1, hm.2]

/-- Max-nestedness decomposition of chords of a laminar `Finset` inside `(u₀, v₀)`. -/
theorem maxInside_exists_and_disjoint {P : Finset (ℝ × ℝ)}
    (hlam : IsLaminar (P : Set (ℝ × ℝ))) (hlt : ∀ ab ∈ P, ab.1 < ab.2) {u₀ v₀ : ℝ} :
    let inside := P.filter fun ab ↦ u₀ < ab.1 ∧ ab.2 < v₀
    let maxInside :=
      inside.filter fun ab ↦ ∀ xy ∈ inside, xy ≠ ab → ¬ (xy.1 < ab.1 ∧ ab.2 < xy.2)
    (∀ cd ∈ inside, ∃ uv ∈ maxInside, uv.1 ≤ cd.1 ∧ cd.2 ≤ uv.2) ∧
      (maxInside : Set (ℝ × ℝ)).PairwiseDisjoint (fun cd ↦ Ioo cd.1 cd.2) := by
  intro inside maxInside; refine ⟨fun cd hcd ↦ ?_, fun cd₁ h₁ cd₂ h₂ hne ↦ ?_⟩
  · obtain ⟨uv, huv_m, huv_max⟩ :=
      (inside.filter fun ab ↦ ab.1 ≤ cd.1 ∧ cd.2 ≤ ab.2).exists_max_image
        (fun ab ↦ ab.2 - ab.1) ⟨cd, Finset.mem_filter.mpr ⟨hcd, le_rfl, le_rfl⟩⟩
    obtain ⟨huv_in, huv1, huv2⟩ := Finset.mem_filter.mp huv_m
    exact ⟨uv, Finset.mem_filter.mpr ⟨huv_in, fun xy hxy _ hn ↦ by
      have := huv_max xy (Finset.mem_filter.mpr ⟨hxy, hn.1.le.trans huv1, huv2.trans hn.2.le⟩)
      linarith⟩, huv1, huv2⟩
  · obtain ⟨h₁in, h₁max⟩ := Finset.mem_filter.mp h₁; obtain ⟨h₂in, h₂max⟩ := Finset.mem_filter.mp h₂
    have h₁P := (Finset.mem_filter.mp h₁in).1; have h₂P := (Finset.mem_filter.mp h₂in).1
    rcases (isUnlinkedPair_iff_lt (hlt cd₁ h₁P).le (hlt cd₂ h₂P).le).mp
        (hlam cd₁ h₁P cd₂ h₂P hne) with (h | h) | h | h
    · rw [Function.onFun, disjoint_left]; intro _ hz₁ hz₂; linarith [hz₁.2, hz₂.1]
    · rw [Function.onFun, disjoint_left]; intro _ hz₁ hz₂; linarith [hz₁.1, hz₂.2]
    · exact absurd h (h₁max cd₂ h₂in hne.symm)
    · exact absurd h (h₂max cd₁ h₁in hne)

private lemma even_card_minPeriodAngles_inter_Ioo_lt {p : ℕ} (hp : 2 ≤ p)
    (hinv : ∀ r < p, StageInv r) (hlam : IsLaminar (lavaursPairingLt p : Set (ℝ × ℝ)))
    {u v : ℝ} (huv : (u = 0 ∧ v = 1) ∨ (u, v) ∈ lavaursPairingLt p) :
    Even ((minPeriodAngles p).filter (· ∈ Ioo u v)).card := by
  classical
  have hbds : 0 ≤ u ∧ v ≤ 1 := by
    rcases huv with ⟨rfl, rfl⟩ | huv; · exact ⟨le_rfl, le_rfl⟩
    obtain ⟨r, hr, huvr⟩ := (mem_lavaursPairingLt_iff p (u, v)).mp huv
    have hr_inv := hinv r (Finset.mem_Ico.mp hr).2
    exact ⟨(mem_minPeriodAngles_iff.mp (hr_inv.mem_left _ huvr)).2.1.1.le,
      (mem_minPeriodAngles_iff.mp (hr_inv.mem_right _ huvr)).2.1.2.le⟩
  have htot : Even (∑ q ∈ (Nat.divisors p).filter (2 ≤ ·),
      ((minPeriodAngles q).filter (· ∈ Ioo u v)).card) := by
    rw [← card_Ioo_floor_ceil_eq_sum_minPeriodAngles (by omega) hbds.1 hbds.2]
    rcases huv with ⟨rfl, rfl⟩ | huv
    · have hceil : ⌈((2 : ℝ) ^ p - 1) * 1⌉ = ((2 ^ p - 1 : ℕ) : ℤ) := by
        rw [mul_one, show ((2 : ℝ) ^ p - 1) = (((2 ^ p - 1 : ℕ) : ℤ) : ℝ) by
          rw [Int.cast_natCast, Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl, Int.ceil_intCast]
      rw [mul_zero, Int.floor_zero, hceil, Int.card_Ioo]
      have hmul : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact ⟨2 ^ (p - 1) - 1, by omega⟩
    · obtain ⟨r, hr, huvr⟩ := (mem_lavaursPairingLt_iff p (u, v)).mp huv
      have hr_inv := hinv r (Finset.mem_Ico.mp hr).2
      exact (angleCodingPlus_eq_angleCodingMinus_iff_even_card_Ioo (hr_inv.mem_lt (u, v) huvr)
        (by omega : 1 ≤ p)).mp (congr_fun (hr_inv.kneading (u, v) huvr) (p - 1))
  refine even_sum_sub_self hp _ htot fun q _ hqp ↦ ?_
  by_cases hq2 : q < 2; · simp [minPeriodAngles_lt_two_empty hq2]
  have hq_inv := hinv q hqp
  refine even_card_filter_of_partition hq_inv.part hq_inv.mem_lt
    (fun ab hab ↦ ⟨hq_inv.mem_left ab hab, hq_inv.mem_right ab hab⟩) fun ab hab ↦ ?_
  rcases huv with ⟨rfl, rfl⟩ | huv
  · simp [(mem_minPeriodAngles_iff.mp (hq_inv.mem_left ab hab)).2.1,
      (mem_minPeriodAngles_iff.mp (hq_inv.mem_right ab hab)).2.1]
  · by_cases heq : ab = (u, v); · subst heq; simp
    obtain ⟨r, hr, huvr⟩ := (mem_lavaursPairingLt_iff p (u, v)).mp huv
    exact mem_Ioo_iff_mem_Ioo_of_unlinked (hq_inv.mem_lt ab hab)
      ((hinv r (Finset.mem_Ico.mp hr).2).mem_lt (u, v) huvr) (hlam ab
        ((mem_lavaursPairingLt_iff p ab).mpr
          ⟨q, Finset.mem_Ico.mpr ⟨not_lt.mp hq2, hqp⟩, hab⟩) (u, v) huv heq)

private lemma even_card_lavaursGap_aux {p : ℕ} (hp : 2 ≤ p) (hinv : ∀ r < p, StageInv r)
    (hlam : IsLaminar (lavaursPairingLt p : Set (ℝ × ℝ))) (x : ℝ) :
    Even (lavaursGap p x).card := by
  classical
  let enc := (lavaursPairingLt p).filter fun cd ↦ cd.1 < x ∧ x < cd.2
  have hlt_lt : ∀ cd ∈ lavaursPairingLt p, cd.1 < cd.2 := fun cd hcd ↦ by
    obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd
    exact (hinv r (Finset.mem_Ico.mp hr).2).mem_lt cd hcdr
  have hI₀ : ∃ u₀ v₀ : ℝ,
      ((u₀ = 0 ∧ v₀ = 1) ∨ ((u₀, v₀) ∈ lavaursPairingLt p ∧ u₀ < x ∧ x < v₀)) ∧
      (∀ cd ∈ enc, (u₀ ∈ Ioo cd.1 cd.2 ∧ v₀ ∈ Ioo cd.1 cd.2) ∨ cd = (u₀, v₀)) := by
    by_cases henc : enc.Nonempty
    · obtain ⟨uv, huv_enc, huv_min⟩ := enc.exists_min_image (fun cd ↦ cd.2 - cd.1) henc
      obtain ⟨huv_lt, hxuv⟩ := Finset.mem_filter.mp huv_enc
      refine ⟨uv.1, uv.2, Or.inr ⟨by simpa using huv_lt, hxuv⟩, fun cd hcd ↦ ?_⟩
      by_cases heq : cd = uv; · exact Or.inr heq
      obtain ⟨hcd_lt, hxcd⟩ := Finset.mem_filter.mp hcd
      rcases (isUnlinkedPair_iff_lt (hlt_lt cd hcd_lt).le (hlt_lt uv huv_lt).le).mp
          (hlam cd hcd_lt uv huv_lt heq) with (h | h) | h | h <;> first
        | (exfalso; linarith [hxcd.1, hxcd.2, hxuv.1, hxuv.2])
        | exact absurd (huv_min cd hcd) (by linarith)
        | exact Or.inl ⟨⟨h.1, (hlt_lt uv huv_lt).trans h.2⟩, ⟨h.1.trans (hlt_lt uv huv_lt), h.2⟩⟩
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, fun cd hcd ↦ absurd ⟨cd, hcd⟩ henc⟩
  obtain ⟨u₀, v₀, huv₀, hsub_enc⟩ := hI₀
  let inside := (lavaursPairingLt p).filter fun cd ↦ u₀ < cd.1 ∧ cd.2 < v₀
  let maxInside := inside.filter fun cd ↦ ∀ xy ∈ inside, xy ≠ cd → ¬ (xy.1 < cd.1 ∧ cd.2 < xy.2)
  obtain ⟨hmax_ex, hmax_disj⟩ := maxInside_exists_and_disjoint hlam hlt_lt (u₀ := u₀) (v₀ := v₀)
  have hsplit : (minPeriodAngles p).filter (· ∈ Ioo u₀ v₀) = lavaursGap p x ∪
      maxInside.biUnion fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2) := by
    ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, mem_lavaursGap_iff]
    constructor
    · rintro ⟨hyp, hy₀⟩
      by_cases hygap : ∀ cd ∈ lavaursPairingLt p, (cd.1 < x ∧ x < cd.2) ↔ (cd.1 < y ∧ y < cd.2)
      · exact Or.inl ⟨hyp, hygap⟩
      · obtain ⟨cd, hcd_lt, hdiff⟩ := exists_sep_of_not_mem_lavaursGap hyp fun h ↦
          hygap ((mem_lavaursGap_iff p x y).mp h).2
        have hnot_enc : ¬ (cd.1 < x ∧ x < cd.2) := fun hxcd ↦ hdiff ⟨fun _ ↦ by
          rcases hsub_enc cd (Finset.mem_filter.mpr ⟨hcd_lt, hxcd⟩) with ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ | rfl
          exacts [⟨h1.trans hy₀.1, hy₀.2.trans h4⟩, hy₀], fun _ ↦ hxcd⟩
        have hycd : cd.1 < y ∧ y < cd.2 :=
          by_contra fun h ↦ hdiff ⟨fun hx ↦ absurd hx hnot_enc, fun hy ↦ absurd hy h⟩
        have hcd_in : cd ∈ inside := Finset.mem_filter.mpr ⟨hcd_lt, by
          rcases huv₀ with ⟨rfl, rfl⟩ | ⟨huv₀_lt, hx1, hx2⟩
          · obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd_lt
            have hr_inv := hinv r (Finset.mem_Ico.mp hr).2
            exact ⟨(mem_minPeriodAngles_iff.mp (hr_inv.mem_left cd hcdr)).2.1.1,
              (mem_minPeriodAngles_iff.mp (hr_inv.mem_right cd hcdr)).2.1.2⟩
          · have hne : cd ≠ (u₀, v₀) := by rintro rfl; exact hnot_enc ⟨hx1, hx2⟩
            rcases (isUnlinkedPair_iff_lt (hlt_lt cd hcd_lt).le
                (hlt_lt (u₀, v₀) huv₀_lt).le).mp (hlam cd hcd_lt (u₀, v₀) huv₀_lt hne) with
              (h | h) | h | h <;> first
              | (exfalso; linarith [hy₀.1, hy₀.2, hycd.1, hycd.2])
              | exact h | exact absurd ⟨h.1.trans hx1, hx2.trans h.2⟩ hnot_enc⟩
        obtain ⟨uv, huv_max, huv1, huv2⟩ := hmax_ex cd hcd_in
        exact Or.inr ⟨uv, huv_max, hyp, huv1.trans_lt hycd.1, lt_of_lt_of_le hycd.2 huv2⟩
    · rintro (⟨hyp, hygap⟩ | ⟨cd, hcd_m, hyp, hycd⟩)
      · refine ⟨hyp, ?_⟩; rcases huv₀ with ⟨rfl, rfl⟩ | ⟨huv₀_lt, hx1, hx2⟩
        exacts [(mem_minPeriodAngles_iff.mp hyp).2.1, (hygap (u₀, v₀) huv₀_lt).mp ⟨hx1, hx2⟩]
      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hcd_m).1
        exact ⟨hyp, h1.trans hycd.1, hycd.2.trans h2⟩
  have hdisj_union : Disjoint (lavaursGap p x)
      (maxInside.biUnion fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2)) := by
    rw [Finset.disjoint_left]; intro y hy_gap hy_bi
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_lavaursGap_iff] at hy_gap hy_bi
    obtain ⟨cd, hcd_m, _, hycd⟩ := hy_bi; have hcd_in := (Finset.mem_filter.mp hcd_m).1
    have hcd_lt := (Finset.mem_filter.mp hcd_in).1
    rcases hsub_enc cd (Finset.mem_filter.mpr ⟨hcd_lt, (hy_gap.2 cd hcd_lt).mpr hycd⟩) with
      ⟨⟨_, _⟩, _⟩ | rfl <;> linarith [(Finset.mem_filter.mp hcd_in).2.1]
  have hdisj_bi : (maxInside : Set (ℝ × ℝ)).PairwiseDisjoint
      (fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2)) := fun cd₁ h₁ cd₂ h₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
    exact disjoint_left.mp (hmax_disj h₁ h₂ hne)
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  have htot := even_card_minPeriodAngles_inter_Ioo_lt hp hinv hlam (huv₀.imp id fun h ↦ h.1)
  rw [hsplit, Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hdisj_bi] at htot
  refine (Nat.even_add.mp htot).mpr (Finset.even_sum _ fun cd hcd ↦
    even_card_minPeriodAngles_inter_Ioo_lt hp hinv hlam
      (Or.inr (Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1).1))

private lemma stageInv_step_laminar {p : ℕ} (hp : 2 ≤ p) (hinv : ∀ r < p, StageInv r)
    (hlam_lt : IsLaminar (lavaursPairingLt p : Set (ℝ × ℝ)))
    (hmem_lt : ∀ ab ∈ lavaursPairingAt p, ab.1 < ab.2)
    (hmem_left : ∀ ab ∈ lavaursPairingAt p, ab.1 ∈ minPeriodAngles p)
    (hmem_right : ∀ ab ∈ lavaursPairingAt p, ab.2 ∈ minPeriodAngles p) :
    IsLaminar (lavaursPairingLe p : Set (ℝ × ℝ)) := by
  have hmem_at : ∀ {ab : ℝ × ℝ}, ab ∈ lavaursPairingAt p ↔
      ∃ x ∈ minPeriodAngles p, ab ∈ consecutivePairs ((lavaursGap p x).sort (· ≤ ·)) := by
    intro ab; rw [lavaursPairingAt_eq_of_two_le hp, Finset.mem_biUnion]
  have check_lt_at : ∀ a b c d : ℝ, a < b → c < d → (a, b) ∈ lavaursPairingLt p →
      (c, d) ∈ lavaursPairingAt p → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d →
      IsUnlinkedPair (a, b) (c, d) := fun a b c d hab hcd hlt_ab h_cd hd ↦ by
    obtain ⟨x, _, hcdx⟩ := hmem_at.mp h_cd
    have hc := (Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints hcdx).1
    have hd_m := (Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints hcdx).2
    have heqv := ((mem_lavaursGap_iff p x c).mp hc).2 (a, b) hlt_ab |>.symm.trans
      (((mem_lavaursGap_iff p x d).mp hd_m).2 (a, b) hlt_ab)
    rw [isUnlinkedPair_iff_lt hab.le hcd.le]
    by_cases hca : a < c ∧ c < b; · exact Or.inr (Or.inr ⟨hca.1, (heqv.mp hca).2⟩)
    have hda : ¬ (a < d ∧ d < b) := fun h ↦ hca (heqv.mpr h)
    by_cases hbc : b < c; · exact Or.inl (Or.inl hbc)
    by_cases hda' : d < a; · exact Or.inl (Or.inr hda')
    exact Or.inr (Or.inl ⟨by_contra fun h ↦ hca ⟨lt_of_le_of_ne (not_lt.mp h) hd.1,
        lt_of_le_of_ne (not_lt.mp hbc) hd.2.2.1.symm⟩,
      by_contra fun h ↦ hda ⟨lt_of_le_of_ne (not_lt.mp hda') hd.2.1,
        lt_of_le_of_ne (not_lt.mp h) hd.2.2.2.symm⟩⟩)
  intro p₁ hp₁ p₂ hp₂ hne
  simp only [Finset.mem_coe, mem_lavaursPairingLe_iff, Finset.mem_Icc] at hp₁ hp₂
  obtain ⟨q₁, ⟨hq1a, hq1b⟩, hp₁q⟩ := hp₁; obtain ⟨q₂, ⟨hq2a, hq2b⟩, hp₂q⟩ := hp₂
  have hdisj_lt : ∀ {r}, r < p → ∀ {cd ab}, cd ∈ lavaursPairingAt r → ab ∈ lavaursPairingAt p →
      cd.1 ≠ ab.1 ∧ cd.1 ≠ ab.2 ∧ cd.2 ≠ ab.1 ∧ cd.2 ≠ ab.2 := fun {r} hr {cd ab} hcd hab ↦
    disj_endpoints_of_mem (fun x hx ↦ ⟨(hinv r hr).mem_left x hx, (hinv r hr).mem_right x hx⟩)
      (fun x hx ↦ ⟨hmem_left x hx, hmem_right x hx⟩) (fun h ↦ absurd h hr.ne) hcd hab
      (fun h ↦ absurd h hr.ne)
  rcases lt_or_eq_of_le hq1b with h1lt | h1eq <;> rcases lt_or_eq_of_le hq2b with h2lt | h2eq
  · exact hlam_lt p₁
      ((mem_lavaursPairingLt_iff p p₁).mpr ⟨q₁, Finset.mem_Ico.mpr ⟨hq1a, h1lt⟩, hp₁q⟩)
      p₂ ((mem_lavaursPairingLt_iff p p₂).mpr ⟨q₂, Finset.mem_Ico.mpr ⟨hq2a, h2lt⟩, hp₂q⟩) hne
  · rw [h2eq] at hp₂q
    exact check_lt_at p₁.1 p₁.2 p₂.1 p₂.2 ((hinv q₁ h1lt).mem_lt p₁ hp₁q) (hmem_lt p₂ hp₂q)
      ((mem_lavaursPairingLt_iff p p₁).mpr ⟨q₁, Finset.mem_Ico.mpr ⟨hq1a, h1lt⟩, hp₁q⟩)
      hp₂q (hdisj_lt h1lt hp₁q hp₂q)
  · rw [h1eq] at hp₁q
    exact (check_lt_at p₂.1 p₂.2 p₁.1 p₁.2 ((hinv q₂ h2lt).mem_lt p₂ hp₂q) (hmem_lt p₁ hp₁q)
      ((mem_lavaursPairingLt_iff p p₂).mpr ⟨q₂, Finset.mem_Ico.mpr ⟨hq2a, h2lt⟩, hp₂q⟩)
      hp₁q (hdisj_lt h2lt hp₂q hp₁q)).symm
  · rw [h1eq] at hp₁q; rw [h2eq] at hp₂q
    obtain ⟨x₁, _, hp₁x⟩ := hmem_at.mp hp₁q; obtain ⟨x₂, _, hp₂x⟩ := hmem_at.mp hp₂q
    by_cases hgap : lavaursGap p x₁ = lavaursGap p x₂
    · rw [← hgap] at hp₂x
      rw [isUnlinkedPair_iff_lt (hmem_lt p₁ hp₁q).le (hmem_lt p₂ hp₂q).le]
      exact Or.inl (disjoint_of_mem_consecutivePairs (pairwise_lt_sort _) hp₁x hp₂x hne)
    · have hne_gap : ∃ cd ∈ lavaursPairingLt p,
          ¬ ((cd.1 < x₁ ∧ x₁ < cd.2) ↔ (cd.1 < x₂ ∧ x₂ < cd.2)) := by
        by_contra hall; apply hgap; ext z; simp only [mem_lavaursGap_iff]
        exact and_congr_right fun _ ↦ forall₂_congr fun cd hcd ↦ by
          have : (cd.1 < x₁ ∧ x₁ < cd.2) ↔ (cd.1 < x₂ ∧ x₂ < cd.2) :=
            by_contra fun h ↦ hall ⟨cd, hcd, h⟩
          simp [this]
      obtain ⟨cd, hcd_lt, hcd_diff⟩ := hne_gap
      obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd_lt
      have hr_lt := (Finset.mem_Ico.mp hr).2; have hltr := (hinv r hr_lt).mem_lt cd hcdr
      have h1lt := hmem_lt p₁ hp₁q; have h2lt := hmem_lt p₂ hp₂q
      have hun₁ := (isUnlinkedPair_iff_lt hltr.le h1lt.le).mp (check_lt_at cd.1 cd.2 p₁.1 p₁.2
        hltr h1lt hcd_lt hp₁q (hdisj_lt hr_lt hcdr hp₁q))
      have hun₂ := (isUnlinkedPair_iff_lt hltr.le h2lt.le).mp (check_lt_at cd.1 cd.2 p₂.1 p₂.2
        hltr h2lt hcd_lt hp₂q (hdisj_lt hr_lt hcdr hp₂q))
      have heq₁ := ((mem_lavaursGap_iff p x₁ p₁.1).mp
        ((Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints hp₁x).1)).2
        cd hcd_lt
      have heq₂ := ((mem_lavaursGap_iff p x₂ p₂.1).mp
        ((Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints hp₂x).1)).2
        cd hcd_lt
      have split_in : ∀ {u₁ u₂ : ℝ × ℝ}, u₁.1 < u₁.2 → u₂.1 < u₂.2 →
          (cd.1 < u₁.1 ∧ u₁.1 < cd.2) → ¬ (cd.1 < u₂.1 ∧ u₂.1 < cd.2) →
          ((cd.1 < u₁.1 ∧ u₁.2 < cd.2) ∧
            ((cd.2 < u₂.1 ∨ u₂.2 < cd.1) ∨ (u₂.1 < cd.1 ∧ cd.2 < u₂.2))) →
          (u₁.2 < u₂.1 ∨ u₂.2 < u₁.1) ∨ (u₂.1 < u₁.1 ∧ u₁.2 < u₂.2) ∨
            (u₁.1 < u₂.1 ∧ u₂.2 < u₁.2) := fun _ _ _ _ ⟨h1, h2⟩ ↦ by
        rcases h2 with (h | h) | h <;> [exact Or.inl (Or.inl (by linarith [h1.2]));
          exact Or.inl (Or.inr (by linarith [h1.1]));
          exact Or.inr (Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
      rw [isUnlinkedPair_iff_lt h1lt.le h2lt.le]
      by_cases h1in : cd.1 < p₁.1 ∧ p₁.1 < cd.2 <;> by_cases h2in : cd.1 < p₂.1 ∧ p₂.1 < cd.2
      · exact absurd ⟨fun _ ↦ heq₂.mpr h2in, fun _ ↦ heq₁.mpr h1in⟩ hcd_diff
      · exact split_in h1lt h2lt h1in h2in
          ⟨by rcases hun₁ with (h | h) | h | h <;> first | linarith | exact h,
           by rcases hun₂ with h | h | h <;>
            first | exact Or.inl h | exact Or.inr h | exact absurd ⟨h.1, h2lt.trans h.2⟩ h2in⟩
      · have h := split_in h2lt h1lt h2in h1in
          ⟨by rcases hun₂ with (h | h) | h | h <;> first | linarith | exact h,
           by rcases hun₁ with h | h | h <;>
            first | exact Or.inl h | exact Or.inr h | exact absurd ⟨h.1, h1lt.trans h.2⟩ h1in⟩
        rcases h with (h | h) | h | h
        exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inr h), Or.inr (Or.inl h)]
      · exact absurd ⟨fun h ↦ absurd (heq₁.mp h) h1in, fun h ↦ absurd (heq₂.mp h) h2in⟩ hcd_diff

private lemma even_card_minPeriodAngles_inter_Ioo_at {p : ℕ} (hp : 2 ≤ p)
    (hinv : ∀ r < p, StageInv r) (hlam_lt : IsLaminar (lavaursPairingLt p : Set (ℝ × ℝ)))
    (hlaminar : IsLaminar (lavaursPairingLe p : Set (ℝ × ℝ)))
    (hmem_left : ∀ ab ∈ lavaursPairingAt p, ab.1 ∈ minPeriodAngles p)
    {a b : ℝ} (hab : (a, b) ∈ lavaursPairingAt p) (hab_lt : a < b) :
    Even ((minPeriodAngles p).filter (· ∈ Ioo a b)).card := by
  classical
  have hlt_lt : ∀ cd ∈ lavaursPairingLt p, cd.1 < cd.2 := fun cd hcd ↦ by
    obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd
    exact (hinv r (Finset.mem_Ico.mp hr).2).mem_lt cd hcdr
  let inside := (lavaursPairingLt p).filter fun cd ↦ a < cd.1 ∧ cd.2 < b
  let maxInside := inside.filter fun cd ↦ ∀ xy ∈ inside, xy ≠ cd → ¬ (xy.1 < cd.1 ∧ cd.2 < xy.2)
  obtain ⟨hmax_ex, hmax_disj⟩ := maxInside_exists_and_disjoint hlam_lt hlt_lt (u₀ := a) (v₀ := b)
  have hsplit : (minPeriodAngles p).filter (· ∈ Ioo a b) =
      maxInside.biUnion fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
    · rintro ⟨hyp, hyab⟩
      have hab' := hab; rw [lavaursPairingAt_eq_of_two_le hp, Finset.mem_biUnion] at hab'
      obtain ⟨_, _, habx⟩ := hab'
      have ha_mem := (Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints habx).1
      have hy_not_gap : y ∉ lavaursGap p a := fun hy_gap ↦ by
        rw [← lavaursGap_eq_iff_mem ha_mem] at habx
        exact no_between_of_mem_consecutivePairs (pairwise_lt_sort _) habx y
          ((Finset.mem_sort (r := (· ≤ ·))).mpr hy_gap) hyab
      obtain ⟨cd, hcd_lt, hdiff⟩ := exists_sep_of_not_mem_lavaursGap hyp hy_not_gap
      obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd_lt
      have hr_lt := (Finset.mem_Ico.mp hr).2
      have hne_cd : cd ≠ (a, b) := by
        rintro rfl
        exact Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : p ≠ r))
          (hmem_left (a, b) hab) ((hinv r hr_lt).mem_left (a, b) hcdr)
      have hun := (isUnlinkedPair_iff_lt (hlt_lt cd hcd_lt).le hab_lt.le).mp
        (hlaminar cd ((mem_lavaursPairingLe_iff p cd).mpr
            ⟨r, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hr).1, hr_lt.le⟩, hcdr⟩)
          (a, b) ((mem_lavaursPairingLe_iff p (a, b)).mpr
            ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩, hab⟩) hne_cd)
      have hcd_in : cd ∈ inside := Finset.mem_filter.mpr ⟨hcd_lt, by
        rcases hun with (h | h) | h | h
        · exfalso; apply hdiff; constructor <;> intro hm <;> linarith [hm.1, hm.2, hyab.1, hyab.2]
        · exfalso; apply hdiff; constructor <;> intro hm <;> linarith [hm.1, hm.2, hyab.1, hyab.2]
        · exact h
        · exfalso; apply hdiff; constructor <;> intro _
          exacts [⟨h.1.trans hyab.1, hyab.2.trans h.2⟩, ⟨h.1, hab_lt.trans h.2⟩]⟩
      have hycd : y ∈ Ioo cd.1 cd.2 := by
        rcases (Finset.mem_filter.mp hcd_in).2 with ⟨h1, _⟩
        by_contra hn; apply hdiff; constructor <;> intro hm
        exacts [absurd hm.1 (not_lt.mpr h1.le), absurd hm hn]
      obtain ⟨uv, huv_max, huv1, huv2⟩ := hmax_ex cd hcd_in
      exact ⟨uv, huv_max, hyp, huv1.trans_lt (mem_Ioo.mp hycd).1,
        lt_of_lt_of_le (mem_Ioo.mp hycd).2 huv2⟩
    · rintro ⟨cd, hcd_max, hyp, hycd⟩
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hcd_max).1
      exact ⟨hyp, h1.trans (mem_Ioo.mp hycd).1, lt_trans (mem_Ioo.mp hycd).2 h2⟩
  have hdisj : (maxInside : Set (ℝ × ℝ)).PairwiseDisjoint
      (fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2)) := fun cd₁ h₁ cd₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ disjoint_left.mp (hmax_disj h₁ h₂ hne)
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  rw [hsplit, Finset.card_biUnion hdisj]
  exact Finset.even_sum _ fun cd hcd ↦ even_card_minPeriodAngles_inter_Ioo_lt hp hinv hlam_lt
    (Or.inr (Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1).1)

private lemma stageInv_step {p : ℕ} (hp : 2 ≤ p) (hinv : ∀ r < p, StageInv r) : StageInv p := by
  classical
  have hlam_lt : IsLaminar (lavaursPairingLt p : Set (ℝ × ℝ)) := by
    rw [lavaursPairingLt_eq_le_sub_one]; by_cases hp2 : p - 1 < 2
    · exact (stageInv_lt_two hp2).laminar
    · exact (hinv (p - 1) (by omega)).laminar
  have hgap_even : ∀ x, Even (lavaursGap p x).card := even_card_lavaursGap_aux hp hinv hlam_lt
  have hmem_at : ∀ {ab : ℝ × ℝ}, ab ∈ lavaursPairingAt p ↔
      ∃ x ∈ minPeriodAngles p, ab ∈ consecutivePairs ((lavaursGap p x).sort (· ≤ ·)) := by
    intro ab; rw [lavaursPairingAt_eq_of_two_le hp, Finset.mem_biUnion]
  have hmem_lt : ∀ ab ∈ lavaursPairingAt p, ab.1 < ab.2 := fun ab hab ↦ by
    obtain ⟨_, _, habx⟩ := hmem_at.mp hab; exact mem_consecutivePairs_lt (pairwise_lt_sort _) habx
  have hmem_left : ∀ ab ∈ lavaursPairingAt p, ab.1 ∈ minPeriodAngles p := fun ab hab ↦ by
    obtain ⟨x, _, habx⟩ := hmem_at.mp hab
    exact ((mem_lavaursGap_iff p x ab.1).mp
      ((Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints habx).1)).1
  have hmem_right : ∀ ab ∈ lavaursPairingAt p, ab.2 ∈ minPeriodAngles p := fun ab hab ↦ by
    obtain ⟨x, _, habx⟩ := hmem_at.mp hab
    exact ((mem_lavaursGap_iff p x ab.2).mp
      ((Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints habx).2)).1
  have hpart : ∀ x ∈ minPeriodAngles p, ∃! ab ∈ lavaursPairingAt p, x = ab.1 ∨ x = ab.2 :=
    fun x hx ↦ by
      have hxs : x ∈ (lavaursGap p x).sort (· ≤ ·) := (Finset.mem_sort (r := (· ≤ ·))).mpr
        ((mem_lavaursGap_iff p x x).mpr ⟨hx, fun _ _ ↦ Iff.rfl⟩)
      obtain ⟨ab, ⟨habx, heq⟩, huniq⟩ := existsUnique_mem_consecutivePairs_of_even
        (pairwise_lt_sort _) (by rw [Finset.length_sort]; exact hgap_even x) hxs
      refine ⟨ab, ⟨hmem_at.mpr ⟨x, hx, habx⟩, heq⟩, fun cd ⟨hcd, heqcd⟩ ↦ ?_⟩
      obtain ⟨y, _, hcdy⟩ := hmem_at.mp hcd
      have hxy : x ∈ lavaursGap p y := by
        have hm := mem_consecutivePairs_mem_endpoints hcdy
        rw [← Finset.mem_sort (r := (· ≤ ·))]
        rcases heqcd with rfl | rfl <;> [exact hm.1; exact hm.2]
      rw [← lavaursGap_eq_iff_mem hxy] at hcdy; exact huniq cd ⟨hcdy, heqcd⟩
  have hlaminar := stageInv_step_laminar hp hinv hlam_lt hmem_lt hmem_left hmem_right
  have hreflect : ∀ a b, (a, b) ∈ lavaursPairingAt p ↔ (1 - b, 1 - a) ∈ lavaursPairingAt p := by
    have refl_lt : ∀ c d, (c, d) ∈ lavaursPairingLt p ↔ (1 - d, 1 - c) ∈ lavaursPairingLt p :=
      fun c d ↦ by
        simp only [mem_lavaursPairingLt_iff, Finset.mem_Ico]
        exact exists_congr fun q ↦ and_congr_right fun hq ↦ (hinv q hq.2).reflect c d
    have hgap_refl : ∀ x : ℝ, lavaursGap p (1 - x) = (lavaursGap p x).image (1 - ·) := fun x ↦ by
      have sub_img : ∀ u : ℝ, (lavaursGap p u).image (1 - ·) ⊆ lavaursGap p (1 - u) := by
        intro u y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_lavaursGap_iff] at hz ⊢
        refine ⟨one_sub_mem_minPeriodAngles_iff.mpr hz.1, fun cd hcd ↦ ?_⟩
        have h' := hz.2 (1 - cd.2, 1 - cd.1) ((refl_lt cd.1 cd.2).mp hcd); dsimp only at h'
        constructor <;> intro hm <;>
          [have hh := h'.mp ⟨by linarith [hm.2], by linarith [hm.1]⟩;
           have hh := h'.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩] <;>
          exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
      refine Finset.Subset.antisymm (fun y hy ↦ Finset.mem_image.mpr ⟨1 - y, ?_, by ring⟩)
        (sub_img x)
      simpa using sub_img (1 - x) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    have key : ∀ a b, (a, b) ∈ lavaursPairingAt p → (1 - b, 1 - a) ∈ lavaursPairingAt p := by
      intro a b hab; obtain ⟨x, hx, habx⟩ := hmem_at.mp hab
      refine hmem_at.mpr ⟨1 - x, one_sub_mem_minPeriodAngles_iff.mpr hx, ?_⟩
      rw [hgap_refl x, sort_image_one_sub, consecutivePairs_reverse_map_one_sub
        (by rw [Finset.length_sort]; exact hgap_even x), Finset.mem_image]
      exact ⟨(a, b), habx, rfl⟩
    exact fun a b ↦ ⟨key a b, fun h ↦ by simpa using key (1 - b) (1 - a) h⟩
  have hkneading : ∀ ab ∈ lavaursPairingAt p, angleCodingPlus ab.1 (ab.1 : UnitAddCircle) =
      angleCodingMinus ab.2 (ab.2 : UnitAddCircle) := by
    rintro ⟨a, b⟩ hab; have haS := hmem_left (a, b) hab; have hbS := hmem_right (a, b) hab
    have hab_lt := hmem_lt (a, b) hab
    have hmatch : ∀ m, 1 ≤ m → m ≤ p →
        angleCodingPlus a (a : UnitAddCircle) (m - 1) =
          angleCodingMinus b (b : UnitAddCircle) (m - 1) := fun m hm1 hmp ↦ by
      rw [angleCodingPlus_eq_angleCodingMinus_iff_even_card_Ioo hab_lt hm1,
        card_Ioo_floor_ceil_eq_sum_minPeriodAngles hm1
          (mem_minPeriodAngles_iff.mp haS).2.1.1.le (mem_minPeriodAngles_iff.mp hbS).2.1.2.le]
      refine Finset.even_sum _ fun q hq ↦ ?_
      have hqp_le :=
        (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1).trans hmp
      rcases lt_or_eq_of_le hqp_le with hqp | hqp
      · by_cases hq2 : q < 2; · simp [minPeriodAngles_lt_two_empty hq2]
        have hq_inv := hinv q hqp
        refine even_card_filter_of_partition hq_inv.part hq_inv.mem_lt
          (fun uv huv ↦ ⟨hq_inv.mem_left uv huv, hq_inv.mem_right uv huv⟩) fun uv huv ↦ ?_
        have hdisj := disj_endpoints_of_mem
          (fun _ hx ↦ ⟨hq_inv.mem_left _ hx, hq_inv.mem_right _ hx⟩)
          (fun _ hx ↦ ⟨hmem_left _ hx, hmem_right _ hx⟩) (fun h ↦ absurd h hqp.ne)
          huv hab (fun h ↦ absurd h hqp.ne)
        exact mem_Ioo_iff_mem_Ioo_of_unlinked (hq_inv.mem_lt uv huv) hab_lt
          (hlaminar uv ((mem_lavaursPairingLe_iff p uv).mpr
              ⟨q, Finset.mem_Icc.mpr ⟨not_lt.mp hq2, hqp.le⟩, huv⟩)
            (a, b) ((mem_lavaursPairingLe_iff p (a, b)).mpr
              ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩, hab⟩) (by rintro rfl; exact hdisj.1 rfl))
      · rw [hqp]
        exact even_card_minPeriodAngles_inter_Ioo_at hp hinv hlam_lt hlaminar hmem_left hab hab_lt
    have hmod : ∀ (f : ℕ → BinarySymbol), (∀ k, f (k + p) = f k) → ∀ k, f k = f (k % p) :=
      fun f hf k ↦ by
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          by_cases hkp : k < p; · rw [Nat.mod_eq_of_lt hkp]
          · have hpk := not_lt.mp hkp
            rw [← Nat.sub_add_cancel hpk, hf, ih _ (by omega), Nat.add_mod_right]
    ext n
    rw [hmod (angleCodingPlus a (a : UnitAddCircle)) (fun k ↦ by
        simp [Function.iterate_add_apply, (mem_minPeriodAngles_iff.mp haS).2.2.1]),
      hmod (angleCodingMinus b (b : UnitAddCircle)) (fun k ↦ by
        simp [Function.iterate_add_apply, (mem_minPeriodAngles_iff.mp hbS).2.2.1])]
    have hlt := Nat.mod_lt n (by omega : 0 < p)
    simpa using hmatch (n % p + 1) (by omega) (by omega)
  exact ⟨hmem_lt, hmem_left, hmem_right, hpart, hlaminar, hreflect, hkneading⟩

private lemma stageInv_forall : ∀ p : ℕ, StageInv p := fun p ↦ by
  induction p using Nat.strong_induction_on with
  | ind p ih => by_cases hp : p < 2; exacts [stageInv_lt_two hp, stageInv_step (not_lt.mp hp) ih]

/-- Parity of `minPeriodAngles p` inside `(0, 1)` or `(u, v)` for `(u, v) ∈ L_{<p}`. -/
theorem even_card_minPeriodAngles_inter_Ioo_of_lt {p : ℕ} (hp : 2 ≤ p) {u v : ℝ}
    (huv : (u = 0 ∧ v = 1) ∨ (u, v) ∈ lavaursPairingLt p) :
    Even ((minPeriodAngles p).filter (· ∈ Ioo u v)).card :=
  even_card_minPeriodAngles_inter_Ioo_lt hp (fun r _ ↦ stageInv_forall r)
    (by rw [lavaursPairingLt_eq_le_sub_one]; exact (stageInv_forall (p - 1)).laminar) huv

/-- Every complementary gap of $L_{<p}$ meets $S_p$ in an even number of points. -/
theorem even_card_gap_minPeriodAngles {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    Even (lavaursGap p x).card :=
  even_card_lavaursGap_aux hp (fun r _ ↦ stageInv_forall r)
    (by rw [lavaursPairingLt_eq_le_sub_one]; exact (stageInv_forall (p - 1)).laminar) x

theorem mem_lavaursPairingAt_lt {p : ℕ} {H : ℝ × ℝ} (hH : H ∈ lavaursPairingAt p) :
    H.1 < H.2 := (stageInv_forall p).mem_lt H hH

theorem mem_lavaursPairingAt_left_mem {p : ℕ} {H : ℝ × ℝ} (hH : H ∈ lavaursPairingAt p) :
    H.1 ∈ minPeriodAngles p := (stageInv_forall p).mem_left H hH

theorem mem_lavaursPairingAt_right_mem {p : ℕ} {H : ℝ × ℝ} (hH : H ∈ lavaursPairingAt p) :
    H.2 ∈ minPeriodAngles p := (stageInv_forall p).mem_right H hH

theorem mem_lavaursPairingAt_bounds {p : ℕ} {H : ℝ × ℝ} (hH : H ∈ lavaursPairingAt p) :
    0 < H.1 ∧ H.1 < H.2 ∧ H.2 < 1 :=
  ⟨(mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hH)).2.1.1,
    mem_lavaursPairingAt_lt hH,
    (mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_right_mem hH)).2.1.2⟩

/-- Partition property: every angle $x \in S_p$ belongs to a unique leaf in $L_p$. -/
theorem existsUnique_mem_lavaursPairingAt {p : ℕ} {x : ℝ} (hx : x ∈ minPeriodAngles p) :
    ∃! H ∈ lavaursPairingAt p, x = H.1 ∨ x = H.2 := (stageInv_forall p).part x hx

/-- Distinct leaves in `lavaursPairingAt` have pairwise disjoint endpoints. -/
theorem disj_endpoints_of_mem_lavaursPairingAt {q r : ℕ} {ab cd : ℝ × ℝ}
    (hab : ab ∈ lavaursPairingAt q) (hcd : cd ∈ lavaursPairingAt r)
    (hne : q = r → ab ≠ cd) : ab.1 ≠ cd.1 ∧ ab.1 ≠ cd.2 ∧ ab.2 ≠ cd.1 ∧ ab.2 ≠ cd.2 :=
  disj_endpoints_of_mem
    (fun _ hx ↦ ⟨mem_lavaursPairingAt_left_mem hx, mem_lavaursPairingAt_right_mem hx⟩)
    (fun _ hx ↦ ⟨mem_lavaursPairingAt_left_mem hx, mem_lavaursPairingAt_right_mem hx⟩)
    (fun _ _ hx ↦ existsUnique_mem_lavaursPairingAt hx) hab hcd hne

/-- For $H \in L_p$, `lavaursPeriod H = p`. -/
theorem lavaursPeriod_eq_of_mem_lavaursPairingAt {p : ℕ} {H : ℝ × ℝ}
    (hH : H ∈ lavaursPairingAt p) : lavaursPeriod H = p :=
  (mem_minPeriodAngles_iff_minimalPeriod.mp (mem_lavaursPairingAt_left_mem hH)).2.2

theorem two_le_lavaursPeriod {H : ℝ × ℝ} (hH : H ∈ lavaursPairing) : 2 ≤ lavaursPeriod H := by
  obtain ⟨p, hp, hHp⟩ := (mem_lavaursPairing_iff H).mp hH
  rwa [lavaursPeriod_eq_of_mem_lavaursPairingAt hHp]

theorem mem_lavaursPairingAt_lavaursPeriod {H : ℝ × ℝ} (hH : H ∈ lavaursPairing) :
    H ∈ lavaursPairingAt (lavaursPeriod H) := by
  obtain ⟨p, _, hHp⟩ := (mem_lavaursPairing_iff H).mp hH
  rwa [lavaursPeriod_eq_of_mem_lavaursPairingAt hHp]

theorem mem_lavaursPairing_bounds {H : ℝ × ℝ} (hH : H ∈ lavaursPairing) :
    0 < H.1 ∧ H.1 < H.2 ∧ H.2 < 1 :=
  mem_lavaursPairingAt_bounds (mem_lavaursPairingAt_lavaursPeriod hH)

/-- Laminarity of $L_{\le p}$ for every $p \in \mathbb{N}$. -/
theorem isLaminar_lavaursPairingLe (p : ℕ) :
    IsLaminar (lavaursPairingLe p : Set (ℝ × ℝ)) := (stageInv_forall p).laminar

/-- Laminarity of the full Lavaurs pairing $L$. -/
theorem isLaminar_lavaursPairing : IsLaminar lavaursPairing := by
  intro p₁ hp₁ p₂ hp₂ hne
  obtain ⟨q₁, hq1, hp₁q⟩ := (mem_lavaursPairing_iff p₁).mp hp₁
  obtain ⟨q₂, hq2, hp₂q⟩ := (mem_lavaursPairing_iff p₂).mp hp₂
  exact isLaminar_lavaursPairingLe (max q₁ q₂)
    p₁ ((mem_lavaursPairingLe_iff _ p₁).mpr ⟨q₁, Finset.mem_Icc.mpr ⟨hq1, le_max_left _ _⟩, hp₁q⟩)
    p₂ ((mem_lavaursPairingLe_iff _ p₂).mpr ⟨q₂, Finset.mem_Icc.mpr ⟨hq2, le_max_right _ _⟩, hp₂q⟩)
    hne

/-- Reflection symmetry of $L_p$: $(a, b) \in L_p \iff (1 - b, 1 - a) \in L_p$. -/
theorem reflect_mem_lavaursPairingAt_iff (p : ℕ) (a b : ℝ) :
    (a, b) ∈ lavaursPairingAt p ↔ (1 - b, 1 - a) ∈ lavaursPairingAt p :=
  (stageInv_forall p).reflect a b

/-- Kneading equality: every $(a, b) \in L_p$ satisfies $I^+_a(a) = I^-_b(b)$. -/
theorem angleCodingPlus_eq_angleCodingMinus_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) :
    angleCodingPlus a (a : UnitAddCircle) = angleCodingMinus b (b : UnitAddCircle) :=
  (stageInv_forall p).kneading (a, b) hab

/-- For every $q \ge 2$, $(1 / (2^q - 1), 2 / (2^q - 1)) \in L_q$. -/
theorem smallest_pair_mem_lavaursPairingAt {q : ℕ} (hq : 2 ≤ q) :
    ((1 : ℝ) / ((2 : ℝ) ^ q - 1), (2 : ℝ) / ((2 : ℝ) ^ q - 1)) ∈ lavaursPairingAt q := by
  let xq : ℝ := (1 : ℝ) / ((2 : ℝ) ^ q - 1)
  have hxq : xq ∈ minPeriodAngles q := inv_two_pow_sub_one_mem_minPeriodAngles hq
  have h2xq : 2 * xq ∈ minPeriodAngles q := by
    dsimp only [xq]; rw [mul_one_div]; exact two_div_two_pow_sub_one_mem_minPeriodAngles hq
  have hpow := two_pow_sub_one_pos (by omega : 1 ≤ q)
  have hgap : ∀ y ∈ lavaursGap q xq, xq ≤ y ∧ (y ≠ xq → 2 * xq ≤ y) := fun y hy ↦ by
    have hyS := ((mem_lavaursGap_iff q xq y).mp hy).1
    rw [minPeriodAngles_eq_of_two_le hq, Finset.mem_image] at hyS
    obtain ⟨j, hj, rfl⟩ := hyS; have hj1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1).1
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hj1) hpow.le, fun hne ↦ ?_⟩
    have hj_ne1 : j ≠ 1 := by rintro rfl; exact hne (by simp [xq])
    dsimp only [xq]; rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ j)) hpow.le
  have h2xq_gap : 2 * xq ∈ lavaursGap q xq := by
    rw [mem_lavaursGap_iff]; refine ⟨h2xq, fun cd hcd ↦ ?_⟩
    obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff q cd).mp hcd; rw [Finset.mem_Ico] at hr
    have hcr :=
      inv_two_pow_sub_one_le_of_mem_minPeriodAngles hr.1 (mem_lavaursPairingAt_left_mem hcdr)
    have h2q_lt_r : 2 * xq < (1 : ℝ) / ((2 : ℝ) ^ r - 1) := by
      dsimp only [xq]
      rw [mul_one_div, div_lt_div_iff₀ hpow (two_pow_sub_one_pos (by omega)), one_mul]
      have hp2 : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ q := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hr.2
      rw [pow_succ'] at hp2; linarith
    have hxq_lt : xq < cd.1 :=
      lt_trans (lt_mul_of_one_lt_left (div_pos one_pos hpow) (by norm_num)) (h2q_lt_r.trans_le hcr)
    exact ⟨fun h ↦ absurd h.1 (not_lt.mpr hxq_lt.le),
      fun h ↦ absurd h.1 (not_lt.mpr (h2q_lt_r.trans_le hcr).le)⟩
  have hm1 : xq ∈ (lavaursGap q xq).sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr ((mem_lavaursGap_iff q xq xq).mpr ⟨hxq, fun _ _ ↦ Iff.rfl⟩)
  have hm2 : 2 * xq ∈ (lavaursGap q xq).sort (· ≤ ·) := (Finset.mem_sort _).mpr h2xq_gap
  cases h : (lavaursGap q xq).sort (· ≤ ·) with
  | nil => simp [h] at hm1
  | cons a t =>
    cases t with
    | nil => rw [h, List.mem_singleton] at hm1 hm2; linarith [div_pos one_pos hpow]
    | cons b rest =>
      have hpw := pairwise_lt_sort (lavaursGap q xq); rw [h, List.pairwise_cons] at hpw
      have ha_eq : a = xq := le_antisymm (by
          rw [h, List.mem_cons] at hm1
          rcases hm1 with rfl | hm <;> [exact le_rfl; exact (hpw.1 xq hm).le])
        (hgap a ((Finset.mem_sort _).mp (h ▸ List.mem_cons_self))).1
      have hb_eq : b = 2 * xq := le_antisymm (by
          rw [h, List.mem_cons, List.mem_cons] at hm2; rcases hm2 with h2 | rfl | hr
          · exfalso; linarith [div_pos one_pos hpow]
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw.2).1 (2 * xq) hr).le)
        ((hgap b ((Finset.mem_sort _).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))).2
          (by rw [← ha_eq]; exact (hpw.1 b (by simp)).ne'))
      rw [lavaursPairingAt_eq_of_two_le hq, Finset.mem_biUnion]; refine ⟨xq, hxq, ?_⟩
      rw [h, ha_eq, hb_eq, consecutivePairs_cons_cons, Finset.mem_insert]
      exact Or.inl (by dsimp only [xq]; ring_nf)
end LavaursStructureTheorem

end PaperLib.Dynamics
