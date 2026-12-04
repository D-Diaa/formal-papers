module

public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer
public import PaperLib.Dynamics.NilfactorGowers.DyadicVariation
public import PaperLib.Dynamics.NilfactorGowers.LatticeTransference
public import PaperLib.Dynamics.NilfactorGowers.PrimeReduction
public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox

/-!
# Variational Assembly Bridge from Dyadic/Short `ℤ^d` Bounds to Ergodic Averages

This module encapsulates the complete deterministic upgrade pipeline connecting dyadic-scale
oscillation/jump bounds and short $2$-variation bounds on finitely supported functions
`g : (Fin d → ℤ) → ℂ` to all three conclusions of
`MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`:

1. Combining dyadic and short $2$-variation bounds via `jump_dyadic_decomp_le` and
   `oscillation_dyadic_decomp_le`.
2. Extending finitely supported jump bounds to all `g : (Fin d → ℤ) → ℂ` via
   `eLpNorm_of_finSupport_lattice_bound`.
3. Upgrading `λ * N_λ^{1/2}` bounds across `1 < q < ∞` to `rVariationFunctional` (`r > 2`) via
   `eLpNorm_rVariation_le_of_jump_bounds` (for both `polyLatticeAvg` and `vonMangoldtLatticeAvg`).
4. Upgrading `vonMangoldtLatticeAvg` to `primeLatticeAvg` via
   `eLpNorm_rVariation_primeLatticeAvg_le_of_vonMangoldt` and `exists_vonMangoldt_sum_pnt_error`.
5. Transferring all three clauses to arbitrary invertible probability measure-preserving systems
   `(X, μ, T)` via Calderón transference.
-/

universe u

namespace MeasureTheory

namespace ErgodicBridge

open scoped BigOperators ENNReal NNReal
open MeasureTheory VariationalTransfer LatticeTransference PrimeReduction MajorArcApprox

@[expose] public section

private lemma natCast_le_toENNReal {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) ≤ x) :
    (n : ℝ≥0∞) ≤ x.toENNReal := by
  cases x with
  | top => simp
  | coe m =>
    rw [ENat.toENNReal_coe]
    exact Nat.cast_le.mpr (Nat.cast_le.mp h)

private lemma toENNReal_mono {x y : ℕ∞} (h : x ≤ y) : x.toENNReal ≤ y.toENNReal := by
  cases y with
  | top => simp
  | coe m =>
    cases x with
    | top => exact absurd h (by simp)
    | coe n =>
      rw [ENat.toENNReal_coe, ENat.toENNReal_coe]
      exact Nat.cast_le.mpr (Nat.cast_le.mp h)

private lemma jump_sqrt_eq_iSup_Iic (Idx : Set ℕ) (lam : ℝ) (a : ℕ → ℂ) :
    ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ) =
      ⨆ M : ℕ,
        ENNReal.ofReal lam *
          (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ) := by
  rw [← ENNReal.mul_iSup]
  congr 1
  apply le_antisymm
  · have hstep : ∀ n : ℕ, (n : ℕ∞) ≤ jumpCountingFunction Idx lam a →
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
          ⨆ M : ℕ, (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ) := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have hlt : ((n - 1 : ℕ) : ℕ∞) < jumpCountingFunction Idx lam a :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.sub_lt hn0 zero_lt_one)) hn
        rw [jumpCountingFunction_def] at hlt
        simp only [lt_iSup_iff] at hlt
        obtain ⟨J, hJ1, s, t, hc, hltJ⟩ := hlt
        have hnJ : n ≤ J := by have := Nat.cast_lt.mp hltJ; omega
        set M : ℕ := t ⟨J - 1, Nat.sub_lt hJ1 zero_lt_one⟩
        have hcM : IsJumpChain (Idx ∩ Set.Iic M) lam a J s t := by
          refine ⟨fun j ↦ ?_, hc.2.1, hc.2.2.1, hc.2.2.2⟩
          have ht_le : t j ≤ M := by
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.2) with heq | hlt'
            · have : j = ⟨J - 1, Nat.sub_lt hJ1 zero_lt_one⟩ := Fin.ext heq
              rw [this]
            · exact (hc.2.2.1 j ⟨J - 1, Nat.sub_lt hJ1 zero_lt_one⟩
                (Fin.mk_lt_mk.mpr hlt')).trans (hc.2.1 _).le
          exact ⟨⟨(hc.1 j).1, (hc.2.1 j).le.trans ht_le⟩, ⟨(hc.1 j).2, ht_le⟩⟩
        have hJ_le : (J : ℝ≥0∞) ≤ (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal := by
          refine natCast_le_toENNReal ?_
          rw [jumpCountingFunction_def]
          exact le_iSup_of_le J <| le_iSup_of_le hJ1 <| le_iSup_of_le s <|
            le_iSup_of_le t <| le_iSup_of_le hcM le_rfl
        exact le_iSup_of_le M
          (ENNReal.rpow_le_rpow ((Nat.cast_le.mpr hnJ).trans hJ_le) (by norm_num))
    rcases eq_or_ne (jumpCountingFunction Idx lam a) ⊤ with htop | hne
    · rw [htop, ENat.toENNReal_top, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      set R := ⨆ M : ℕ, (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ)
      by_contra hlt
      have hfin : R ≠ ⊤ := fun h ↦ hlt (by simp [h])
      obtain ⟨N, hN⟩ := exists_nat_gt (R.toReal ^ 2)
      have h1 := ENNReal.toReal_mono hfin (hstep N (htop ▸ le_top))
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow] at h1
      have h2 : (N : ℝ) ≤ R.toReal ^ 2 := by
        calc (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
          _ ≤ R.toReal ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg N]) h1
      linarith
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn, ENat.toENNReal_coe]
      exact hstep n (hn ▸ le_rfl)
  · refine iSup_le fun M ↦ ?_
    have hle := toENNReal_mono
      (jumpCountingFunction_mono_idx (Set.inter_subset_left : Idx ∩ Set.Iic M ⊆ Idx) lam a)
    gcongr

private lemma jump_Iic_congr (Idx : Set ℕ) (lam : ℝ) (M : ℕ) {a b : ℕ → ℂ}
    (h : ∀ N ≤ M, a N = b N) :
    jumpCountingFunction (Idx ∩ Set.Iic M) lam a =
      jumpCountingFunction (Idx ∩ Set.Iic M) lam b := by
  rw [jumpCountingFunction_def, jumpCountingFunction_def]
  refine iSup_congr fun J ↦ iSup_congr fun _ ↦ iSup_congr fun s ↦ iSup_congr fun t ↦ ?_
  have hiff : IsJumpChain (Idx ∩ Set.Iic M) lam a J s t ↔
      IsJumpChain (Idx ∩ Set.Iic M) lam b J s t := by
    constructor <;> intro hc <;> refine ⟨hc.1, hc.2.1, hc.2.2.1, fun j ↦ ?_⟩
    · rw [← h _ (hc.1 j).1.2, ← h _ (hc.1 j).2.2]; exact hc.2.2.2 j
    · rw [h _ (hc.1 j).1.2, h _ (hc.1 j).2.2]; exact hc.2.2.2 j
  simp only [hiff]

/-- Extend a finitely supported `λ * N_λ^{1/2}` bound for `weightedLatticeAvg d w` to all
functions `g : (Fin d → ℤ) → ℂ`. -/
theorem eLpNorm_jump_of_finSupport_weighted {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (w : ℕ → ℕ → ℂ) (Idx : Set ℕ) (lam : ℝ) {C : ℝ≥0}
    (hfin : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam (fun N ↦ weightedLatticeAvg d w N g) m).toENNReal ^
            (1 / 2 : ℝ)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count)
    (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ weightedLatticeAvg d w N g) m).toENNReal ^
          (1 / 2 : ℝ)) p Measure.count ≤
      (C : ℝ≥0∞) * eLpNorm g p Measure.count := by
  refine eLpNorm_of_finSupport_lattice_bound hp0 hpt w
    (fun a ↦ ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ))
    (fun M a ↦ ENNReal.ofReal lam *
      (jumpCountingFunction (Idx ∩ Set.Iic M) lam a).toENNReal ^ (1 / 2 : ℝ))
    (fun a M₁ M₂ h ↦ by
      have hle := toENNReal_mono (jumpCountingFunction_mono_idx
        (Set.inter_subset_inter_right Idx (Set.Iic_subset_Iic.mpr h)) lam a)
      dsimp only
      gcongr)
    (jump_sqrt_eq_iSup_Iic Idx lam)
    (fun M _ _ h ↦ by rw [jump_Iic_congr Idx lam M h])
    (fun g hg ↦ hfin g hg) g

private lemma eLpNorm_const_mul_ennreal {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ c * f x) p Measure.count = c * eLpNorm f p Measure.count := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  rw [lintegral_const_mul _ (measurable_of_countable _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

/-- Combine a dyadic-scale `λ * N_λ^{1/2}` bound and a `shortTwoVar` bound into a full
`{N | 2 ^ k₀ ≤ N}` `λ * N_λ^{1/2}` bound on finitely supported functions. -/
theorem eLpNorm_jump_full_of_dyadic_short {d k₀ : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) {C_d C_s : ℝ≥0}
    (hdyad : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite → ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun m ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam (fun k ↦ A (2 ^ k) g) m).toENNReal ^
            (1 / 2 : ℝ)) p Measure.count ≤
        (C_d : ℝ≥0∞) * eLpNorm g p Measure.count)
    (hshort : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ shortTwoVar k₀ (fun N ↦ A N g m)) p Measure.count ≤
        (C_s : ℝ≥0∞) * eLpNorm g p Measure.count)
    (g : (Fin d → ℤ) → ℂ) (hg : g.support.Finite) {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (fun m ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional {N : ℕ | 2 ^ k₀ ≤ N} lam (fun N ↦ A N g) m).toENNReal ^
          (1 / 2 : ℝ)) p Measure.count ≤
      ((3 * C_d + 6 * C_s : ℝ≥0) : ℝ≥0∞) * eLpNorm g p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hlam3 : 0 < lam / 3 := by positivity
  have h3eq : 3 * (lam / 3) = lam := by ring
  let F₁ : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦
    3 * (ENNReal.ofReal (lam / 3) *
      (jumpCountingFunctional {k : ℕ | k₀ ≤ k} (lam / 3) (fun k ↦ A (2 ^ k) g) m).toENNReal ^
        (1 / 2 : ℝ))
  let F₂ : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ 6 * shortTwoVar k₀ (fun N ↦ A N g m)
  have hptw : ∀ m : Fin d → ℤ,
      ENNReal.ofReal lam *
        (jumpCountingFunctional {N : ℕ | 2 ^ k₀ ≤ N} lam (fun N ↦ A N g) m).toENNReal ^
          (1 / 2 : ℝ) ≤ F₁ m + F₂ m := fun m ↦ by
    have hdec := jump_dyadic_decomp_le k₀ hlam3 (fun N ↦ A N g m)
    rw [h3eq] at hdec
    exact hdec
  have hmono : eLpNorm (fun m ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional {N : ℕ | 2 ^ k₀ ≤ N} lam (fun N ↦ A N g) m).toENNReal ^
          (1 / 2 : ℝ)) p Measure.count ≤
      eLpNorm (F₁ + F₂) p Measure.count :=
    eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
      simp only [eNorm_eq_self, Pi.add_apply]; exact hptw m
  have hadd : eLpNorm (F₁ + F₂) p Measure.count ≤
      eLpNorm F₁ p Measure.count + eLpNorm F₂ p Measure.count :=
    eLpNorm_add_le hp
  have hF₁ : eLpNorm F₁ p Measure.count ≤
      (3 : ℝ≥0∞) * ((C_d : ℝ≥0∞) * eLpNorm g p Measure.count) := by
    rw [eLpNorm_const_mul_ennreal hp0 hpt 3]
    gcongr
    exact hdyad g hg (lam / 3) hlam3
  have hF₂ : eLpNorm F₂ p Measure.count ≤
      (6 : ℝ≥0∞) * ((C_s : ℝ≥0∞) * eLpNorm g p Measure.count) := by
    rw [eLpNorm_const_mul_ennreal hp0 hpt 6]
    gcongr
    exact hshort g hg
  calc _ ≤ eLpNorm F₁ p Measure.count + eLpNorm F₂ p Measure.count := hmono.trans hadd
    _ ≤ (3 : ℝ≥0∞) * ((C_d : ℝ≥0∞) * eLpNorm g p Measure.count) +
        (6 : ℝ≥0∞) * ((C_s : ℝ≥0∞) * eLpNorm g p Measure.count) := add_le_add hF₁ hF₂
    _ = ((3 * C_d + 6 * C_s : ℝ≥0) : ℝ≥0∞) * eLpNorm g p Measure.count := by push_cast; ring

/-- Combine a dyadic-scale oscillation bound and a `shortTwoVar 0` bound into a full
`{N | 1 ≤ N}` oscillation bound on finitely supported functions. -/
theorem eLpNorm_oscillation_full_of_dyadic_short {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) {C_d C_s : ℝ≥0}
    (hdyad : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      ∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), StrictMono seq → (∀ j, 1 ≤ seq j) →
        eLpNorm (oscillationFunctional {k : ℕ | 1 ≤ k} J seq (fun k ↦ A (2 ^ k) g))
          p Measure.count ≤ (C_d : ℝ≥0∞) * eLpNorm g p Measure.count)
    (hshort : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ shortTwoVar 0 (fun N ↦ A N g m)) p Measure.count ≤
        (C_s : ℝ≥0∞) * eLpNorm g p Measure.count)
    (g : (Fin d → ℤ) → ℂ) (hg : g.support.Finite)
    {J : ℕ} (hJ : 1 ≤ J) {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq) (h2 : ∀ j, 2 ≤ seq j) :
    eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq (fun N ↦ A N g)) p Measure.count ≤
      ((4 * C_d + 6 * C_s : ℝ≥0) : ℝ≥0∞) * eLpNorm g p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  obtain ⟨J₁, J₂, seq₁, seq₂, hseq₁, hseq₂, h1₁, h1₂, hdec⟩ :=
    oscillation_dyadic_decomp_le hJ hseq h2
  let F₁ : (Fin d → ℤ) → ℝ≥0∞ :=
    fun m ↦ 2 * oscillationFunctional {k : ℕ | 1 ≤ k} J₁ seq₁ (fun k ↦ A (2 ^ k) g) m
  let F₂ : (Fin d → ℤ) → ℝ≥0∞ :=
    fun m ↦ 2 * oscillationFunctional {k : ℕ | 1 ≤ k} J₂ seq₂ (fun k ↦ A (2 ^ k) g) m
  let F₃ : (Fin d → ℤ) → ℝ≥0∞ := fun m ↦ 6 * shortTwoVar 0 (fun N ↦ A N g m)
  have hmono : eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq (fun N ↦ A N g))
        p Measure.count ≤ eLpNorm ((F₁ + F₂) + F₃) p Measure.count :=
    eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
      simp only [eNorm_eq_self, Pi.add_apply, F₁, F₂, F₃, oscillationFunctional_apply]
      exact hdec (fun N ↦ A N g m)
  have hadd1 : eLpNorm ((F₁ + F₂) + F₃) p Measure.count ≤
      eLpNorm (F₁ + F₂) p Measure.count + eLpNorm F₃ p Measure.count :=
    eLpNorm_add_le hp
  have hadd2 : eLpNorm (F₁ + F₂) p Measure.count ≤
      eLpNorm F₁ p Measure.count + eLpNorm F₂ p Measure.count :=
    eLpNorm_add_le hp
  have hF₁ : eLpNorm F₁ p Measure.count ≤
      (2 : ℝ≥0∞) * ((C_d : ℝ≥0∞) * eLpNorm g p Measure.count) := by
    rw [eLpNorm_const_mul_ennreal hp0 hpt 2]
    gcongr
    exact hdyad g hg J₁ seq₁ hseq₁ h1₁
  have hF₂ : eLpNorm F₂ p Measure.count ≤
      (2 : ℝ≥0∞) * ((C_d : ℝ≥0∞) * eLpNorm g p Measure.count) := by
    rw [eLpNorm_const_mul_ennreal hp0 hpt 2]
    gcongr
    exact hdyad g hg J₂ seq₂ hseq₂ h1₂
  have hF₃ : eLpNorm F₃ p Measure.count ≤
      (6 : ℝ≥0∞) * ((C_s : ℝ≥0∞) * eLpNorm g p Measure.count) := by
    rw [eLpNorm_const_mul_ennreal hp0 hpt 6]
    gcongr
    exact hshort g hg
  calc _ ≤ (eLpNorm F₁ p Measure.count + eLpNorm F₂ p Measure.count) + eLpNorm F₃ p Measure.count :=
        hmono.trans (hadd1.trans (add_le_add hadd2 le_rfl))
    _ ≤ ((2 : ℝ≥0∞) * ((C_d : ℝ≥0∞) * eLpNorm g p Measure.count) +
        (2 : ℝ≥0∞) * ((C_d : ℝ≥0∞) * eLpNorm g p Measure.count)) +
        (6 : ℝ≥0∞) * ((C_s : ℝ≥0∞) * eLpNorm g p Measure.count) :=
        add_le_add (add_le_add hF₁ hF₂) hF₃
    _ = ((4 * C_d + 6 * C_s : ℝ≥0) : ℝ≥0∞) * eLpNorm g p Measure.count := by push_cast; ring

/-- Upgrade finitely supported `λ * N_λ^{1/2}` bounds for `weightedLatticeAvg d w` across all
`1 < q < ∞` to an `rVariationFunctional` bound at `p ∈ (1, ∞)` for `r > 2`. -/
theorem exists_eLpNorm_rVariation_weighted_of_jump {d : ℕ} (w : ℕ → ℕ → ℂ) (Idx : Set ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 < r)
    (hjump : ∀ q : ℝ≥0∞, 1 < q → q ≠ ⊤ → ∃ B : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite → ∀ lam : ℝ, 0 < lam →
        eLpNorm (fun m ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional Idx lam (fun N ↦ weightedLatticeAvg d w N g) m).toENNReal ^
              (1 / 2 : ℝ)) q Measure.count ≤
          (B : ℝ≥0∞) * eLpNorm g q Measure.count) :
    ∃ C : ℝ≥0, ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (rVariationFunctional Idx r (fun N ↦ weightedLatticeAvg d w N g))
        p Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g p Measure.count := by
  set pr : ℝ := p.toReal
  have hpr1 : 1 < pr := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
    simpa [pr] using this
  set p₀ : ℝ := (1 + pr) / 2
  set p₁ : ℝ := pr + 1
  have hp₀1 : 1 < p₀ := by dsimp only [p₀]; linarith
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀1
  have hlt₀ : p₀ < pr := by dsimp only [p₀]; linarith
  have hlt₁ : pr < p₁ := by dsimp only [p₁]; linarith
  have hq₀1 : 1 < ENNReal.ofReal p₀ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff hp₀_pos |>.mpr hp₀1
  have hq₁1 : 1 < ENNReal.ofReal p₁ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by dsimp only [p₁]; linarith)
  obtain ⟨B₀, hB₀⟩ := hjump (ENNReal.ofReal p₀) hq₀1 ENNReal.ofReal_ne_top
  obtain ⟨B₁, hB₁⟩ := hjump (ENNReal.ofReal p₁) hq₁1 ENNReal.ofReal_ne_top
  have hB₀_all : ∀ g : (Fin d → ℤ) → ℂ, Measurable g → ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun m ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ weightedLatticeAvg d w N g) m).toENNReal ^
          (1 / 2 : ℝ)) (ENNReal.ofReal p₀) Measure.count ≤
      (B₀ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p₀) Measure.count := fun g _ lam hlam ↦
    eLpNorm_jump_of_finSupport_weighted (ENNReal.ofReal_pos.mpr hp₀_pos).ne'
      ENNReal.ofReal_ne_top w Idx lam (fun g' hg' ↦ hB₀ g' hg' lam hlam) g
  have hB₁_all : ∀ g : (Fin d → ℤ) → ℂ, Measurable g → ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun m ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (fun N ↦ weightedLatticeAvg d w N g) m).toENNReal ^
          (1 / 2 : ℝ)) (ENNReal.ofReal p₁) Measure.count ≤
      (B₁ : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p₁) Measure.count := fun g _ lam hlam ↦
    eLpNorm_jump_of_finSupport_weighted (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top w Idx lam (fun g' hg' ↦ hB₁ g' hg' lam hlam) g
  obtain ⟨C, hC⟩ := eLpNorm_rVariation_le_of_jump_bounds (μ := Measure.count) Idx
    hp₀_pos hlt₀ hlt₁ hr (fun N ↦ weightedLatticeAvg d w N)
    (fun N _ g h m ↦ by
      simp only [weightedLatticeAvg_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ ↦ measurable_of_countable _)
    hB₀_all hB₁_all
  refine ⟨C, fun g _ ↦ ?_⟩
  have hpeq : ENNReal.ofReal pr = p := ENNReal.ofReal_toReal hpt
  rw [← hpeq]
  exact hC g (measurable_of_countable g)

/-- **Master assembly theorem**: dyadic oscillation/jump bounds and short $2$-variation bounds
on `ℤ^d` for `polyLatticeAvg` and `vonMangoldtLatticeAvg` imply all three conclusions of
`MeasureTheory.bourgain_mirek_stein_trojan_poly_variation`. -/
theorem bourgain_mirek_stein_trojan_of_dyadic_short
    (hpoly_osc : ∀ {q : ℝ≥0∞}, 1 < q → q ≠ ⊤ → ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      ∀ (J : ℕ) (seq : Fin (J + 1) → ℕ), StrictMono seq → (∀ j, 1 ≤ seq j) →
        eLpNorm (oscillationFunctional {k : ℕ | 1 ≤ k} J seq
          (fun k ↦ polyLatticeAvg d (2 ^ k) g)) q Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm g q Measure.count)
    (hpoly_jump : ∀ {q : ℝ≥0∞}, 1 < q → q ≠ ⊤ → ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite → ∀ lam : ℝ, 0 < lam →
        eLpNorm (fun m ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional {k : ℕ | 0 ≤ k} lam
              (fun k ↦ polyLatticeAvg d (2 ^ k) g) m).toENNReal ^ (1 / 2 : ℝ))
          q Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g q Measure.count)
    (hpoly_short : ∀ {q : ℝ≥0∞}, 1 < q → q ≠ ⊤ → ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (fun m ↦ shortTwoVar 0 (fun N ↦ polyLatticeAvg d N g m)) q Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm g q Measure.count)
    (hvM_jump : ∀ {q : ℝ≥0∞}, 1 < q → q ≠ ⊤ → ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite → ∀ lam : ℝ, 0 < lam →
        eLpNorm (fun m ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional {k : ℕ | 1 ≤ k} lam
              (fun k ↦ vonMangoldtLatticeAvg d (2 ^ k) g) m).toENNReal ^ (1 / 2 : ℝ))
          q Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g q Measure.count)
    (hvM_short : ∀ {q : ℝ≥0∞}, 1 < q → q ≠ ⊤ → ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (fun m ↦ shortTwoVar 1 (fun N ↦ vonMangoldtLatticeAvg d N g m))
          q Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g q Measure.count)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 < r) :
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
          (fun N ↦ polyErgodicAverage T P N f)) p μ ≤ (C : ℝ≥0∞) * eLpNorm f p μ) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
        eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} r
          (fun N ↦ primePolyErgodicAverage T P N f)) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ≥0,
      ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (P : Polynomial ℤ), P.degree = (d : WithBot ℕ) →
      ∀ (f : X → ℂ), MemLp f p μ →
      ∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ),
        StrictMono seq → (∀ j, 2 ≤ seq j) →
        eLpNorm (oscillationFunctional {N : ℕ | 1 ≤ N} J seq
          (fun N ↦ polyErgodicAverage T P N f)) p μ +
        ⨆ (lam : ℝ) (_ : 0 < lam),
          eLpNorm (fun x ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
              (fun N ↦ polyErgodicAverage T P N f) x).toENNReal) ^ (1 / 2 : ℝ)) p μ ≤
        (C : ℝ≥0∞) * eLpNorm f p μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 1 ≤ p := hp.le
  have hpoly_full_jump : ∀ {q : ℝ≥0∞}, 1 < q → q ≠ ⊤ → ∀ d : ℕ, 1 ≤ d → ∃ B : ℝ≥0,
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite → ∀ lam : ℝ, 0 < lam →
        eLpNorm (fun m ↦ ENNReal.ofReal lam *
            (jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
              (fun N ↦ polyLatticeAvg d N g) m).toENNReal ^ (1 / 2 : ℝ))
          q Measure.count ≤ (B : ℝ≥0∞) * eLpNorm g q Measure.count := by
    intro q hq hqt d hd
    obtain ⟨Cd, hCd⟩ := hpoly_jump hq hqt d hd
    obtain ⟨Cs, hCs⟩ := hpoly_short hq hqt d hd
    refine ⟨3 * Cd + 6 * Cs, fun g hg lam hlam ↦ ?_⟩
    simpa only [pow_zero] using
      eLpNorm_jump_full_of_dyadic_short hq.le hqt (polyLatticeAvg d) hCd hCs g hg hlam
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    let w : ℕ → ℕ → ℂ := fun N _ ↦ (N : ℂ)⁻¹
    have hpoly_w : ∀ g, (fun N ↦ polyLatticeAvg d N g) = (fun N ↦ weightedLatticeAvg d w N g) :=
      fun g ↦ funext fun N ↦ polyLatticeAvg_eq_weighted d N g
    obtain ⟨C, hC⟩ := exists_eLpNorm_rVariation_weighted_of_jump w {N : ℕ | 1 ≤ N} hp hpt hr
      (fun q hq hqt ↦ by
        obtain ⟨B, hB⟩ := hpoly_full_jump hq hqt d hd
        exact ⟨B, fun g hg lam hlam ↦ by rw [← hpoly_w g]; exact hB g hg lam hlam⟩)
    refine ⟨C, fun {_ _ _ _} T hT P hP f hf ↦ ?_⟩
    have hdeg : P.natDegree ≤ d := (Polynomial.natDegree_eq_of_degree_eq_some hP).le
    exact calderon_transfer_rVariation_poly T hT P hdeg hp0 hpt {N : ℕ | 1 ≤ N} r
      (fun g hg ↦ by rw [hpoly_w g]; exact hC g hg) hf.aestronglyMeasurable
  · intro d hd
    let w : ℕ → ℕ → ℂ := fun N n ↦ (N : ℂ)⁻¹ * (ArithmeticFunction.vonMangoldt n : ℂ)
    have hvM_w : ∀ g, (fun N ↦ vonMangoldtLatticeAvg d N g) =
        (fun N ↦ weightedLatticeAvg d w N g) := fun g ↦ funext fun N ↦ by
      ext m; simp [vonMangoldtLatticeAvg_apply, weightedLatticeAvg_apply, w, Finset.mul_sum,
        mul_assoc]
    obtain ⟨CvM, hCvM⟩ := exists_eLpNorm_rVariation_weighted_of_jump w {N : ℕ | 2 ≤ N} hp hpt hr
      (fun q hq hqt ↦ by
        obtain ⟨Cd, hCd⟩ := hvM_jump hq hqt d hd
        obtain ⟨Cs, hCs⟩ := hvM_short hq hqt d hd
        refine ⟨3 * Cd + 6 * Cs, fun g hg lam hlam ↦ ?_⟩
        have hfull := eLpNorm_jump_full_of_dyadic_short hq.le hqt (vonMangoldtLatticeAvg d)
          hCd hCs g hg hlam
        rw [← hvM_w g]
        simpa only [pow_one] using hfull)
    obtain ⟨C, hC⟩ := eLpNorm_rVariation_primeLatticeAvg_le_of_vonMangoldt hp hpt hr.le d
      exists_vonMangoldt_sum_pnt_error
      (fun g hg ↦ by rw [hvM_w g]; exact hCvM g hg)
    refine ⟨C, fun {_ _ _ _} T hT P hP f hf ↦ ?_⟩
    have hdeg : P.natDegree ≤ d := (Polynomial.natDegree_eq_of_degree_eq_some hP).le
    exact calderon_transfer_rVariation_prime T hT P hdeg hp0 hpt {N : ℕ | 2 ≤ N} r hC
      hf.aestronglyMeasurable
  · intro d hd
    obtain ⟨Cosc, hCosc⟩ := hpoly_osc hp hpt d hd
    obtain ⟨Cs, hCs⟩ := hpoly_short hp hpt d hd
    obtain ⟨Cj, hCj⟩ := hpoly_full_jump hp hpt d hd
    refine ⟨(4 * Cosc + 6 * Cs) + Cj,
      fun {_ _ μ _} T hT P hP f hf J hJ seq hseq h2 ↦ ?_⟩
    have hdeg : P.natDegree ≤ d := (Polynomial.natDegree_eq_of_degree_eq_some hP).le
    have hosc_erg := calderon_transfer_oscillation_poly T hT P hdeg hp0 hpt {N : ℕ | 1 ≤ N} J hseq
      (fun g hg ↦ eLpNorm_oscillation_full_of_dyadic_short hp1 hpt (polyLatticeAvg d)
        hCosc hCs g hg hJ hseq h2)
      hf.aestronglyMeasurable
    have hjump_erg : ⨆ (lam : ℝ) (_ : 0 < lam),
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional {N : ℕ | 1 ≤ N} lam
            (fun N ↦ polyErgodicAverage T P N f) x).toENNReal) ^ (1 / 2 : ℝ)) p μ ≤
        (Cj : ℝ≥0∞) * eLpNorm f p μ :=
      iSup₂_le fun lam hlam ↦
        calderon_transfer_jump_poly T hT P hdeg hp0 hpt {N : ℕ | 1 ≤ N} lam
          (fun g hg ↦ hCj g hg lam hlam) hf.aestronglyMeasurable
    calc _ ≤ ((4 * Cosc + 6 * Cs : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ +
            (Cj : ℝ≥0∞) * eLpNorm f p μ := add_le_add hosc_erg hjump_erg
      _ = (((4 * Cosc + 6 * Cs) + Cj : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ := by push_cast; ring

end

end ErgodicBridge

end MeasureTheory
