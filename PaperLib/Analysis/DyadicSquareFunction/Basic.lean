module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Dyadic Cubes, Martingale Differences, and the Dyadic Square Function

Foundational theory of half-open cubes and intervals, dyadic cubes and 1D dyadic intervals, origin
dyadic intervals $[0, 2^{-k})$ and dyadic shells $[2^{-k}, 2^{-(k - 1)})$, dyadic children, local
cube/interval integrability, dyadic martingale differences $\Delta_Q f$, and the dyadic square
function $S f$ on `Fin d → ℝ` and `ℝ`, with the `Fin 1 → ℝ` $\leftrightarrow$ `ℝ` bridge.

## Main declarations

* `MeasureTheory.halfOpenCube`, `MeasureTheory.IsHalfOpenCube`, `MeasureTheory.IsHalfOpenInterval`.
* `MeasureTheory.IsDyadicCube`, `MeasureTheory.IsDyadicInterval1D`, `MeasureTheory.dyadicSubcubes`,
  `MeasureTheory.dyadicSubintervals1D`, `MeasureTheory.unitIntervalIco`,
  `MeasureTheory.originDyadicIco`, `MeasureTheory.dyadicShellIco`.
* `MeasureTheory.dyadicChildCube`, `MeasureTheory.dyadicChildren`, `MeasureTheory.leftHalfIco`,
  `MeasureTheory.rightHalfIco`, `MeasureTheory.leftHalfSet`, `MeasureTheory.rightHalfSet`.
* `MeasureTheory.IsLocallyCubeIntegrable`, `MeasureTheory.IsLocallyIntervalIntegrable`.
* `MeasureTheory.dyadicDiff`, `MeasureTheory.intervalDiff`, `MeasureTheory.dyadicDiff1D`,
  `MeasureTheory.eDyadicSquareFunction`, `MeasureTheory.dyadicSquareFunction`,
  `MeasureTheory.eDyadicSquareFunction1D`, `MeasureTheory.dyadicSquareFunction1D`.
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Half-Open Cubes and Intervals -/

section HalfOpen

variable {d : ℕ}

/-- The axis-aligned half-open box $\prod_{i} [a_i, b_i) \subset \mathbb{R}^d$. -/
def halfOpenCube (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (a i) (b i)

theorem halfOpenCube_def (a b : Fin d → ℝ) :
    halfOpenCube a b = Set.univ.pi fun i ↦ Set.Ico (a i) (b i) := rfl

@[simp, grind =] theorem mem_halfOpenCube_iff {a b x : Fin d → ℝ} :
    x ∈ halfOpenCube a b ↔ ∀ i, a i ≤ x i ∧ x i < b i := by simp [halfOpenCube, Set.mem_Ico]

/-- Predicate for non-degenerate axis-aligned half-open cubes $\prod_i [a_i, b_i)$ ($a_i < b_i$). -/
def IsHalfOpenCube (Q : Set (Fin d → ℝ)) : Prop :=
  ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ Q = halfOpenCube a b

@[simp, grind =] theorem isHalfOpenCube_iff {Q : Set (Fin d → ℝ)} :
    IsHalfOpenCube Q ↔
      ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ Q = halfOpenCube a b := Iff.rfl

/-- Predicate for non-degenerate half-open intervals $[a, b) \subset \mathbb{R}$ ($a < b$). -/
def IsHalfOpenInterval (I : Set ℝ) : Prop := ∃ a b : ℝ, a < b ∧ I = Set.Ico a b

@[simp, grind =] theorem isHalfOpenInterval_iff {I : Set ℝ} :
    IsHalfOpenInterval I ↔ ∃ a b : ℝ, a < b ∧ I = Set.Ico a b := Iff.rfl

lemma isHalfOpenCube_halfOpenCube {a b : Fin d → ℝ} (h : ∀ i, a i < b i) :
    IsHalfOpenCube (halfOpenCube a b) := ⟨a, b, h, rfl⟩

lemma isHalfOpenInterval_Ico {a b : ℝ} (h : a < b) : IsHalfOpenInterval (Set.Ico a b) :=
  ⟨a, b, h, rfl⟩

lemma IsHalfOpenCube.nonempty {Q : Set (Fin d → ℝ)} (hQ : IsHalfOpenCube Q) : Q.Nonempty := by
  rcases hQ with ⟨a, _, hab, rfl⟩; exact ⟨a, mem_halfOpenCube_iff.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩

@[measurability] lemma IsHalfOpenCube.measurableSet {Q : Set (Fin d → ℝ)}
    (hQ : IsHalfOpenCube Q) : MeasurableSet Q := by
  rcases hQ with ⟨_, _, _, rfl⟩; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma IsHalfOpenCube.volume_pos {Q : Set (Fin d → ℝ)} (hQ : IsHalfOpenCube Q) : 0 < volume Q := by
  rcases hQ with ⟨a, b, hab, rfl⟩
  rw [halfOpenCube, Real.volume_pi_Ico, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne'

lemma IsHalfOpenCube.volume_ne_top {Q : Set (Fin d → ℝ)} (hQ : IsHalfOpenCube Q) :
    volume Q ≠ ⊤ := by
  rcases hQ with ⟨_, _, _, rfl⟩
  rw [halfOpenCube, Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

lemma IsHalfOpenInterval.nonempty {I : Set ℝ} (hI : IsHalfOpenInterval I) : I.Nonempty := by
  rcases hI with ⟨a, _, hab, rfl⟩; exact ⟨a, le_rfl, hab⟩

@[measurability] lemma IsHalfOpenInterval.measurableSet {I : Set ℝ} (hI : IsHalfOpenInterval I) :
    MeasurableSet I := by rcases hI with ⟨_, _, _, rfl⟩; exact measurableSet_Ico

lemma IsHalfOpenInterval.volume_pos {I : Set ℝ} (hI : IsHalfOpenInterval I) : 0 < volume I := by
  rcases hI with ⟨a, b, hab, rfl⟩; rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (by linarith)

lemma IsHalfOpenInterval.volume_ne_top {I : Set ℝ} (hI : IsHalfOpenInterval I) : volume I ≠ ⊤ := by
  rcases hI with ⟨_, _, _, rfl⟩; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

lemma isHalfOpenCube_unitCube (d : ℕ) : IsHalfOpenCube (unitCube d) :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one, by ext x; simp [unitCube_def, halfOpenCube]⟩

lemma isHalfOpenInterval_zero_one : IsHalfOpenInterval (Set.Ico (0 : ℝ) 1) :=
  isHalfOpenInterval_Ico zero_lt_one

lemma not_isHalfOpenCube_empty (d : ℕ) : ¬ IsHalfOpenCube (∅ : Set (Fin d → ℝ)) :=
  fun h ↦ h.nonempty.ne_empty rfl

lemma not_isHalfOpenInterval_empty : ¬ IsHalfOpenInterval (∅ : Set ℝ) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Positive witness: half-open cubes exist in every dimension $d$. -/
theorem exists_isHalfOpenCube (d : ℕ) : ∃ Q : Set (Fin d → ℝ), IsHalfOpenCube Q :=
  ⟨unitCube d, isHalfOpenCube_unitCube d⟩

/-- Negative witness: not every subset of $\mathbb{R}^d$ is a half-open cube. -/
theorem exists_not_isHalfOpenCube (d : ℕ) : ∃ Q : Set (Fin d → ℝ), ¬ IsHalfOpenCube Q :=
  ⟨∅, not_isHalfOpenCube_empty d⟩

/-- Positive witness: half-open intervals exist in $\mathbb{R}$. -/
theorem exists_isHalfOpenInterval : ∃ I : Set ℝ, IsHalfOpenInterval I :=
  ⟨Set.Ico 0 1, isHalfOpenInterval_zero_one⟩

/-- Negative witness: not every subset of $\mathbb{R}$ is a half-open interval. -/
theorem exists_not_isHalfOpenInterval : ∃ I : Set ℝ, ¬ IsHalfOpenInterval I :=
  ⟨∅, not_isHalfOpenInterval_empty⟩

end HalfOpen

/-! ### 2. Dyadic Cubes, 1D Dyadic Intervals, Origin Intervals, and Shells -/

section DyadicFamilies

variable {d : ℕ}

/-- Predicate for dyadic cubes $Q = \mathrm{dyadicCube}(k, m) \subset \mathbb{R}^d$. -/
def IsDyadicCube (Q : Set (Fin d → ℝ)) : Prop :=
  ∃ (k : ℤ) (m : Fin d → ℤ), Q = TauCeti.dyadicCube k m

@[simp, grind =] theorem isDyadicCube_iff {Q : Set (Fin d → ℝ)} :
    IsDyadicCube Q ↔ ∃ (k : ℤ) (m : Fin d → ℤ), Q = TauCeti.dyadicCube k m := Iff.rfl

/-- Predicate for 1D dyadic intervals $I = [a 2^{-\ell}, (a+1) 2^{-\ell}) \subset \mathbb{R}$. -/
def IsDyadicInterval1D (I : Set ℝ) : Prop := ∃ (ℓ a : ℤ), I = dyadicInterval1D ℓ a

@[simp, grind =] theorem isDyadicInterval1D_iff {I : Set ℝ} :
    IsDyadicInterval1D I ↔ ∃ (ℓ a : ℤ), I = dyadicInterval1D ℓ a := Iff.rfl

/-- Family $\mathcal{D}(Q_0)$ of all dyadic cubes contained in $Q_0 \subseteq \mathbb{R}^d$. -/
def dyadicSubcubes (Q₀ : Set (Fin d → ℝ)) : Set (Set (Fin d → ℝ)) :=
  {Q | IsDyadicCube Q ∧ Q ⊆ Q₀}

@[simp, grind =] theorem mem_dyadicSubcubes_iff {Q₀ Q : Set (Fin d → ℝ)} :
    Q ∈ dyadicSubcubes Q₀ ↔ IsDyadicCube Q ∧ Q ⊆ Q₀ := Iff.rfl

/-- Family $\mathcal{D}(Q_0)$ of all 1D dyadic intervals contained in $Q_0 \subseteq \mathbb{R}$. -/
def dyadicSubintervals1D (Q₀ : Set ℝ) : Set (Set ℝ) := {I | IsDyadicInterval1D I ∧ I ⊆ Q₀}

@[simp, grind =] theorem mem_dyadicSubintervals1D_iff {Q₀ I : Set ℝ} :
    I ∈ dyadicSubintervals1D Q₀ ↔ IsDyadicInterval1D I ∧ I ⊆ Q₀ := Iff.rfl

/-- The half-open unit interval $[0, 1) \subset \mathbb{R}$. -/
def unitIntervalIco : Set ℝ := Set.Ico (0 : ℝ) 1

theorem unitIntervalIco_def : unitIntervalIco = Set.Ico (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_unitIntervalIco_iff {x : ℝ} :
    x ∈ unitIntervalIco ↔ 0 ≤ x ∧ x < 1 := Iff.rfl

/-- The $k$-th origin dyadic interval $[0, 2^{-k}) \subset [0, 1)$. -/
noncomputable def originDyadicIco (k : ℕ) : Set ℝ := Set.Ico (0 : ℝ) (1 / (2 : ℝ) ^ k)

theorem originDyadicIco_def (k : ℕ) :
    originDyadicIco k = Set.Ico (0 : ℝ) (1 / (2 : ℝ) ^ k) := rfl

@[simp, grind =] theorem mem_originDyadicIco_iff {k : ℕ} {x : ℝ} :
    x ∈ originDyadicIco k ↔ 0 ≤ x ∧ x < 1 / (2 : ℝ) ^ k := Iff.rfl

/-- The $k$-th dyadic shell $[2^{-k}, 2^{-(k - 1)}) \subset \mathbb{R}$. -/
noncomputable def dyadicShellIco (k : ℕ) : Set ℝ :=
  Set.Ico (1 / (2 : ℝ) ^ k) (1 / (2 : ℝ) ^ (k - 1))

theorem dyadicShellIco_def (k : ℕ) :
    dyadicShellIco k = Set.Ico (1 / (2 : ℝ) ^ k) (1 / (2 : ℝ) ^ (k - 1)) := rfl

@[simp, grind =] theorem mem_dyadicShellIco_iff {k : ℕ} {x : ℝ} :
    x ∈ dyadicShellIco k ↔ 1 / (2 : ℝ) ^ k ≤ x ∧ x < 1 / (2 : ℝ) ^ (k - 1) := Iff.rfl

theorem mem_dyadicShellIco_succ_iff {k : ℕ} {x : ℝ} :
    x ∈ dyadicShellIco (k + 1) ↔ 1 / (2 : ℝ) ^ (k + 1) ≤ x ∧ x < 1 / (2 : ℝ) ^ k := by
  simp [dyadicShellIco]

/-- Every `TauCeti.dyadicCube` is a `halfOpenCube`. -/
theorem dyadicCube_eq_halfOpenCube (k : ℤ) (m : Fin d → ℤ) :
    TauCeti.dyadicCube k m = halfOpenCube (fun i ↦ (m i : ℝ) * (2 : ℝ) ^ k)
      (fun i ↦ ((m i : ℝ) + 1) * (2 : ℝ) ^ k) := TauCeti.dyadicCube_eq_pi k m

lemma IsDyadicCube.isHalfOpenCube {Q : Set (Fin d → ℝ)} (hQ : IsDyadicCube Q) :
    IsHalfOpenCube Q := by
  rcases hQ with ⟨k, m, rfl⟩
  exact ⟨_, _, fun _ ↦ mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos k),
    dyadicCube_eq_halfOpenCube k m⟩

lemma IsDyadicCube.nonempty {Q : Set (Fin d → ℝ)} (hQ : IsDyadicCube Q) : Q.Nonempty :=
  hQ.isHalfOpenCube.nonempty

@[measurability] lemma IsDyadicCube.measurableSet {Q : Set (Fin d → ℝ)} (hQ : IsDyadicCube Q) :
    MeasurableSet Q := hQ.isHalfOpenCube.measurableSet

private lemma zpow_two_injective : Function.Injective fun k : ℤ ↦ (2 : ℝ) ^ k :=
  (zpow_right_strictMono₀ one_lt_two).injective

/-- In positive dimension, a dyadic cube uniquely determines its level $k$ and position $m$. -/
theorem dyadicCube_inj [NeZero d] {k₁ k₂ : ℤ} {m₁ m₂ : Fin d → ℤ}
    (h : TauCeti.dyadicCube k₁ m₁ = TauCeti.dyadicCube k₂ m₂) : k₁ = k₂ ∧ m₁ = m₂ := by
  have hvol := congrArg volume h
  rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
  have hpow : ((2 : ℝ) ^ k₁) ^ d = ((2 : ℝ) ^ k₂) ^ d :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hvol
  have hk : k₁ = k₂ := zpow_two_injective
    (pow_left_inj₀ (by positivity) (by positivity) (NeZero.ne d) |>.mp hpow)
  subst hk; refine ⟨rfl, ?_⟩; by_contra hne
  have hdisj := (TauCeti.disjoint_dyadicCube (k := k₁) (m := m₁) (m' := m₂)).mpr hne
  rw [h, disjoint_self] at hdisj
  exact (TauCeti.dyadicCube_nonempty k₁ m₂).ne_empty hdisj

lemma IsDyadicInterval1D.isHalfOpenInterval {I : Set ℝ} (hI : IsDyadicInterval1D I) :
    IsHalfOpenInterval I := by
  rcases hI with ⟨ℓ, a, rfl⟩
  exact ⟨_, _, mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _),
    dyadicInterval1D_def ℓ a⟩

lemma dyadicInterval1D_nonempty (ℓ a : ℤ) : (dyadicInterval1D ℓ a).Nonempty :=
  (IsDyadicInterval1D.isHalfOpenInterval ⟨ℓ, a, rfl⟩).nonempty

@[simp] theorem sInf_dyadicInterval1D (ℓ a : ℤ) :
    sInf (dyadicInterval1D ℓ a) = (a : ℝ) * (2 : ℝ) ^ (-ℓ) := by
  rw [dyadicInterval1D_def, csInf_Ico (mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _))]

@[simp] theorem sSup_dyadicInterval1D (ℓ a : ℤ) :
    sSup (dyadicInterval1D ℓ a) = ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := by
  rw [dyadicInterval1D_def, csSup_Ico (mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _))]

/-- A 1D dyadic interval uniquely determines its order $\ell$ and integer position $a$. -/
theorem dyadicInterval1D_inj {ℓ₁ ℓ₂ a₁ a₂ : ℤ}
    (h : dyadicInterval1D ℓ₁ a₁ = dyadicInterval1D ℓ₂ a₂) : ℓ₁ = ℓ₂ ∧ a₁ = a₂ := by
  have hinf := congrArg sInf h; have hsup := congrArg sSup h
  rw [sInf_dyadicInterval1D, sInf_dyadicInterval1D] at hinf
  rw [sSup_dyadicInterval1D, sSup_dyadicInterval1D] at hsup
  have hℓ : ℓ₁ = ℓ₂ := neg_injective (zpow_two_injective (by linarith))
  subst hℓ; exact ⟨rfl, Int.cast_injective (mul_right_cancel₀ (zpow_pos two_pos _).ne' hinf)⟩

lemma dyadicSubcubes_mono {Q₀ Q₁ : Set (Fin d → ℝ)} (h : Q₀ ⊆ Q₁) :
    dyadicSubcubes Q₀ ⊆ dyadicSubcubes Q₁ := fun _ ⟨hQ, hsub⟩ ↦ ⟨hQ, hsub.trans h⟩

lemma dyadicSubintervals1D_mono {Q₀ Q₁ : Set ℝ} (h : Q₀ ⊆ Q₁) :
    dyadicSubintervals1D Q₀ ⊆ dyadicSubintervals1D Q₁ :=
  fun _ ⟨hI, hsub⟩ ↦ ⟨hI, hsub.trans h⟩

/-- The family of dyadic subcubes of any set $Q_0 \subseteq \mathbb{R}^d$ is countable. -/
theorem countable_dyadicSubcubes (Q₀ : Set (Fin d → ℝ)) : (dyadicSubcubes Q₀).Countable := by
  refine (Set.countable_range fun p : ℤ × (Fin d → ℤ) ↦ TauCeti.dyadicCube p.1 p.2).mono ?_
  rintro _ ⟨⟨k, m, rfl⟩, _⟩; exact ⟨⟨k, m⟩, rfl⟩

/-- The family of 1D dyadic subintervals of any set $Q_0 \subseteq \mathbb{R}$ is countable. -/
theorem countable_dyadicSubintervals1D (Q₀ : Set ℝ) : (dyadicSubintervals1D Q₀).Countable := by
  refine (Set.countable_range fun p : ℤ × ℤ ↦ dyadicInterval1D p.1 p.2).mono ?_
  rintro _ ⟨⟨ℓ, a, rfl⟩, _⟩; exact ⟨⟨ℓ, a⟩, rfl⟩

@[simp] theorem originDyadicIco_zero : originDyadicIco 0 = unitIntervalIco := by
  simp [originDyadicIco, unitIntervalIco]

lemma originDyadicIco_eq_dyadicInterval1D (k : ℕ) :
    originDyadicIco k = dyadicInterval1D (k : ℤ) 0 := by
  rw [originDyadicIco, dyadicInterval1D_def]; simp [zpow_neg, one_div]

lemma dyadicShellIco_succ_eq_dyadicInterval1D (k : ℕ) :
    dyadicShellIco (k + 1) = dyadicInterval1D ((k : ℤ) + 1) 1 := by
  rw [dyadicShellIco, dyadicInterval1D_def]
  simp only [Nat.add_sub_cancel, Int.cast_one, one_mul]
  have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  have h1 : (2 : ℝ) ^ (-((k : ℤ) + 1)) = 1 / (2 : ℝ) ^ (k + 1) := by
    rw [zpow_neg, one_div, hcast, zpow_natCast]
  rw [h1]; congr 1; rw [pow_succ]; field_simp; ring

lemma isDyadicInterval1D_originDyadicIco (k : ℕ) : IsDyadicInterval1D (originDyadicIco k) :=
  ⟨k, 0, originDyadicIco_eq_dyadicInterval1D k⟩

lemma isDyadicInterval1D_dyadicShellIco_succ (k : ℕ) :
    IsDyadicInterval1D (dyadicShellIco (k + 1)) :=
  ⟨(k : ℤ) + 1, 1, dyadicShellIco_succ_eq_dyadicInterval1D k⟩

lemma originDyadicIco_anti : Antitone originDyadicIco := fun _ _ hkl _ hx ↦
  ⟨hx.1, hx.2.trans_le (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two hkl))⟩

lemma originDyadicIco_subset_unitIntervalIco (k : ℕ) : originDyadicIco k ⊆ unitIntervalIco :=
  originDyadicIco_zero ▸ originDyadicIco_anti (Nat.zero_le k)

lemma originDyadicIco_mem_dyadicSubintervals1D {Q₀ : Set ℝ} (hQ₀ : unitIntervalIco ⊆ Q₀)
    (k : ℕ) : originDyadicIco k ∈ dyadicSubintervals1D Q₀ :=
  ⟨isDyadicInterval1D_originDyadicIco k, (originDyadicIco_subset_unitIntervalIco k).trans hQ₀⟩

lemma dyadicShellIco_succ_subset_originDyadicIco (k : ℕ) :
    dyadicShellIco (k + 1) ⊆ originDyadicIco k := fun _ hx ↦
  ⟨le_trans (by positivity) (mem_dyadicShellIco_succ_iff.mp hx).1,
    (mem_dyadicShellIco_succ_iff.mp hx).2⟩

lemma dyadicShellIco_subset_originDyadicIco {k n : ℕ} (hkn : k + 1 ≤ n) :
    dyadicShellIco n ⊆ originDyadicIco k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hkn)
  exact (dyadicShellIco_succ_subset_originDyadicIco m).trans (originDyadicIco_anti (by omega))

lemma dyadicShellIco_succ_subset_unitIntervalIco (k : ℕ) :
    dyadicShellIco (k + 1) ⊆ unitIntervalIco :=
  (dyadicShellIco_succ_subset_originDyadicIco k).trans (originDyadicIco_subset_unitIntervalIco k)

/-- The set difference $[0, 2^{-k}) \setminus [0, 2^{-(k+1)})$ is $[2^{-(k+1)}, 2^{-k})$. -/
theorem originDyadicIco_diff_succ (k : ℕ) :
    originDyadicIco k \ originDyadicIco (k + 1) = dyadicShellIco (k + 1) := by
  ext x
  simp only [Set.mem_sdiff, mem_originDyadicIco_iff, mem_dyadicShellIco_succ_iff, not_and, not_lt]
  exact ⟨fun ⟨⟨hx0, hxk⟩, hnot⟩ ↦ ⟨hnot hx0, hxk⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨⟨le_trans (by positivity) hlo, hhi⟩, fun _ ↦ hlo⟩⟩

/-- Every origin dyadic interval splits into the next origin interval and its dyadic shell. -/
theorem originDyadicIco_succ_union_dyadicShellIco (k : ℕ) :
    originDyadicIco (k + 1) ∪ dyadicShellIco (k + 1) = originDyadicIco k := by
  rw [← originDyadicIco_diff_succ k, Set.union_sdiff_cancel (originDyadicIco_anti (Nat.le_succ k))]

lemma disjoint_originDyadicIco_succ_dyadicShellIco (k : ℕ) :
    Disjoint (originDyadicIco (k + 1)) (dyadicShellIco (k + 1)) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦
    not_lt_of_ge (mem_dyadicShellIco_succ_iff.mp h2).1 (mem_originDyadicIco_iff.mp h1).2

/-- The dyadic shells $[2^{-(k+1)}, 2^{-k})$ ($k \in \mathbb{N}$) are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicShellIco_succ :
    Pairwise fun j k : ℕ ↦ Disjoint (dyadicShellIco (j + 1)) (dyadicShellIco (k + 1)) := by
  intro j k hjk
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hjk.symm)).symm
  refine Set.disjoint_left.2 fun x hj hk ↦ ?_
  have hle : (1 / (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ (j + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hlt)
  linarith [(mem_dyadicShellIco_succ_iff.mp hj).1, (mem_dyadicShellIco_succ_iff.mp hk).2]

@[simp] theorem volume_real_originDyadicIco (k : ℕ) :
    volume.real (originDyadicIco k) = 1 / (2 : ℝ) ^ k := by
  rw [originDyadicIco, Real.volume_real_Ico_of_le (by positivity), sub_zero]

@[simp] theorem volume_real_dyadicShellIco_succ (k : ℕ) :
    volume.real (dyadicShellIco (k + 1)) = 1 / (2 : ℝ) ^ (k + 1) := by
  rw [dyadicShellIco_succ_eq_dyadicInterval1D, volume_real_dyadicInterval1D, zpow_neg, one_div]
  norm_cast

lemma originDyadicIco_injective : Function.Injective originDyadicIco := fun _ _ h ↦ by
  have hvol := congrArg (fun s ↦ (volume.real s)⁻¹) h
  simp only [volume_real_originDyadicIco, one_div, inv_inv] at hvol
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast hvol)

/-- For $x \in (2^{-(n+1)}, 2^{-n}]$, $\lfloor -\log_2 x \rfloor = n$. -/
theorem floor_neg_logb_two_of_mem_Ioc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioc (1 / (2 : ℝ) ^ (n + 1)) (1 / (2 : ℝ) ^ n)) :
    ⌊-Real.logb 2 x⌋ = (n : ℤ) := by
  have hlo : (n : ℝ) ≤ -Real.logb 2 x := by
    have := Real.logb_le_logb_of_le one_lt_two (lt_trans (by positivity) hx.1) hx.2
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
      Real.logb_rpow two_pos one_lt_two.ne'] at this; linarith
  have hhi : -Real.logb 2 x < (n : ℝ) + 1 := by
    have := Real.logb_lt_logb one_lt_two (by positivity) hx.1
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
      Real.logb_rpow two_pos one_lt_two.ne', Nat.cast_add, Nat.cast_one] at this; linarith
  exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

lemma floor_neg_logb_two_of_mem_Ioo {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (2 : ℝ) ^ (n + 1)) (1 / (2 : ℝ) ^ n)) :
    ⌊-Real.logb 2 x⌋ = (n : ℤ) := floor_neg_logb_two_of_mem_Ioc ⟨hx.1, hx.2.le⟩

/-- Almost everywhere on $[2^{-(n+1)}, 2^{-n})$, $\lfloor -\log_2 x \rfloor = n$. -/
theorem ae_eq_floor_neg_logb_two_dyadicShellIco (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (dyadicShellIco (n + 1)), ⌊-Real.logb 2 x⌋ = (n : ℤ) := by
  have hIoo : Set.Ioo (1 / (2 : ℝ) ^ (n + 1)) (1 / (2 : ℝ) ^ n) =ᵐ[volume]
      dyadicShellIco (n + 1) := by rw [dyadicShellIco, Nat.add_sub_cancel]; exact Ioo_ae_eq_Ico
  rw [Measure.restrict_congr_set hIoo.symm, ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun _ hx ↦ floor_neg_logb_two_of_mem_Ioo hx

/-- Positive witness: dyadic cubes exist in every dimension $d$. -/
theorem exists_isDyadicCube (d : ℕ) : ∃ Q : Set (Fin d → ℝ), IsDyadicCube Q :=
  ⟨TauCeti.dyadicCube 0 0, 0, 0, rfl⟩

/-- Negative witness: the empty set is not a dyadic cube. -/
theorem not_isDyadicCube_empty (d : ℕ) : ¬ IsDyadicCube (∅ : Set (Fin d → ℝ)) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Negative witness: there exists a subset of $\mathbb{R}^d$ that is not a dyadic cube. -/
theorem exists_not_isDyadicCube (d : ℕ) : ∃ Q : Set (Fin d → ℝ), ¬ IsDyadicCube Q :=
  ⟨∅, not_isDyadicCube_empty d⟩

/-- Positive witness: 1D dyadic intervals exist. -/
theorem exists_isDyadicInterval1D : ∃ I : Set ℝ, IsDyadicInterval1D I :=
  ⟨unitIntervalIco, 0, 0, by
    rw [← originDyadicIco_zero, originDyadicIco_eq_dyadicInterval1D]; rfl⟩

/-- Negative witness: the empty set is not a 1D dyadic interval. -/
theorem not_isDyadicInterval1D_empty : ¬ IsDyadicInterval1D (∅ : Set ℝ) :=
  fun h ↦ h.isHalfOpenInterval.nonempty.ne_empty rfl

/-- Negative witness: there exists a subset of $\mathbb{R}$ that is not a 1D dyadic interval. -/
theorem exists_not_isDyadicInterval1D : ∃ I : Set ℝ, ¬ IsDyadicInterval1D I :=
  ⟨∅, not_isDyadicInterval1D_empty⟩

end DyadicFamilies

/-! ### 3. Dyadic Children, 1D Halves, and Local Integrability -/

section ChildrenAndLocalIntegrability

variable {d : ℕ}

/-- The $\varepsilon$-th dyadic child of `TauCeti.dyadicCube k m` at level $k - 1$. -/
def dyadicChildCube (k : ℤ) (m : Fin d → ℤ) (ε : Fin d → Bool) : Set (Fin d → ℝ) :=
  TauCeti.dyadicCube (k - 1) (fun i ↦ 2 * m i + if ε i then 1 else 0)

theorem dyadicChildCube_def (k : ℤ) (m : Fin d → ℤ) (ε : Fin d → Bool) :
    dyadicChildCube k m ε =
      TauCeti.dyadicCube (k - 1) (fun i ↦ 2 * m i + if ε i then 1 else 0) := rfl

/-- The family $\mathrm{ch}(Q)$ of maximal strict dyadic subcubes of $Q$. -/
def dyadicChildren (Q : Set (Fin d → ℝ)) : Set (Set (Fin d → ℝ)) :=
  {R | IsDyadicCube R ∧ R ⊂ Q ∧ ∀ R', IsDyadicCube R' → R ⊆ R' → R' ⊂ Q → R' = R}

@[simp, grind =] theorem mem_dyadicChildren_iff {Q R : Set (Fin d → ℝ)} :
    R ∈ dyadicChildren Q ↔ IsDyadicCube R ∧ R ⊂ Q ∧
      ∀ R', IsDyadicCube R' → R ⊆ R' → R' ⊂ Q → R' = R := Iff.rfl

/-- Distinct dyadic children of `TauCeti.dyadicCube k m` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicChildCube (k : ℤ) (m : Fin d → ℤ) :
    Pairwise fun ε₁ ε₂ : Fin d → Bool ↦
      Disjoint (dyadicChildCube k m ε₁) (dyadicChildCube k m ε₂) := by
  intro ε₁ ε₂ hne
  rw [dyadicChildCube, dyadicChildCube, TauCeti.disjoint_dyadicCube]
  intro heq; apply hne; ext i; have hi := congrFun heq i
  cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2] at hi ⊢

/-- A dyadic cube is the union of its $2^d$ dyadic children. -/
theorem iUnion_dyadicChildCube (k : ℤ) (m : Fin d → ℤ) :
    (⋃ ε : Fin d → Bool, dyadicChildCube k m ε) = TauCeti.dyadicCube k m := by
  ext x; simp only [Set.mem_iUnion, dyadicChildCube, TauCeti.mem_dyadicCube]; constructor
  · rintro ⟨ε, hε⟩
    have hpar := TauCeti.dyadicIndex_add_one (k - 1) x
    rw [sub_add_cancel] at hpar; rw [hpar, hε]; ext i; cases ε i <;> simp <;> omega
  · intro hx
    refine ⟨fun i ↦ decide (TauCeti.dyadicIndex (k - 1) x i % 2 ≠ 0), ?_⟩
    have hpar := TauCeti.dyadicIndex_add_one (k - 1) x
    rw [sub_add_cancel] at hpar; ext i
    have hdiv : ⌊x i / 2 ^ (k - 1)⌋ / 2 = m i := by
      simpa [TauCeti.dyadicIndex_apply] using congrFun (hpar.symm.trans hx) i
    simp only [TauCeti.dyadicIndex_apply]
    by_cases h0 : ⌊x i / 2 ^ (k - 1)⌋ % 2 = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero]; omega
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]; omega

private lemma dyadicCube_le_of_subset [NeZero d] {j k : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hsub : TauCeti.dyadicCube j m₁ ⊆ TauCeti.dyadicCube k m₂) : j ≤ k := by
  have hvol := measure_mono (μ := volume) hsub
  rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
  by_contra hlt
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol)
    (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (by omega)) (by positivity) (NeZero.ne d))

private lemma dyadicCube_ssubset_iff_lt [NeZero d] {j k : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hsub : TauCeti.dyadicCube j m₁ ⊆ TauCeti.dyadicCube k m₂) :
    (TauCeti.dyadicCube j m₁ ⊂ TauCeti.dyadicCube k m₂) ↔ j < k := by
  refine ⟨fun hss ↦ lt_of_le_of_ne (dyadicCube_le_of_subset hsub) fun hjk ↦ hss.2 ?_,
    fun hlt ↦ ⟨hsub, fun hrev ↦ ?_⟩⟩
  · subst hjk; obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty j m₁
    have hne : m₁ = m₂ := by
      rw [← not_ne_iff, ← TauCeti.disjoint_dyadicCube (k := j), Set.not_disjoint_iff]
      exact ⟨x, hx, hsub hx⟩
    rw [hne]
  · have := (dyadicCube_inj (Subset.antisymm hsub hrev)).1; omega

/-- In positive dimension, the maximal strict dyadic subcubes of `TauCeti.dyadicCube k m` are
precisely the $2^d$ cubes `dyadicChildCube k m ε`. -/
theorem dyadicChildren_dyadicCube [NeZero d] (k : ℤ) (m : Fin d → ℤ) :
    dyadicChildren (TauCeti.dyadicCube k m) = Set.range (dyadicChildCube k m) := by
  ext R; simp only [mem_dyadicChildren_iff, Set.mem_range]; constructor
  · rintro ⟨⟨j, m', rfl⟩, hss, hmax⟩
    have hlt : j < k := (dyadicCube_ssubset_iff_lt hss.1).mp hss
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty j m'
    obtain ⟨ε, hxε⟩ := Set.mem_iUnion.mp (iUnion_dyadicChildCube k m ▸ hss.1 hx)
    have hsubε : TauCeti.dyadicCube j m' ⊆ dyadicChildCube k m ε :=
      (TauCeti.dyadicCube_subset_or_disjoint (by omega) m' _).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hx hxε
    have hε_sub : dyadicChildCube k m ε ⊆ TauCeti.dyadicCube k m :=
      iUnion_dyadicChildCube k m ▸ Set.subset_iUnion _ ε
    exact ⟨ε, hmax _ ⟨k - 1, _, rfl⟩ hsubε ((dyadicCube_ssubset_iff_lt hε_sub).mpr (by omega))⟩
  · rintro ⟨ε, rfl⟩
    have hsub : dyadicChildCube k m ε ⊆ TauCeti.dyadicCube k m :=
      iUnion_dyadicChildCube k m ▸ Set.subset_iUnion _ ε
    refine ⟨⟨k - 1, _, rfl⟩, (dyadicCube_ssubset_iff_lt hsub).mpr (by omega), ?_⟩
    rintro R' ⟨j, m', rfl⟩ hRsub hRss
    have hjlt : j < k := (dyadicCube_ssubset_iff_lt hRss.1).mp hRss
    have hge : k - 1 ≤ j := dyadicCube_le_of_subset hRsub
    obtain rfl : j = k - 1 := by omega
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty (k - 1) (fun i ↦ 2 * m i + if ε i then 1 else 0)
    have hmem := hRsub hx
    rw [TauCeti.mem_dyadicCube] at hx hmem; rw [dyadicChildCube, ← hmem, hx]

/-- The left half $[a, (a + b) / 2)$ of a half-open interval $[a, b)$. -/
noncomputable def leftHalfIco (a b : ℝ) : Set ℝ := Set.Ico a ((a + b) / 2)

theorem leftHalfIco_def (a b : ℝ) : leftHalfIco a b = Set.Ico a ((a + b) / 2) := rfl

@[simp, grind =] theorem mem_leftHalfIco_iff {a b x : ℝ} :
    x ∈ leftHalfIco a b ↔ a ≤ x ∧ x < (a + b) / 2 := Iff.rfl

/-- The right half $[(a + b) / 2, b)$ of a half-open interval $[a, b)$. -/
noncomputable def rightHalfIco (a b : ℝ) : Set ℝ := Set.Ico ((a + b) / 2) b

theorem rightHalfIco_def (a b : ℝ) : rightHalfIco a b = Set.Ico ((a + b) / 2) b := rfl

@[simp, grind =] theorem mem_rightHalfIco_iff {a b x : ℝ} :
    x ∈ rightHalfIco a b ↔ (a + b) / 2 ≤ x ∧ x < b := Iff.rfl

/-- The left half of a bounded interval $I$, defined via $\inf I$ and $\sup I$. -/
noncomputable def leftHalfSet (I : Set ℝ) : Set ℝ := leftHalfIco (sInf I) (sSup I)

theorem leftHalfSet_def (I : Set ℝ) : leftHalfSet I = leftHalfIco (sInf I) (sSup I) := rfl

/-- The right half of a bounded interval $I$, defined via $\inf I$ and $\sup I$. -/
noncomputable def rightHalfSet (I : Set ℝ) : Set ℝ := rightHalfIco (sInf I) (sSup I)

theorem rightHalfSet_def (I : Set ℝ) : rightHalfSet I = rightHalfIco (sInf I) (sSup I) := rfl

@[simp] theorem leftHalfSet_Ico {a b : ℝ} (hab : a < b) :
    leftHalfSet (Set.Ico a b) = leftHalfIco a b := by rw [leftHalfSet, csInf_Ico hab, csSup_Ico hab]

@[simp] theorem rightHalfSet_Ico {a b : ℝ} (hab : a < b) :
    rightHalfSet (Set.Ico a b) = rightHalfIco a b := by
  rw [rightHalfSet, csInf_Ico hab, csSup_Ico hab]

@[simp] theorem leftHalfSet_originDyadicIco (k : ℕ) :
    leftHalfSet (originDyadicIco k) = originDyadicIco (k + 1) := by
  rw [originDyadicIco, leftHalfSet_Ico (by positivity), leftHalfIco, originDyadicIco]
  congr 1; rw [pow_succ]; ring

@[simp] theorem rightHalfSet_originDyadicIco (k : ℕ) :
    rightHalfSet (originDyadicIco k) = dyadicShellIco (k + 1) := by
  rw [originDyadicIco, rightHalfSet_Ico (by positivity), rightHalfIco, dyadicShellIco,
    Nat.add_sub_cancel]; congr 1; rw [pow_succ]; ring

lemma leftHalfIco_union_rightHalfIco {a b : ℝ} (hab : a ≤ b) :
    leftHalfIco a b ∪ rightHalfIco a b = Set.Ico a b :=
  Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)

lemma leftHalfIco_subset_Ico {a b : ℝ} (hab : a ≤ b) : leftHalfIco a b ⊆ Set.Ico a b :=
  leftHalfIco_union_rightHalfIco hab ▸ Set.subset_union_left

lemma rightHalfIco_subset_Ico {a b : ℝ} (hab : a ≤ b) : rightHalfIco a b ⊆ Set.Ico a b :=
  leftHalfIco_union_rightHalfIco hab ▸ Set.subset_union_right

lemma disjoint_leftHalfIco_rightHalfIco (a b : ℝ) :
    Disjoint (leftHalfIco a b) (rightHalfIco a b) :=
  Set.disjoint_left.2 fun _ hL hR ↦ not_lt_of_ge hR.1 hL.2

@[simp] theorem volume_real_leftHalfIco {a b : ℝ} (hab : a ≤ b) :
    volume.real (leftHalfIco a b) = (b - a) / 2 := by
  rw [leftHalfIco, Real.volume_real_Ico_of_le (by linarith)]; ring

@[simp] theorem volume_real_rightHalfIco {a b : ℝ} (hab : a ≤ b) :
    volume.real (rightHalfIco a b) = (b - a) / 2 := by
  rw [rightHalfIco, Real.volume_real_Ico_of_le (by linarith)]; ring

/-- Local integrability over non-degenerate half-open cubes $Q \subseteq Q_0$. -/
def IsLocallyCubeIntegrable (Q₀ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ Q, IsHalfOpenCube Q → Q ⊆ Q₀ → IntegrableOn f Q volume

@[simp, grind =] theorem isLocallyCubeIntegrable_iff {Q₀ : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} :
    IsLocallyCubeIntegrable Q₀ f ↔
      ∀ Q, IsHalfOpenCube Q → Q ⊆ Q₀ → IntegrableOn f Q volume := Iff.rfl

/-- Local integrability over non-degenerate half-open intervals $[a, b) \subseteq Q_0$. -/
def IsLocallyIntervalIntegrable (Q₀ : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Set.Ico a b ⊆ Q₀ → IntegrableOn f (Set.Ico a b) volume

@[simp, grind =] theorem isLocallyIntervalIntegrable_iff {Q₀ : Set ℝ} {f : ℝ → ℝ} :
    IsLocallyIntervalIntegrable Q₀ f ↔
      ∀ a b : ℝ, a < b → Set.Ico a b ⊆ Q₀ → IntegrableOn f (Set.Ico a b) volume := Iff.rfl

/-- Positive witness: constant functions are locally cube-integrable. -/
theorem isLocallyCubeIntegrable_const (Q₀ : Set (Fin d → ℝ)) (c : ℝ) :
    IsLocallyCubeIntegrable Q₀ (fun _ ↦ c) :=
  fun _ hQ _ ↦ integrableOn_const (hs := hQ.volume_ne_top)

/-- Positive witness: constant functions are locally interval-integrable. -/
theorem isLocallyIntervalIntegrable_const (Q₀ : Set ℝ) (c : ℝ) :
    IsLocallyIntervalIntegrable Q₀ (fun _ ↦ c) :=
  fun _ _ hab _ ↦ integrableOn_const (hs := (isHalfOpenInterval_Ico hab).volume_ne_top)

/-- Negative witness: $x \mapsto x^{-1}$ is not locally interval-integrable on $[0, 1)$. -/
theorem not_isLocallyIntervalIntegrable_inv_unitIntervalIco :
    ¬ IsLocallyIntervalIntegrable unitIntervalIco (fun x : ℝ ↦ x⁻¹) := by
  intro h
  have hint_oc := (integrableOn_congr_set_ae Ico_ae_eq_Ioc).mp (h 0 1 zero_lt_one Subset.rfl)
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_oc
  rcases intervalIntegrable_inv_iff.mp h1 with heq | hnot
  · norm_num at heq
  · exact hnot (by simp)

/-- Negative witness: there exists a function failing `IsLocallyIntervalIntegrable` on $[0, 1)$. -/
theorem exists_not_isLocallyIntervalIntegrable :
    ∃ f : ℝ → ℝ, ¬ IsLocallyIntervalIntegrable unitIntervalIco f :=
  ⟨fun x ↦ x⁻¹, not_isLocallyIntervalIntegrable_inv_unitIntervalIco⟩

/-- Negative witness: in positive dimension, there exists a function failing
`IsLocallyCubeIntegrable` on $[0, 1)^d$. -/
theorem exists_not_isLocallyCubeIntegrable [NeZero d] :
    ∃ f : (Fin d → ℝ) → ℝ, ¬ IsLocallyCubeIntegrable (unitCube d) f := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨fun x ↦ (x i₀)⁻¹, fun h ↦ ?_⟩
  have hint : IntegrableOn (fun x : Fin d → ℝ ↦ (x i₀)⁻¹) (unitCube d) volume :=
    h (unitCube d) (isHalfOpenCube_unitCube d) Subset.rfl
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ico]⟩
  have hpi : volume.restrict (unitCube d) = Measure.pi (fun _ : Fin d ↦ μ₁) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving (Function.eval i₀) (Measure.pi fun _ : Fin d ↦ μ₁) μ₁ :=
    measurePreserving_eval (μ := fun _ : Fin d ↦ μ₁) i₀
  have hint_pi : Integrable ((fun t : ℝ ↦ t⁻¹) ∘ Function.eval i₀)
      (Measure.pi fun _ : Fin d ↦ μ₁) := by rwa [IntegrableOn, hpi] at hint
  have h1d : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ico (0 : ℝ) 1) volume :=
    (hmp.integrable_comp measurable_inv.aestronglyMeasurable).mp hint_pi
  exact not_isLocallyIntervalIntegrable_inv_unitIntervalIco fun _ _ _ hsub ↦ h1d.mono_set hsub

end ChildrenAndLocalIntegrability

/-! ### 4. Martingale Differences and the Dyadic Square Function -/

section MartingaleDifferencesAndSquareFunction

variable {d : ℕ}

/-- The dyadic martingale difference $\Delta_Q f$ on $Q = \mathrm{dyadicCube}(k, m)$. -/
noncomputable def dyadicDiff (k : ℤ) (m : Fin d → ℤ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (∑ ε : Fin d → Bool,
      (dyadicChildCube k m ε).indicator (fun _ ↦ ⨍ y in dyadicChildCube k m ε, f y ∂volume) x) -
    (TauCeti.dyadicCube k m).indicator (fun _ ↦ ⨍ y in TauCeti.dyadicCube k m, f y ∂volume) x

theorem dyadicDiff_def (k : ℤ) (m : Fin d → ℤ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    dyadicDiff k m f x =
      (∑ ε : Fin d → Bool,
          (dyadicChildCube k m ε).indicator
            (fun _ ↦ ⨍ y in dyadicChildCube k m ε, f y ∂volume) x) -
        (TauCeti.dyadicCube k m).indicator
          (fun _ ↦ ⨍ y in TauCeti.dyadicCube k m, f y ∂volume) x := rfl

/-- The 1D martingale difference on a half-open interval $[a, b)$. -/
noncomputable def intervalDiff (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (leftHalfIco a b).indicator (fun _ ↦ ⨍ y in leftHalfIco a b, f y ∂volume) x +
    (rightHalfIco a b).indicator (fun _ ↦ ⨍ y in rightHalfIco a b, f y ∂volume) x -
    (Set.Ico a b).indicator (fun _ ↦ ⨍ y in Set.Ico a b, f y ∂volume) x

theorem intervalDiff_def (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalDiff a b f x =
      (leftHalfIco a b).indicator (fun _ ↦ ⨍ y in leftHalfIco a b, f y ∂volume) x +
        (rightHalfIco a b).indicator (fun _ ↦ ⨍ y in rightHalfIco a b, f y ∂volume) x -
        (Set.Ico a b).indicator (fun _ ↦ ⨍ y in Set.Ico a b, f y ∂volume) x := rfl

/-- The 1D dyadic martingale difference $\Delta_I f$ on a bounded interval $I$. -/
noncomputable def dyadicDiff1D (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  intervalDiff (sInf I) (sSup I) f x

theorem dyadicDiff1D_def (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dyadicDiff1D I f x = intervalDiff (sInf I) (sSup I) f x := rfl

@[simp] theorem dyadicDiff1D_Ico {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (x : ℝ) :
    dyadicDiff1D (Set.Ico a b) f x = intervalDiff a b f x := by
  rw [dyadicDiff1D, csInf_Ico hab, csSup_Ico hab]

lemma dyadicDiff_of_notMem {k : ℤ} {m : Fin d → ℤ} {f : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hx : x ∉ TauCeti.dyadicCube k m) : dyadicDiff k m f x = 0 := by
  rw [dyadicDiff, Set.indicator_of_notMem hx, sub_zero]
  exact Finset.sum_eq_zero fun ε _ ↦ Set.indicator_of_notMem
    (fun hε ↦ hx (iUnion_dyadicChildCube k m ▸ Set.mem_iUnion.mpr ⟨ε, hε⟩)) _

lemma dyadicDiff_of_mem_child {k : ℤ} {m : Fin d → ℤ} {ε : Fin d → Bool}
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hx : x ∈ dyadicChildCube k m ε) :
    dyadicDiff k m f x =
      (⨍ y in dyadicChildCube k m ε, f y ∂volume) -
        (⨍ y in TauCeti.dyadicCube k m, f y ∂volume) := by
  have hxQ : x ∈ TauCeti.dyadicCube k m := iUnion_dyadicChildCube k m ▸ Set.mem_iUnion.mpr ⟨ε, hx⟩
  rw [dyadicDiff, Set.indicator_of_mem hxQ]; congr 1
  rw [Finset.sum_eq_single ε
    (fun ε' _ hne ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_dyadicChildCube k m hne.symm) hx) _)
    (fun h ↦ (h (Finset.mem_univ ε)).elim), Set.indicator_of_mem hx]

lemma intervalDiff_of_notMem {a b x : ℝ} (hx : x ∉ Set.Ico a b) (f : ℝ → ℝ) :
    intervalDiff a b f x = 0 := by
  by_cases hab : a ≤ b
  · have hx' : x ∉ leftHalfIco a b ∧ x ∉ rightHalfIco a b := by
      rwa [← leftHalfIco_union_rightHalfIco hab, Set.mem_union, not_or] at hx
    rw [intervalDiff, Set.indicator_of_notMem hx'.1, Set.indicator_of_notMem hx'.2,
      Set.indicator_of_notMem hx]; ring
  · have hxL : x ∉ leftHalfIco a b := fun h ↦ hab (by linarith [h.1, h.2])
    have hxR : x ∉ rightHalfIco a b := fun h ↦ hab (by linarith [h.1, h.2])
    rw [intervalDiff, Set.indicator_of_notMem hxL, Set.indicator_of_notMem hxR,
      Set.indicator_of_notMem hx]; ring

lemma intervalDiff_of_mem_left {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ leftHalfIco a b) :
    intervalDiff a b f x =
      (⨍ y in leftHalfIco a b, f y ∂volume) - (⨍ y in Set.Ico a b, f y ∂volume) := by
  have hxR := Set.disjoint_left.mp (disjoint_leftHalfIco_rightHalfIco a b) hx
  rw [intervalDiff, Set.indicator_of_mem hx, Set.indicator_of_notMem hxR,
    Set.indicator_of_mem (leftHalfIco_subset_Ico hab hx), add_zero]

lemma intervalDiff_of_mem_right {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ rightHalfIco a b) :
    intervalDiff a b f x =
      (⨍ y in rightHalfIco a b, f y ∂volume) - (⨍ y in Set.Ico a b, f y ∂volume) := by
  have hxL := Set.disjoint_right.mp (disjoint_leftHalfIco_rightHalfIco a b) hx
  rw [intervalDiff, Set.indicator_of_notMem hxL, Set.indicator_of_mem hx,
    Set.indicator_of_mem (rightHalfIco_subset_Ico hab hx), zero_add]

/-- The average of an integrable function on $[a, b)$ is the midpoint of its half-averages. -/
theorem setAverage_Ico_eq_half_add {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico a b) volume) :
    (⨍ y in Set.Ico a b, f y ∂volume) =
      ((⨍ y in leftHalfIco a b, f y ∂volume) + (⨍ y in rightHalfIco a b, f y ∂volume)) / 2 := by
  have hint : ∫ y in Set.Ico a b, f y =
      (∫ y in leftHalfIco a b, f y) + (∫ y in rightHalfIco a b, f y) := by
    rw [← leftHalfIco_union_rightHalfIco hab.le,
      setIntegral_union (disjoint_leftHalfIco_rightHalfIco a b) measurableSet_Ico
        (hf.mono_set (leftHalfIco_subset_Ico hab.le))
        (hf.mono_set (rightHalfIco_subset_Ico hab.le))]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [setAverage_eq, smul_eq_mul, Real.volume_real_Ico_of_le hab.le,
    volume_real_leftHalfIco hab.le, volume_real_rightHalfIco hab.le, hint]; field_simp

/-- On the right half of $[a, b)$, `intervalDiff` is the negative of the left-minus-parent
average. -/
theorem intervalDiff_of_mem_right_neg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico a b) volume) {x : ℝ} (hx : x ∈ rightHalfIco a b) :
    intervalDiff a b f x =
      -((⨍ y in leftHalfIco a b, f y ∂volume) - (⨍ y in Set.Ico a b, f y ∂volume)) := by
  rw [intervalDiff_of_mem_right hab.le f hx, setAverage_Ico_eq_half_add hab hf]; ring

/-- For $x \in [a, b)$, $|\Delta_{[a, b)} f(x)| = |\langle f \rangle_{I_L} -
\langle f \rangle_{[a, b)}|$. -/
theorem abs_intervalDiff_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico a b) volume) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    |intervalDiff a b f x| =
      |(⨍ y in leftHalfIco a b, f y ∂volume) - (⨍ y in Set.Ico a b, f y ∂volume)| := by
  rcases leftHalfIco_union_rightHalfIco hab.le ▸ hx with hxL | hxR
  · rw [intervalDiff_of_mem_left hab.le f hxL]
  · rw [intervalDiff_of_mem_right_neg hab hf hxR, abs_neg]

/-- On $[0, 2^{-(k+1)})$, $\Delta_{[0, 2^{-k})} f$ equals $\langle f \rangle_{J_{k+1}} -
\langle f \rangle_{J_k}$. -/
theorem dyadicDiff1D_originDyadicIco_of_mem_succ {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ originDyadicIco (k + 1)) :
    dyadicDiff1D (originDyadicIco k) f x =
      (⨍ y in originDyadicIco (k + 1), f y ∂volume) -
        (⨍ y in originDyadicIco k, f y ∂volume) := by
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
  have hL : leftHalfIco 0 (1 / (2 : ℝ) ^ k) = originDyadicIco (k + 1) :=
    leftHalfSet_Ico hpos ▸ leftHalfSet_originDyadicIco k
  rw [originDyadicIco_def k, dyadicDiff1D_Ico hpos,
    intervalDiff_of_mem_left hpos.le f (hL.symm ▸ hx), hL]

/-- Integral formula for $\Delta_{[0, 2^{-k})} f$ on $[0, 2^{-(k+1)})$ via open intervals. -/
theorem dyadicDiff1D_originDyadicIco_eq_sub_setIntegral_Ioo {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ originDyadicIco (k + 1)) :
    dyadicDiff1D (originDyadicIco k) f x =
      (2 : ℝ) ^ (k + 1) * (∫ y in Set.Ioo (0 : ℝ) (1 / (2 : ℝ) ^ (k + 1)), f y) -
        (2 : ℝ) ^ k * (∫ y in Set.Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k), f y) := by
  rw [dyadicDiff1D_originDyadicIco_of_mem_succ hx]
  simp only [setAverage_eq, smul_eq_mul, volume_real_originDyadicIco]
  rw [originDyadicIco_def, originDyadicIco_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm,
    setIntegral_congr_set Ioo_ae_eq_Ico.symm]; simp [one_div]

/-- For $x \in [0, 2^{-k})$, $|\Delta_{J_k} f(x)| = |\langle f \rangle_{J_{k+1}} -
\langle f \rangle_{J_k}|$. -/
theorem abs_dyadicDiff1D_originDyadicIco_eq {k : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (originDyadicIco k) volume) {x : ℝ} (hx : x ∈ originDyadicIco k) :
    |dyadicDiff1D (originDyadicIco k) f x| =
      |(⨍ y in originDyadicIco (k + 1), f y ∂volume) -
        (⨍ y in originDyadicIco k, f y ∂volume)| := by
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
  have hL : leftHalfIco 0 (1 / (2 : ℝ) ^ k) = originDyadicIco (k + 1) :=
    leftHalfSet_Ico hpos ▸ leftHalfSet_originDyadicIco k
  rw [originDyadicIco_def k, dyadicDiff1D_Ico hpos, abs_intervalDiff_eq hpos hf hx, hL]

lemma intervalDiff_congr_of_eqOn {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Ico a b)) (x : ℝ) :
    intervalDiff a b f x = intervalDiff a b g x := by
  have hiL : ∫ y in leftHalfIco a b, f y = ∫ y in leftHalfIco a b, g y :=
    setIntegral_congr_fun measurableSet_Ico (hfg.mono (leftHalfIco_subset_Ico hab))
  have hiR : ∫ y in rightHalfIco a b, f y = ∫ y in rightHalfIco a b, g y :=
    setIntegral_congr_fun measurableSet_Ico (hfg.mono (rightHalfIco_subset_Ico hab))
  have hiI : ∫ y in Set.Ico a b, f y = ∫ y in Set.Ico a b, g y :=
    setIntegral_congr_fun measurableSet_Ico hfg
  simp only [intervalDiff, setAverage_eq, hiL, hiR, hiI]

lemma dyadicDiff1D_congr_of_eqOn {I : Set ℝ} (hI : IsHalfOpenInterval I) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g I) (x : ℝ) : dyadicDiff1D I f x = dyadicDiff1D I g x := by
  rcases hI with ⟨a, b, hab, rfl⟩
  rw [dyadicDiff1D_Ico hab, dyadicDiff1D_Ico hab]; exact intervalDiff_congr_of_eqOn hab.le hfg x

/-- Extended-nonnegative-real dyadic square function $S_{Q_0} f(x)$ in $\mathbb{R}^d$. -/
noncomputable def eDyadicSquareFunction (Q₀ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ≥0∞ :=
  (∑' p : ℤ × (Fin d → ℤ),
    @ite ℝ≥0∞ (TauCeti.dyadicCube p.1 p.2 ⊆ Q₀) (Classical.propDecidable _)
      (ENNReal.ofReal ((dyadicDiff p.1 p.2 f x) ^ 2)) 0) ^ (1 / 2 : ℝ)

theorem eDyadicSquareFunction_def (Q₀ : Set (Fin d → ℝ))
    [DecidablePred fun Q : Set (Fin d → ℝ) ↦ Q ⊆ Q₀]
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    eDyadicSquareFunction Q₀ f x =
      (∑' p : ℤ × (Fin d → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ then ENNReal.ofReal ((dyadicDiff p.1 p.2 f x) ^ 2)
        else 0) ^ (1 / 2 : ℝ) := by
  unfold eDyadicSquareFunction; congr 1; refine tsum_congr fun p ↦ ?_
  by_cases hp : TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ <;> simp [hp]

/-- Real-valued dyadic square function $S_{Q_0} f(x)$ in $\mathbb{R}^d$. -/
noncomputable def dyadicSquareFunction (Q₀ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ := (eDyadicSquareFunction Q₀ f x).toReal

theorem dyadicSquareFunction_def (Q₀ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    dyadicSquareFunction Q₀ f x = (eDyadicSquareFunction Q₀ f x).toReal := rfl

/-- Extended-nonnegative-real 1D dyadic square function $S_{Q_0} f(x)$ on $\mathbb{R}$. -/
noncomputable def eDyadicSquareFunction1D (Q₀ : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  (∑' p : ℤ × ℤ,
    @ite ℝ≥0∞ (dyadicInterval1D p.1 p.2 ⊆ Q₀) (Classical.propDecidable _)
      (ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1 p.2) f x) ^ 2)) 0) ^ (1 / 2 : ℝ)

theorem eDyadicSquareFunction1D_def (Q₀ : Set ℝ) [DecidablePred fun I : Set ℝ ↦ I ⊆ Q₀]
    (f : ℝ → ℝ) (x : ℝ) :
    eDyadicSquareFunction1D Q₀ f x =
      (∑' p : ℤ × ℤ,
        if dyadicInterval1D p.1 p.2 ⊆ Q₀ then
          ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1 p.2) f x) ^ 2)
        else 0) ^ (1 / 2 : ℝ) := by
  unfold eDyadicSquareFunction1D; congr 1; refine tsum_congr fun p ↦ ?_
  by_cases hp : dyadicInterval1D p.1 p.2 ⊆ Q₀ <;> simp [hp]

/-- Real-valued 1D dyadic square function $S_{Q_0} f(x)$ on $\mathbb{R}$. -/
noncomputable def dyadicSquareFunction1D (Q₀ : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (eDyadicSquareFunction1D Q₀ f x).toReal

theorem dyadicSquareFunction1D_def (Q₀ : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dyadicSquareFunction1D Q₀ f x = (eDyadicSquareFunction1D Q₀ f x).toReal := rfl

lemma dyadicSquareFunction_nonneg (Q₀ : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : 0 ≤ dyadicSquareFunction Q₀ f x := ENNReal.toReal_nonneg

lemma dyadicSquareFunction1D_nonneg (Q₀ : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ dyadicSquareFunction1D Q₀ f x := ENNReal.toReal_nonneg

/-- Enlarging the reference domain $Q_0$ increases `eDyadicSquareFunction`. -/
theorem eDyadicSquareFunction_mono {Q₀ Q₁ : Set (Fin d → ℝ)} (h : Q₀ ⊆ Q₁)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    eDyadicSquareFunction Q₀ f x ≤ eDyadicSquareFunction Q₁ f x := by
  classical
  rw [eDyadicSquareFunction_def, eDyadicSquareFunction_def]
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun p ↦ ?_) (by norm_num)
  split_ifs with h0 h1
  · exact le_rfl
  · exact (h1 (h0.trans h)).elim
  · exact zero_le
  · exact le_rfl

/-- Enlarging the reference domain $Q_0$ increases `eDyadicSquareFunction1D`. -/
theorem eDyadicSquareFunction1D_mono {Q₀ Q₁ : Set ℝ} (h : Q₀ ⊆ Q₁) (f : ℝ → ℝ) (x : ℝ) :
    eDyadicSquareFunction1D Q₀ f x ≤ eDyadicSquareFunction1D Q₁ f x := by
  classical
  rw [eDyadicSquareFunction1D_def, eDyadicSquareFunction1D_def]
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun p ↦ ?_) (by norm_num)
  split_ifs with h0 h1
  · exact le_rfl
  · exact (h1 (h0.trans h)).elim
  · exact zero_le
  · exact le_rfl

lemma eDyadicSquareFunction1D_congr_of_eqOn {Q₀ : Set ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g Q₀) (x : ℝ) :
    eDyadicSquareFunction1D Q₀ f x = eDyadicSquareFunction1D Q₀ g x := by
  classical
  rw [eDyadicSquareFunction1D_def, eDyadicSquareFunction1D_def]; congr 1
  refine tsum_congr fun p ↦ ?_
  split_ifs with hp
  · rw [dyadicDiff1D_congr_of_eqOn (IsDyadicInterval1D.isHalfOpenInterval ⟨p.1, p.2, rfl⟩)
      (hfg.mono hp)]
  · rfl

lemma dyadicSquareFunction1D_congr_of_eqOn {Q₀ : Set ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g Q₀) (x : ℝ) :
    dyadicSquareFunction1D Q₀ f x = dyadicSquareFunction1D Q₀ g x := by
  rw [dyadicSquareFunction1D, dyadicSquareFunction1D, eDyadicSquareFunction1D_congr_of_eqOn hfg]

/-- Lower bound on `eDyadicSquareFunction1D` by a finite sum of origin dyadic differences. -/
theorem ofReal_sqrt_sum_originDyadicIco_le_eDyadicSquareFunction1D {Q₀ : Set ℝ}
    (hQ₀ : unitIntervalIco ⊆ Q₀) (S : Finset ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ENNReal.ofReal (Real.sqrt (∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2)) ≤
      eDyadicSquareFunction1D Q₀ f x := by
  classical
  have hsum_nn : 0 ≤ ∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num),
    eDyadicSquareFunction1D_def]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  let emb : ℕ ↪ ℤ × ℤ :=
    ⟨fun k ↦ ((k : ℤ), 0), fun _ _ h ↦ Nat.cast_injective (congrArg Prod.fst h)⟩
  have hsub : ∑ k ∈ S, ENNReal.ofReal ((dyadicDiff1D (originDyadicIco k) f x) ^ 2) =
      ∑ p ∈ S.map emb, if dyadicInterval1D p.1 p.2 ⊆ Q₀ then
        ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1 p.2) f x) ^ 2) else 0 := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : originDyadicIco k ⊆ Q₀ := (originDyadicIco_subset_unitIntervalIco k).trans hQ₀
    have hemb : emb k = ((k : ℤ), 0) := rfl
    rw [hemb]; simp [← originDyadicIco_eq_dyadicInterval1D k, hmem]
  exact hsub ▸ sum_le_tsum (S.map emb)

/-- $p$-th power lower bound on `eDyadicSquareFunction1D` over origin dyadic intervals. -/
theorem ofReal_rpow_sum_originDyadicIco_le_eDyadicSquareFunction1D_rpow {Q₀ : Set ℝ}
    (hQ₀ : unitIntervalIco ⊆ Q₀) (S : Finset ℕ) (f : ℝ → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    ENNReal.ofReal ((∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2) ^ (p / 2)) ≤
      (eDyadicSquareFunction1D Q₀ f x) ^ p := by
  have hsum_nn : 0 ≤ ∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt : Real.sqrt (∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2) ^ p =
      (∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nn]; ring_nf
  rw [← hsqrt, ← ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp]
  exact ENNReal.rpow_le_rpow
    (ofReal_sqrt_sum_originDyadicIco_le_eDyadicSquareFunction1D hQ₀ S f x) hp

/-- Real-valued $p$-th power lower bound on `dyadicSquareFunction1D` when finite. -/
theorem rpow_sum_originDyadicIco_le_dyadicSquareFunction1D_rpow {Q₀ : Set ℝ}
    (hQ₀ : unitIntervalIco ⊆ Q₀) (S : Finset ℕ) (f : ℝ → ℝ)
    {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hfin : eDyadicSquareFunction1D Q₀ f x ≠ ⊤) :
    (∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2) ^ (p / 2) ≤
      (dyadicSquareFunction1D Q₀ f x) ^ p := by
  have hsum_nn : 0 ≤ ∑ k ∈ S, (dyadicDiff1D (originDyadicIco k) f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htr := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp hfin)
    (ofReal_rpow_sum_originDyadicIco_le_eDyadicSquareFunction1D_rpow hQ₀ S f hp x)
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hsum_nn _), ← ENNReal.toReal_rpow,
    ← dyadicSquareFunction1D_def] at htr

end MartingaleDifferencesAndSquareFunction

/-! ### 5. Exact 1D $\leftrightarrow$ `Fin 1 → ℝ` Bridge and Measurability -/

section BridgeAndMeasurability

/-- A subset of $\mathbb{R}^1$ is a half-open cube iff its corresponding subset of $\mathbb{R}$ is
a half-open interval. -/
theorem isHalfOpenCube_fin_one_iff_isHalfOpenInterval (I : Set ℝ) :
    IsHalfOpenCube ((fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' I) ↔ IsHalfOpenInterval I := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, hQ⟩
    refine ⟨a 0, b 0, hab 0, Set.ext fun t ↦ ?_⟩
    have hmem : (fun _ : Fin 1 ↦ t) ∈ (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' I ↔
        (fun _ : Fin 1 ↦ t) ∈ halfOpenCube a b := by rw [hQ]
    simpa [mem_halfOpenCube_iff, Fin.forall_fin_one] using hmem
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab, by ext v; simp [mem_halfOpenCube_iff]⟩

private lemma dyadicCube_fin_one_eq_preimage (k : ℤ) (m : Fin 1 → ℤ) :
    TauCeti.dyadicCube k m = (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' dyadicInterval1D (-k) (m 0) := by
  ext v; rw [TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_preimage,
    dyadicInterval1D_def, neg_neg]

private lemma setAverage_preimage_fin_one (s : Set ℝ) (f : ℝ → ℝ) :
    (⨍ y in (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' s, f (y 0) ∂volume) = ⨍ t in s, f t ∂volume := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hfun : (fun v : Fin 1 → ℝ ↦ v 0) = ⇑e := (MeasurableEquiv.funUnique_apply (Fin 1) ℝ).symm
  have hvol : volume.real ((fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' s) = volume.real s := by
    rw [hfun, measureReal_def, measureReal_def, hmp.measure_preimage_equiv s]
  have hint : ∫ y in (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' s, f (y 0) ∂volume = ∫ t in s, f t ∂volume := by
    have h0 : ∀ y : Fin 1 → ℝ, f (y 0) = f (e y) := fun y ↦ congrArg f (congrFun hfun y)
    simp_rw [h0, hfun]; exact hmp.setIntegral_preimage_emb e.measurableEmbedding f s
  rw [setAverage_eq, setAverage_eq, hvol, hint]

private lemma dyadicDiff_fin_one_eq_dyadicDiff1D (k : ℤ) (m : Fin 1 → ℤ) (f : ℝ → ℝ)
    (x : Fin 1 → ℝ) :
    dyadicDiff k m (fun v ↦ f (v 0)) x = dyadicDiff1D (dyadicInterval1D (-k) (m 0)) f (x 0) := by
  have hab : (m 0 : ℝ) * (2 : ℝ) ^ k < ((m 0 : ℝ) + 1) * (2 : ℝ) ^ k :=
    mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos k)
  have hI : dyadicInterval1D (-k) (m 0) =
      Set.Ico ((m 0 : ℝ) * (2 : ℝ) ^ k) (((m 0 : ℝ) + 1) * (2 : ℝ) ^ k) := by
    rw [dyadicInterval1D_def, neg_neg]
  have h2 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by rw [zpow_sub₀ two_ne_zero, zpow_one]
  have hL : dyadicChildCube k m (fun _ ↦ false) = (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹'
      leftHalfIco ((m 0 : ℝ) * (2 : ℝ) ^ k) (((m 0 : ℝ) + 1) * (2 : ℝ) ^ k) := by
    rw [dyadicChildCube, dyadicCube_fin_one_eq_preimage]; congr 1
    rw [dyadicInterval1D_def, leftHalfIco, neg_neg]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; push_cast; rw [h2]; congr 1 <;> ring
  have hR : dyadicChildCube k m (fun _ ↦ true) = (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹'
      rightHalfIco ((m 0 : ℝ) * (2 : ℝ) ^ k) (((m 0 : ℝ) + 1) * (2 : ℝ) ^ k) := by
    rw [dyadicChildCube, dyadicCube_fin_one_eq_preimage]; congr 1
    rw [dyadicInterval1D_def, rightHalfIco, neg_neg]
    simp only [↓reduceIte]; push_cast; rw [h2]; congr 1 <;> ring
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext ε; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : ε 0
    · exact Or.inl (funext fun i ↦ by rw [Fin.eq_zero i, h])
    · exact Or.inr (funext fun i ↦ by rw [Fin.eq_zero i, h])
  have hind (s : Set ℝ) (c : ℝ) : ((fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' s).indicator (fun _ ↦ c) x =
      s.indicator (fun _ ↦ c) (x 0) := by by_cases hx : x 0 ∈ s <;> simp [Set.indicator, hx]
  rw [dyadicDiff, huniv, Finset.sum_pair (fun h ↦ by have := congrFun h 0; simp at this),
    hI, dyadicDiff1D_Ico hab, intervalDiff, hL, hR, dyadicCube_fin_one_eq_preimage, hI]
  simp only [setAverage_preimage_fin_one, hind]

/-- Exact bridge: the extended $1$-dimensional dyadic square function on `Fin 1 → ℝ` coincides
with `eDyadicSquareFunction1D` on `ℝ`. -/
theorem eDyadicSquareFunction_fin_one_eq_eDyadicSquareFunction1D (Q₀ : Set ℝ) (f : ℝ → ℝ)
    (x : Fin 1 → ℝ) :
    eDyadicSquareFunction ((fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' Q₀) (fun v ↦ f (v 0)) x =
      eDyadicSquareFunction1D Q₀ f (x 0) := by
  classical
  rw [eDyadicSquareFunction_def, eDyadicSquareFunction1D_def]; congr 1
  let e : ℤ × (Fin 1 → ℤ) ≃ ℤ × ℤ :=
    Equiv.prodCongr (Equiv.neg ℤ) (Equiv.funUnique (Fin 1) ℤ)
  rw [← e.tsum_eq]; refine tsum_congr fun p ↦ ?_
  have hsub : TauCeti.dyadicCube p.1 p.2 ⊆ (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' Q₀ ↔
      dyadicInterval1D (-p.1) (p.2 0) ⊆ Q₀ := by
    rw [dyadicCube_fin_one_eq_preimage]
    exact ⟨fun h t ht ↦ h (show (fun _ : Fin 1 ↦ t) ∈ _ from ht), fun h _ hv ↦ h hv⟩
  have he : e p = (-p.1, p.2 0) := rfl
  simp only [he, dyadicDiff_fin_one_eq_dyadicDiff1D]
  by_cases hp : dyadicInterval1D (-p.1) (p.2 0) ⊆ Q₀ <;> simp [hp, hsub]

/-- Exact bridge: the real-valued $1$-dimensional dyadic square function on `Fin 1 → ℝ`
coincides with `dyadicSquareFunction1D` on `ℝ`. -/
theorem dyadicSquareFunction_fin_one_eq_dyadicSquareFunction1D (Q₀ : Set ℝ) (f : ℝ → ℝ)
    (x : Fin 1 → ℝ) :
    dyadicSquareFunction ((fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' Q₀) (fun v ↦ f (v 0)) x =
      dyadicSquareFunction1D Q₀ f (x 0) := by
  rw [dyadicSquareFunction, dyadicSquareFunction1D,
    eDyadicSquareFunction_fin_one_eq_eDyadicSquareFunction1D]

@[fun_prop] lemma measurable_intervalDiff (a b : ℝ) (f : ℝ → ℝ) :
    Measurable (intervalDiff a b f) :=
  ((measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Ico)).sub
    (measurable_const.indicator measurableSet_Ico)

@[fun_prop] lemma measurable_dyadicDiff1D (I : Set ℝ) (f : ℝ → ℝ) :
    Measurable (dyadicDiff1D I f) := measurable_intervalDiff (sInf I) (sSup I) f

@[fun_prop] lemma measurable_dyadicDiff {d : ℕ} (k : ℤ) (m : Fin d → ℤ)
    (f : (Fin d → ℝ) → ℝ) : Measurable (dyadicDiff k m f) :=
  (Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.indicator (TauCeti.measurableSet_dyadicCube _ _)).sub
    (measurable_const.indicator (TauCeti.measurableSet_dyadicCube _ _))

/-- `eDyadicSquareFunction1D Q₀ f` is Borel measurable for every $f : \mathbb{R} \to \mathbb{R}$. -/
@[fun_prop] theorem measurable_eDyadicSquareFunction1D (Q₀ : Set ℝ) (f : ℝ → ℝ) :
    Measurable (eDyadicSquareFunction1D Q₀ f) := by
  classical
  rw [show eDyadicSquareFunction1D Q₀ f = _ from funext (eDyadicSquareFunction1D_def Q₀ f)]
  have htsum : Measurable fun x : ℝ ↦ ∑' p : ℤ × ℤ,
      if dyadicInterval1D p.1 p.2 ⊆ Q₀ then
        ENNReal.ofReal ((dyadicDiff1D (dyadicInterval1D p.1 p.2) f x) ^ 2) else 0 := by
    simp_rw [tsum_eq_iSup_sum]
    refine Measurable.iSup fun s ↦ s.measurable_sum fun p _ ↦ ?_
    split_ifs
    · exact ENNReal.measurable_ofReal.comp ((measurable_dyadicDiff1D _ f).pow_const 2)
    · exact measurable_const
  exact htsum.pow_const _

@[fun_prop] lemma measurable_dyadicSquareFunction1D (Q₀ : Set ℝ) (f : ℝ → ℝ) :
    Measurable (dyadicSquareFunction1D Q₀ f) :=
  (measurable_eDyadicSquareFunction1D Q₀ f).ennreal_toReal

/-- `eDyadicSquareFunction Q₀ f` is Borel measurable for every $f : \mathbb{R}^d \to \mathbb{R}$. -/
@[fun_prop] theorem measurable_eDyadicSquareFunction {d : ℕ} (Q₀ : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Measurable (eDyadicSquareFunction Q₀ f) := by
  classical
  rw [show eDyadicSquareFunction Q₀ f = _ from funext (eDyadicSquareFunction_def Q₀ f)]
  have htsum : Measurable fun x : Fin d → ℝ ↦ ∑' p : ℤ × (Fin d → ℤ),
      if TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ then ENNReal.ofReal ((dyadicDiff p.1 p.2 f x) ^ 2)
      else 0 := by
    simp_rw [tsum_eq_iSup_sum]
    refine Measurable.iSup fun s ↦ s.measurable_sum fun p _ ↦ ?_
    split_ifs
    · exact ENNReal.measurable_ofReal.comp ((measurable_dyadicDiff _ _ f).pow_const 2)
    · exact measurable_const
  exact htsum.pow_const _

@[fun_prop] lemma measurable_dyadicSquareFunction {d : ℕ} (Q₀ : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : Measurable (dyadicSquareFunction Q₀ f) :=
  (measurable_eDyadicSquareFunction Q₀ f).ennreal_toReal

end BridgeAndMeasurability

end MeasureTheory
