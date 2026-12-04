module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization

/-!
# Absorbing Continuous-Time Markov Chains and Quasi-Stationary Distributions

Foundational definitions and algebraic identities for continuous-time Markov chains (CTMCs) on a
finite state space `S` with an absorbing state `s₀ : S`, evolving under the forward Kolmogorov
master equation `dP/dt = Q *ᵥ P` where `Q = Gᵀ` is the transpose of a Markov generator `G`:

1. **Conditional distribution away from `s₀`**: `ProbabilityTheory.condDist s₀ P`, normalizing
   `P` on `S \ {s₀}` by `1 - P s₀` (`condDist_self`, `condDist_apply_of_ne`, `condDist_nonneg`,
   `sum_condDist_eq_one`, `smul_condDist_add_single`).
2. **Absorbing states**: `ProbabilityTheory.IsAbsorbingState s₀ Q` (`∀ τ : S, Q τ s₀ = 0`),
   annihilation of point masses at `s₀` (`mulVec_single_of_isAbsorbingState`), and the scaling
   identity `(1 - P s₀) • (Q *ᵥ condDist s₀ P) = Q *ᵥ P` (`smul_mulVec_condDist_eq`).
3. **Quasi-stationary distributions (QSDs)**: `ProbabilityTheory.IsQuasiStationaryDist s₀ Q ρ`,
   characterizing probability distributions supported on `S \ {s₀}` that are stationary under
   conditioning (`(Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0` for `s ≠ s₀`).
4. **Absorption hazard rate and transient submatrix**: `ProbabilityTheory.absorptionHazardRate`
   and `ProbabilityTheory.transientSubmatrix`, Metzler preservation
   (`isMetzler_transientSubmatrix`), and eigenvalue/hazard-rate identities linking
   `IsQuasiStationaryDist` to `transientSubmatrix s₀ Q`.

## Main declarations

* `ProbabilityTheory.condDist`, `ProbabilityTheory.condDist_def`,
  `ProbabilityTheory.condDist_self`, `ProbabilityTheory.condDist_apply_of_ne`,
  `ProbabilityTheory.condDist_nonneg`, `ProbabilityTheory.sum_condDist_eq_one`,
  `ProbabilityTheory.condDist_eq_self`, `ProbabilityTheory.smul_condDist_add_single`.
* `ProbabilityTheory.IsAbsorbingState`, `ProbabilityTheory.isAbsorbingState_def`,
  `ProbabilityTheory.isAbsorbingState_iff`,
  `ProbabilityTheory.mulVec_single_of_isAbsorbingState`,
  `ProbabilityTheory.smul_mulVec_condDist_eq`,
  `ProbabilityTheory.isAbsorbingState_transpose_iff_of_isMarkovGenerator`.
* `ProbabilityTheory.IsQuasiStationaryDist`, `ProbabilityTheory.isQuasiStationaryDist_def`,
  `ProbabilityTheory.isQuasiStationaryDist_iff`,
  `ProbabilityTheory.IsQuasiStationaryDist.apply_absorbing`,
  `ProbabilityTheory.IsQuasiStationaryDist.nonneg`,
  `ProbabilityTheory.IsQuasiStationaryDist.sum_eq_one`,
  `ProbabilityTheory.IsQuasiStationaryDist.mulVec_add_eq_zero`,
  `ProbabilityTheory.IsQuasiStationaryDist.condDist_eq_self`,
  `ProbabilityTheory.IsQuasiStationaryDist.ne_zero`.
* `ProbabilityTheory.absorptionHazardRate`, `ProbabilityTheory.absorptionHazardRate_def`,
  `ProbabilityTheory.absorptionHazardRate_eq`, `ProbabilityTheory.transientSubmatrix`,
  `ProbabilityTheory.transientSubmatrix_def`, `ProbabilityTheory.transientSubmatrix_apply`,
  `ProbabilityTheory.isMetzler_transientSubmatrix`,
  `ProbabilityTheory.transientSubmatrix_mulVec_of_apply_eq_zero`,
  `ProbabilityTheory.transientSubmatrix_mulVec_of_isAbsorbingState`,
  `ProbabilityTheory.sum_transpose_mulVec_eq_zero`,
  `ProbabilityTheory.absorptionHazardRate_eq_neg_sum_transient`,
  `ProbabilityTheory.transientSubmatrix_mulVec_of_isQuasiStationaryDist`,
  `ProbabilityTheory.absorptionHazardRate_nonneg_of_isQuasiStationaryDist`,
  `ProbabilityTheory.isQuasiStationaryDist_of_transient_mulVec_eq_smul`,
  `ProbabilityTheory.isQuasiStationaryDist_iff_transient_eigenvector`.
-/

public section

open Finset Matrix

namespace ProbabilityTheory

/-! ### 1. Conditional distribution away from an absorbing state -/

section ConditionalDistribution

/-- Conditional distribution of `P : S → ℝ` conditioned on not occupying `s₀ : S`, assigning `0`
to `s₀` and `P s / (1 - P s₀)` to `s ≠ s₀`. -/
noncomputable def condDist {S : Type*} [DecidableEq S] (s₀ : S) (P : S → ℝ) : S → ℝ :=
  fun s ↦ if s = s₀ then 0 else P s / (1 - P s₀)

/-- Definitional expansion of `ProbabilityTheory.condDist`. -/
theorem condDist_def {S : Type*} [DecidableEq S] (s₀ : S) (P : S → ℝ) :
    condDist s₀ P = fun s ↦ if s = s₀ then 0 else P s / (1 - P s₀) := by rfl

/-- Conditioning away from `s₀` assigns probability `0` to `s₀`. -/
@[simp, grind =]
theorem condDist_self {S : Type*} [DecidableEq S] (s₀ : S) (P : S → ℝ) :
    condDist s₀ P s₀ = 0 := by
  simp [condDist_def]

/-- Evaluation of `ProbabilityTheory.condDist` at any state `s ≠ s₀`. -/
@[simp, grind =]
theorem condDist_apply_of_ne {S : Type*} [DecidableEq S] (s₀ : S) (P : S → ℝ)
    {s : S} (hs : s ≠ s₀) :
    condDist s₀ P s = P s / (1 - P s₀) := by
  simp [condDist_def, hs]

/-- Entrywise nonnegativity of `condDist s₀ P` when `P` is nonnegative and `P s₀ ≤ 1`. -/
theorem condDist_nonneg {S : Type*} [DecidableEq S] {s₀ : S} {P : S → ℝ}
    (hP : ∀ s, 0 ≤ P s) (hs₀ : P s₀ ≤ 1) (s : S) :
    0 ≤ condDist s₀ P s := by
  by_cases hs : s = s₀
  · subst hs; simp
  · rw [condDist_apply_of_ne s₀ P hs]
    exact div_nonneg (hP s) (sub_nonneg.mpr hs₀)

/-- If `P` sums to `1` and `P s₀ ≠ 1`, then `condDist s₀ P` sums to `1`. -/
theorem sum_condDist_eq_one {S : Type*} [Fintype S] [DecidableEq S] {s₀ : S} {P : S → ℝ}
    (hsum : ∑ s, P s = 1) (hs₀ : P s₀ ≠ 1) :
    ∑ s, condDist s₀ P s = 1 := by
  rw [← Finset.add_sum_erase Finset.univ (condDist s₀ P) (Finset.mem_univ s₀),
    condDist_self, zero_add]
  have hcongr : ∑ s ∈ Finset.univ.erase s₀, condDist s₀ P s =
      ∑ s ∈ Finset.univ.erase s₀, P s / (1 - P s₀) :=
    Finset.sum_congr rfl fun s hs ↦
      condDist_apply_of_ne s₀ P (Finset.ne_of_mem_erase hs)
  have herase : ∑ s ∈ Finset.univ.erase s₀, P s = 1 - P s₀ := by
    have hsplit : P s₀ + ∑ s ∈ Finset.univ.erase s₀, P s = 1 := by
      rw [Finset.add_sum_erase Finset.univ P (Finset.mem_univ s₀)]
      exact hsum
    linarith
  rw [hcongr, ← Finset.sum_div, herase, div_self (sub_ne_zero.mpr hs₀.symm)]

/-- Conditioning a distribution already vanishing at `s₀` leaves it unchanged. -/
theorem condDist_eq_self {S : Type*} [DecidableEq S] {s₀ : S} {P : S → ℝ}
    (hs₀ : P s₀ = 0) :
    condDist s₀ P = P := by
  ext s
  by_cases hs : s = s₀
  · subst hs; simp [hs₀]
  · simp [hs, hs₀]

/-- Convex decomposition of `P` into `(1 - P s₀) • condDist s₀ P + Pi.single s₀ (P s₀)` whenever
`P s₀ ≠ 1`. -/
theorem smul_condDist_add_single {S : Type*} [DecidableEq S] {s₀ : S} {P : S → ℝ}
    (hs₀ : P s₀ ≠ 1) :
    (1 - P s₀) • condDist s₀ P + Pi.single s₀ (P s₀) = P := by
  ext s
  by_cases hs : s = s₀
  · subst hs; simp
  · simp [hs, mul_div_cancel₀ _ (sub_ne_zero.mpr hs₀.symm)]

end ConditionalDistribution

/-! ### 2. Absorbing states for column-vector forward Kolmogorov master matrices -/

section AbsorbingState

/-- State `s₀ : S` is **absorbing** for the forward Kolmogorov column-master matrix
`Q : Matrix S S ℝ` (`dP/dt = Q *ᵥ P`) if column `s₀` of `Q` vanishes identically: `∀ τ, Q τ s₀ = 0`.
-/
def IsAbsorbingState {S : Type*} (s₀ : S) (Q : Matrix S S ℝ) : Prop :=
  ∀ τ : S, Q τ s₀ = 0

/-- Definitional expansion of `ProbabilityTheory.IsAbsorbingState`. -/
theorem isAbsorbingState_def {S : Type*} (s₀ : S) (Q : Matrix S S ℝ) :
    IsAbsorbingState s₀ Q ↔ ∀ τ : S, Q τ s₀ = 0 := by rfl

/-- `IsAbsorbingState s₀ Q` holds if and only if every entry in column `s₀` of `Q` is zero. -/
@[simp, grind =]
theorem isAbsorbingState_iff {S : Type*} {s₀ : S} {Q : Matrix S S ℝ} :
    IsAbsorbingState s₀ Q ↔ ∀ τ : S, Q τ s₀ = 0 := by rfl

/-- An absorbing column-master matrix `Q` annihilates any point mass `Pi.single s₀ c` supported
at the absorbing state `s₀`. -/
theorem mulVec_single_of_isAbsorbingState {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q) (c : ℝ) :
    Q *ᵥ Pi.single s₀ c = 0 := by
  ext τ
  simp [Matrix.mulVec_single, hQ τ]

/-- When `s₀` is absorbing for `Q` and `P s₀ ≠ 1`, scaling `Q *ᵥ condDist s₀ P` by `1 - P s₀`
recovers `Q *ᵥ P`. -/
theorem smul_mulVec_condDist_eq {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q)
    {P : S → ℝ} (hP : P s₀ ≠ 1) :
    (1 - P s₀) • (Q *ᵥ condDist s₀ P) = Q *ᵥ P := by
  calc
    (1 - P s₀) • (Q *ᵥ condDist s₀ P)
        = Q *ᵥ ((1 - P s₀) • condDist s₀ P) := (Matrix.mulVec_smul Q _ _).symm
    _ = Q *ᵥ ((1 - P s₀) • condDist s₀ P + Pi.single s₀ (P s₀)) := by
        rw [Matrix.mulVec_add, mulVec_single_of_isAbsorbingState hQ (P s₀), add_zero]
    _ = Q *ᵥ P := by rw [smul_condDist_add_single hP]

/-- For a Markov generator `G`, `s₀` is absorbing for `Q = Gᵀ` if and only if every off-diagonal
exit rate `G s₀ τ` (`τ ≠ s₀`) vanishes. -/
theorem isAbsorbingState_transpose_iff_of_isMarkovGenerator {S : Type*} [Fintype S]
    {s₀ : S} {G : Matrix S S ℝ} (hG : G.IsMarkovGenerator) :
    IsAbsorbingState s₀ Gᵀ ↔ ∀ τ ≠ s₀, G s₀ τ = 0 := by
  classical
  rw [isAbsorbingState_iff]
  refine ⟨fun h τ _ ↦ by simpa using h τ, fun h τ ↦ ?_⟩
  rw [Matrix.transpose_apply]
  by_cases hτ : τ = s₀
  · subst hτ
    have hrow : G τ τ + ∑ j ∈ Finset.univ.erase τ, G τ j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (G τ) (Finset.mem_univ τ)]
      exact hG.row_sum τ
    have hzero : ∑ j ∈ Finset.univ.erase τ, G τ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ h j (Finset.ne_of_mem_erase hj)
    linarith
  · exact h τ hτ

end AbsorbingState

/-! ### 3. Quasi-stationary distributions, absorption hazard rate, and transient submatrix -/

section QuasiStationaryAndTransient

/-- A vector `ρ : S → ℝ` is a **quasi-stationary distribution (QSD)** for the forward Kolmogorov
master matrix `Q : Matrix S S ℝ` with absorbing state `s₀ : S` if `ρ s₀ = 0`, `0 ≤ ρ s` for all
`s`, `∑ s, ρ s = 1`, and `(Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0` for all `s ≠ s₀`. -/
def IsQuasiStationaryDist {S : Type*} [Fintype S] (s₀ : S) (Q : Matrix S S ℝ) (ρ : S → ℝ) :
    Prop :=
  ρ s₀ = 0 ∧ (∀ s, 0 ≤ ρ s) ∧ (∑ s, ρ s = 1) ∧
    ∀ s ≠ s₀, (Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0

/-- Definitional expansion of `ProbabilityTheory.IsQuasiStationaryDist`. -/
theorem isQuasiStationaryDist_def {S : Type*} [Fintype S] (s₀ : S) (Q : Matrix S S ℝ)
    (ρ : S → ℝ) :
    IsQuasiStationaryDist s₀ Q ρ ↔
      ρ s₀ = 0 ∧ (∀ s, 0 ≤ ρ s) ∧ (∑ s, ρ s = 1) ∧
        ∀ s ≠ s₀, (Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0 := by rfl

/-- Unfolding equivalence for `ProbabilityTheory.IsQuasiStationaryDist`. -/
@[simp, grind =]
theorem isQuasiStationaryDist_iff {S : Type*} [Fintype S] {s₀ : S} {Q : Matrix S S ℝ}
    {ρ : S → ℝ} :
    IsQuasiStationaryDist s₀ Q ρ ↔
      ρ s₀ = 0 ∧ (∀ s, 0 ≤ ρ s) ∧ (∑ s, ρ s = 1) ∧
        ∀ s ≠ s₀, (Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0 := by rfl

/-- A quasi-stationary distribution assigns zero mass to the absorbing state `s₀`. -/
theorem IsQuasiStationaryDist.apply_absorbing {S : Type*} [Fintype S] {s₀ : S}
    {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    ρ s₀ = 0 := by
  rw [isQuasiStationaryDist_iff] at hρ
  exact hρ.1

/-- Every entry of a quasi-stationary distribution is nonnegative. -/
theorem IsQuasiStationaryDist.nonneg {S : Type*} [Fintype S] {s₀ : S}
    {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) (s : S) :
    0 ≤ ρ s := by
  rw [isQuasiStationaryDist_iff] at hρ
  exact hρ.2.1 s

/-- Total mass of a quasi-stationary distribution equals `1`. -/
theorem IsQuasiStationaryDist.sum_eq_one {S : Type*} [Fintype S] {s₀ : S}
    {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    ∑ s, ρ s = 1 := by
  rw [isQuasiStationaryDist_iff] at hρ
  exact hρ.2.2.1

/-- Stationarity equation `(Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0` at transient states `s ≠ s₀`. -/
theorem IsQuasiStationaryDist.mulVec_add_eq_zero {S : Type*} [Fintype S] {s₀ : S}
    {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ)
    {s : S} (hs : s ≠ s₀) :
    (Q *ᵥ ρ) s + ρ s * (Q *ᵥ ρ) s₀ = 0 := by
  rw [isQuasiStationaryDist_iff] at hρ
  exact hρ.2.2.2 s hs

/-- Conditioning a quasi-stationary distribution away from `s₀` returns itself. -/
theorem IsQuasiStationaryDist.condDist_eq_self {S : Type*} [Fintype S] [DecidableEq S] {s₀ : S}
    {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    condDist s₀ ρ = ρ :=
  ProbabilityTheory.condDist_eq_self hρ.apply_absorbing

/-- A quasi-stationary distribution is nonzero. -/
theorem IsQuasiStationaryDist.ne_zero {S : Type*} [Fintype S] {s₀ : S}
    {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    ρ ≠ 0 := by
  intro h
  have hsum := hρ.sum_eq_one
  simp [h] at hsum

/-- The **absorption hazard rate** `(Q *ᵥ ρ) s₀` of a distribution `ρ` into the absorbing state
`s₀` under the forward Kolmogorov master matrix `Q`. -/
def absorptionHazardRate {S : Type*} [Fintype S] (s₀ : S) (Q : Matrix S S ℝ) (ρ : S → ℝ) : ℝ :=
  (Q *ᵥ ρ) s₀

/-- Definitional expansion of `ProbabilityTheory.absorptionHazardRate`. -/
theorem absorptionHazardRate_def {S : Type*} [Fintype S] (s₀ : S) (Q : Matrix S S ℝ) (ρ : S → ℝ) :
    absorptionHazardRate s₀ Q ρ = (Q *ᵥ ρ) s₀ := by rfl

/-- Evaluation identity for `ProbabilityTheory.absorptionHazardRate`. -/
@[simp, grind =]
theorem absorptionHazardRate_eq {S : Type*} [Fintype S] (s₀ : S) (Q : Matrix S S ℝ) (ρ : S → ℝ) :
    absorptionHazardRate s₀ Q ρ = (Q *ᵥ ρ) s₀ := by rfl

/-- The **transient submatrix** of `Q : Matrix S S ℝ` obtained by restricting rows and columns to
the subtype `{s : S // s ≠ s₀}` of transient states. -/
def transientSubmatrix {S : Type*} (s₀ : S) (Q : Matrix S S ℝ) :
    Matrix {s : S // s ≠ s₀} {s : S // s ≠ s₀} ℝ :=
  Q.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `ProbabilityTheory.transientSubmatrix`. -/
theorem transientSubmatrix_def {S : Type*} (s₀ : S) (Q : Matrix S S ℝ) :
    transientSubmatrix s₀ Q = Q.submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.transientSubmatrix`. -/
@[simp, grind =]
theorem transientSubmatrix_apply {S : Type*} (s₀ : S) (Q : Matrix S S ℝ)
    (i j : {s : S // s ≠ s₀}) :
    transientSubmatrix s₀ Q i j = Q i.1 j.1 := by rfl

/-- When `G` is a Markov generator and `Q = Gᵀ`, `transientSubmatrix s₀ Q` is a Metzler matrix. -/
theorem isMetzler_transientSubmatrix {S : Type*} [Fintype S] (s₀ : S)
    {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ) :
    (transientSubmatrix s₀ Q).IsMetzler := by
  subst hQ
  rw [Matrix.isMetzler_iff]
  intro i j hij
  rw [transientSubmatrix_apply, Matrix.transpose_apply]
  exact hG.offDiag fun heq ↦ hij (Subtype.ext heq.symm)

private lemma sum_subtype_ne_eq_erase {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (f : S → ℝ) :
    (∑ i : {s : S // s ≠ s₀}, f i.1) = ∑ s ∈ Finset.univ.erase s₀, f s :=
  Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

/-- For any vector `v : S → ℝ` vanishing at `s₀`, multiplication by `transientSubmatrix s₀ Q` on
`{s : S // s ≠ s₀}` agrees with `(Q *ᵥ v) i.1`. -/
theorem transientSubmatrix_mulVec_of_apply_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} (Q : Matrix S S ℝ) {v : S → ℝ} (hv₀ : v s₀ = 0)
    (i : {s : S // s ≠ s₀}) :
    (transientSubmatrix s₀ Q *ᵥ (v ∘ Subtype.val)) i = (Q *ᵥ v) i.1 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun τ ↦ Q i.1 τ * v τ) (Finset.mem_univ s₀),
    hv₀, mul_zero, zero_add, ← sum_subtype_ne_eq_erase s₀ (fun τ ↦ Q i.1 τ * v τ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [transientSubmatrix_apply]

/-- When `s₀` is absorbing for `Q`, multiplication by `transientSubmatrix s₀ Q` on
`{s : S // s ≠ s₀}` agrees with `(Q *ᵥ v) i.1` for every vector `v : S → ℝ`. -/
theorem transientSubmatrix_mulVec_of_isAbsorbingState {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} (hQ : IsAbsorbingState s₀ Q) (v : S → ℝ)
    (i : {s : S // s ≠ s₀}) :
    (transientSubmatrix s₀ Q *ᵥ (v ∘ Subtype.val)) i = (Q *ᵥ v) i.1 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun τ ↦ Q i.1 τ * v τ) (Finset.mem_univ s₀),
    hQ i.1, zero_mul, zero_add, ← sum_subtype_ne_eq_erase s₀ (fun τ ↦ Q i.1 τ * v τ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [transientSubmatrix_apply]

/-- Every column of `Q = Gᵀ` sums to `0` when `G` is a Markov generator, so `∑ s, (Q *ᵥ v) s = 0`
for all `v : S → ℝ`. -/
theorem sum_transpose_mulVec_eq_zero {S : Type*} [Fintype S]
    {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ) (v : S → ℝ) :
    ∑ s, (Q *ᵥ v) s = 0 := by
  subst hQ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [← Finset.sum_mul, hG.row_sum τ, zero_mul]

/-- For `Q = Gᵀ` with `G.IsMarkovGenerator`, the absorption hazard rate `(Q *ᵥ v) s₀` equals the
negated sum of `(Q *ᵥ v) i.1` over all transient states `i : {s : S // s ≠ s₀}`. -/
theorem absorptionHazardRate_eq_neg_sum_transient {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ) (v : S → ℝ) :
    absorptionHazardRate s₀ Q v = - ∑ i : {s : S // s ≠ s₀}, (Q *ᵥ v) i.1 := by
  have hsum : (Q *ᵥ v) s₀ + ∑ i : {s : S // s ≠ s₀}, (Q *ᵥ v) i.1 = 0 := by
    rw [sum_subtype_ne_eq_erase s₀ (fun s ↦ (Q *ᵥ v) s),
      Finset.add_sum_erase Finset.univ (fun s ↦ (Q *ᵥ v) s) (Finset.mem_univ s₀)]
    exact sum_transpose_mulVec_eq_zero hG hQ v
  rw [absorptionHazardRate_eq]
  linarith

/-- Any quasi-stationary distribution `ρ` restricts on `{s : S // s ≠ s₀}` to a right eigenvector
of `transientSubmatrix s₀ Q` with eigenvalue `-absorptionHazardRate s₀ Q ρ`. -/
theorem transientSubmatrix_mulVec_of_isQuasiStationaryDist {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {Q : Matrix S S ℝ} {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    transientSubmatrix s₀ Q *ᵥ (ρ ∘ Subtype.val) =
      (-absorptionHazardRate s₀ Q ρ) • (ρ ∘ Subtype.val) := by
  ext i
  rw [transientSubmatrix_mulVec_of_apply_eq_zero Q hρ.apply_absorbing i,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul, absorptionHazardRate_eq]
  linarith [hρ.mulVec_add_eq_zero i.2]

/-- For `Q = Gᵀ` with `G.IsMarkovGenerator`, the absorption hazard rate of any quasi-stationary
distribution `ρ` is nonnegative. -/
theorem absorptionHazardRate_nonneg_of_isQuasiStationaryDist {S : Type*} [Fintype S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    {ρ : S → ℝ} (hρ : IsQuasiStationaryDist s₀ Q ρ) :
    0 ≤ absorptionHazardRate s₀ Q ρ := by
  subst hQ
  rw [absorptionHazardRate_eq, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases hs : s = s₀
  · subst hs; simp [hρ.apply_absorbing]
  · exact mul_nonneg (hG.offDiag hs) (hρ.nonneg s)

/-- Sufficient eigenvector criterion for `IsQuasiStationaryDist`: when `G.IsMarkovGenerator` and
`Q = Gᵀ`, any nonnegative distribution `ρ` with `ρ s₀ = 0`, `∑ s, ρ s = 1`, and
`transientSubmatrix s₀ Q *ᵥ (ρ ∘ Subtype.val) = μ • (ρ ∘ Subtype.val)` is a quasi-stationary
distribution with `absorptionHazardRate s₀ Q ρ = -μ`. -/
theorem isQuasiStationaryDist_of_transient_mulVec_eq_smul {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ)
    {ρ : S → ℝ} (hρ₀ : ρ s₀ = 0) (hρ_nn : ∀ s, 0 ≤ ρ s) (hρ_sum : ∑ s, ρ s = 1)
    {μ : ℝ} (heig : transientSubmatrix s₀ Q *ᵥ (ρ ∘ Subtype.val) = μ • (ρ ∘ Subtype.val)) :
    IsQuasiStationaryDist s₀ Q ρ ∧ absorptionHazardRate s₀ Q ρ = -μ := by
  have hsum_T : (∑ i : {s : S // s ≠ s₀}, ρ i.1) = 1 := by
    rw [sum_subtype_ne_eq_erase s₀ ρ]
    have hsplit : ρ s₀ + ∑ s ∈ Finset.univ.erase s₀, ρ s = 1 := by
      rw [Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ s₀)]
      exact hρ_sum
    linarith
  have hQ_T (i : {s : S // s ≠ s₀}) : (Q *ᵥ ρ) i.1 = μ * ρ i.1 := by
    rw [← transientSubmatrix_mulVec_of_apply_eq_zero Q hρ₀ i, heig]
    simp
  have hhaz : absorptionHazardRate s₀ Q ρ = -μ := by
    rw [absorptionHazardRate_eq_neg_sum_transient s₀ hG hQ ρ]
    simp only [hQ_T, ← Finset.mul_sum, hsum_T, mul_one]
  rw [isQuasiStationaryDist_iff]
  refine ⟨⟨hρ₀, hρ_nn, hρ_sum, fun s hs ↦ ?_⟩, hhaz⟩
  let i : {x : S // x ≠ s₀} := ⟨s, hs⟩
  have hi : (Q *ᵥ ρ) s = μ * ρ s := hQ_T i
  have hs₀ : (Q *ᵥ ρ) s₀ = -μ := by simpa [absorptionHazardRate_eq] using hhaz
  rw [hi, hs₀]
  ring

/-- Eigenvalue characterization of `IsQuasiStationaryDist` for `Q = Gᵀ` with `G.IsMarkovGenerator`:
`ρ` is a quasi-stationary distribution if and only if `ρ s₀ = 0`, `∀ s, 0 ≤ ρ s`, `∑ s, ρ s = 1`,
and `ρ ∘ Subtype.val` is an eigenvector of `transientSubmatrix s₀ Q`. -/
theorem isQuasiStationaryDist_iff_transient_eigenvector {S : Type*} [Fintype S] [DecidableEq S]
    {s₀ : S} {G Q : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (hQ : Q = Gᵀ) (ρ : S → ℝ) :
    IsQuasiStationaryDist s₀ Q ρ ↔
      ρ s₀ = 0 ∧ (∀ s, 0 ≤ ρ s) ∧ (∑ s, ρ s = 1) ∧
        ∃ μ : ℝ, transientSubmatrix s₀ Q *ᵥ (ρ ∘ Subtype.val) = μ • (ρ ∘ Subtype.val) := by
  refine ⟨fun hρ ↦ ⟨hρ.apply_absorbing, hρ.nonneg, hρ.sum_eq_one,
    -absorptionHazardRate s₀ Q ρ, transientSubmatrix_mulVec_of_isQuasiStationaryDist hρ⟩,
    fun ⟨hρ₀, hρ_nn, hρ_sum, _, heig⟩ ↦
      (isQuasiStationaryDist_of_transient_mulVec_eq_smul hG hQ hρ₀ hρ_nn hρ_sum heig).1⟩

end QuasiStationaryAndTransient

end ProbabilityTheory
