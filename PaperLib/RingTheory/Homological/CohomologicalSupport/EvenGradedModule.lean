module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Even-Graded Polynomial Modules, Graded Complexity, and Prime Filtrations

For an arbitrary ground field `k` and polynomial ring `S = MvPolynomial (Fin n) k` whose
indeterminates act with cohomological degree `+2`, this module defines polynomial growth bounds
`HasGradedGrowthBound` and graded complexity `gradedComplexity` for sequences `b : ℕ → ℕ`,
introduces the mixin `IsEvenGradedMvModule k n H` on `⨁ q : ℕ, H q`, proves homogeneity of its
annihilator and radical annihilator together with degreewise `k`-finiteness and degree-`n`
polynomial growth, and establishes the variable hyperplane dimension drop and homogeneous prime
filtration theorem.

## Main declarations

* `PaperLib.CohomologicalSupport.HasGradedGrowthBound`,
  `PaperLib.CohomologicalSupport.gradedComplexity`,
  `PaperLib.CohomologicalSupport.hasGradedGrowthBound_zero_iff`,
  `PaperLib.CohomologicalSupport.hasGradedGrowthBound_succ_iff`,
  `PaperLib.CohomologicalSupport.gradedComplexity_def`.
* `PaperLib.CohomologicalSupport.HasGradedGrowthBound.mono`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.of_eventually_le`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.add`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.of_le_add`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.shift_iff`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.sub_iff`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.evenPad_iff`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.sum_shifted_evenPad`,
  `PaperLib.CohomologicalSupport.HasGradedGrowthBound.exists_sum_range_le`.
* `PaperLib.CohomologicalSupport.gradedComplexity_le_iff`,
  `PaperLib.CohomologicalSupport.gradedComplexity_le_of_eventually_le`,
  `PaperLib.CohomologicalSupport.gradedComplexity_eq_zero_iff`,
  `PaperLib.CohomologicalSupport.gradedComplexity_shift`,
  `PaperLib.CohomologicalSupport.gradedComplexity_sub`,
  `PaperLib.CohomologicalSupport.gradedComplexity_of_le_add`,
  `PaperLib.CohomologicalSupport.gradedComplexity_zero`,
  `PaperLib.CohomologicalSupport.gradedComplexity_const`,
  `PaperLib.CohomologicalSupport.gradedComplexity_pow`.
* `PaperLib.CohomologicalSupport.IsEvenGradedMvModule`,
  `PaperLib.CohomologicalSupport.isEvenGradedMvModule_def`,
  `PaperLib.CohomologicalSupport.isEvenGradedMvModule_iff`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.mem_range_lof_iff`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.smul_mem_grade_of_isHomogeneous`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.smul_eq_zero_iff_forall_homogeneousComponent`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.isHomogeneous_annihilator_span_singleton`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.isHomogeneous_annihilator`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.isHomogeneous_radical_annihilator`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.finite_grade`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.hasGradedGrowthBound_finrank`.
* `PaperLib.CohomologicalSupport.exists_X_notMem_ringKrullDim_quotient_sup_span_eq`,
  `PaperLib.CohomologicalSupport.quotientPiece_eq_bot_of_isPrime_of_dim_zero`,
  `PaperLib.CohomologicalSupport.finrank_quotientPiece_zero_of_ne_top`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.exists_prime_filtration`,
  `PaperLib.CohomologicalSupport.IsEvenGradedMvModule.supportDim_eq_iSup_filtration`,
  `PaperLib.CohomologicalSupport.doubleDegreeModule`,
  `PaperLib.CohomologicalSupport.nontrivial_finite_isEvenGradedMvModule_doubleDegree`.

## References

* L. L. Avramov, *Infinite free resolutions*, Six lectures on commutative algebra, Mod. Birkhäuser
  Class., Birkhäuser, Basel (2010), 1–118, doi:10.1007/978-3-0346-0329-4_1.
* L. L. Avramov and R.-O. Buchweitz, *Support varieties and cohomology over complete intersections*,
  Invent. Math. 142 (2000), no. 2, 285–318, doi:10.1007/s002220000090.
* B. Briggs, E. Grifo, and J. Pollitz, *Bounds on cohomological support varieties*, Trans. Amer.
  Math. Soc. Ser. B 11 (2024), no. 21, doi:10.1090/btran/182.
* B. Briggs, E. Grifo, and J. Pollitz, *The embedded deformation problem for monomial ideals*,
  arXiv:2506.10827 (2025).
* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press (1998), ISBN 0-521-56674-6.
* T. H. Gulliksen, *A change of ring theorem with applications to Poincaré series and intersection
  multiplicity*, Math. Scand. 34 (1974), 167–183, doi:10.7146/math.scand.a-11518.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  ISBN 9781139171762, doi:10.1017/CBO9781139171762.
* J. Pollitz, *Cohomological supports over derived complete intersections and local rings*,
  Math. Z. 299 (2021), no. 3–4, 2063–2101, doi:10.1007/s00209-021-02738-2.
* J. Shamash, *The Poincaré series of a local ring*, J. Algebra 12 (1969), 453–470.
* D. K. Taylor, *Ideals generated by monomials in an R-sequence*, Ph.D. thesis, University of
  Chicago (1966), MR2611561.
-/

public section

open scoped DirectSum

namespace PaperLib.CohomologicalSupport

/-! ### Polynomial growth bounds and graded complexity -/

section GradedComplexity

/-- A sequence `b : ℕ → ℕ` satisfies `HasGradedGrowthBound b c` when `b` is eventually `0` (for
`c = 0`) or eventually bounded by `C * q ^ (c - 1)` with `1 ≤ C` (for `c ≥ 1`). -/
@[expose] def HasGradedGrowthBound (b : ℕ → ℕ) (c : ℕ) : Prop :=
  match c with
  | 0 => ∃ N : ℕ, ∀ q ≥ N, b q = 0
  | d + 1 => ∃ C : ℕ, 1 ≤ C ∧ ∃ N : ℕ, ∀ q ≥ N, b q ≤ C * q ^ d

/-- Definitional characterization of `HasGradedGrowthBound b 0`. -/
@[grind =]
theorem hasGradedGrowthBound_zero_iff (b : ℕ → ℕ) :
    HasGradedGrowthBound b 0 ↔ ∃ N : ℕ, ∀ q ≥ N, b q = 0 := Iff.rfl

/-- Definitional characterization of `HasGradedGrowthBound b (d + 1)`. -/
@[grind =]
theorem hasGradedGrowthBound_succ_iff (b : ℕ → ℕ) (d : ℕ) :
    HasGradedGrowthBound b (d + 1) ↔ ∃ C : ℕ, 1 ≤ C ∧ ∃ N : ℕ, ∀ q ≥ N, b q ≤ C * q ^ d :=
  Iff.rfl

/-- The graded complexity of `b : ℕ → ℕ` is the infimum of all polynomial growth bounds `c` for
`b` (totalized to `0` if no polynomial growth bound exists). -/
@[expose] noncomputable def gradedComplexity (b : ℕ → ℕ) : ℕ :=
  sInf {c : ℕ | HasGradedGrowthBound b c}

/-- Definitional unfolding of `gradedComplexity`. -/
theorem gradedComplexity_def (b : ℕ → ℕ) :
    gradedComplexity b = sInf {c : ℕ | HasGradedGrowthBound b c} := rfl

namespace HasGradedGrowthBound

/-- Polynomial growth bounds are monotone in the degree bound `c`. -/
theorem mono {b : ℕ → ℕ} {c c' : ℕ} (hb : HasGradedGrowthBound b c) (hcc' : c ≤ c') :
    HasGradedGrowthBound b c' := by
  cases c with
  | zero =>
    cases c' with
    | zero => exact hb
    | succ d' => obtain ⟨N, hN⟩ := hb; exact ⟨1, le_rfl, N, fun q hq ↦ by simp [hN q hq]⟩
  | succ d =>
    cases c' with
    | zero => omega
    | succ d' =>
      obtain ⟨C, hC, N, hN⟩ := hb
      exact ⟨C, hC, max N 1, fun q hq ↦ (hN q ((le_max_left _ _).trans hq)).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ((le_max_right _ _).trans hq) (by omega)))⟩

/-- If `b₁` is eventually bounded above by `b₂`, any growth bound for `b₂` transfers to `b₁`. -/
theorem of_eventually_le {b₁ b₂ : ℕ → ℕ} {c : ℕ} (hb₂ : HasGradedGrowthBound b₂ c)
    (h : ∃ N : ℕ, ∀ q ≥ N, b₁ q ≤ b₂ q) : HasGradedGrowthBound b₁ c := by
  obtain ⟨N₀, hN₀⟩ := h
  cases c with
  | zero =>
    obtain ⟨N₁, hN₁⟩ := hb₂
    exact ⟨max N₀ N₁, fun q hq ↦ Nat.eq_zero_of_le_zero
      ((hN₀ q ((le_max_left _ _).trans hq)).trans_eq (hN₁ q ((le_max_right _ _).trans hq)))⟩
  | succ d =>
    obtain ⟨C, hC, N₁, hN₁⟩ := hb₂
    exact ⟨C, hC, max N₀ N₁, fun q hq ↦
      (hN₀ q ((le_max_left _ _).trans hq)).trans (hN₁ q ((le_max_right _ _).trans hq))⟩

/-- Pointwise sums preserve polynomial growth bounds. -/
theorem add {b₁ b₂ : ℕ → ℕ} {c : ℕ} (hb₁ : HasGradedGrowthBound b₁ c)
    (hb₂ : HasGradedGrowthBound b₂ c) : HasGradedGrowthBound (fun q ↦ b₁ q + b₂ q) c := by
  cases c with
  | zero =>
    obtain ⟨N₁, hN₁⟩ := hb₁; obtain ⟨N₂, hN₂⟩ := hb₂
    exact ⟨max N₁ N₂, fun q hq ↦ by
      dsimp only; rw [hN₁ q ((le_max_left _ _).trans hq), hN₂ q ((le_max_right _ _).trans hq)]⟩
  | succ d =>
    obtain ⟨C₁, hC₁, N₁, hN₁⟩ := hb₁; obtain ⟨C₂, hC₂, N₂, hN₂⟩ := hb₂
    exact ⟨C₁ + C₂, le_trans hC₁ (Nat.le_add_right _ _), max N₁ N₂, fun q hq ↦ by
      dsimp only; rw [Nat.add_mul]
      exact Nat.add_le_add (hN₁ q ((le_max_left _ _).trans hq))
        (hN₂ q ((le_max_right _ _).trans hq))⟩

/-- Subadditivity: if `b` is eventually bounded by `b₁ + b₂`, growth bounds combine via `max`. -/
theorem of_le_add {b b₁ b₂ : ℕ → ℕ} {c₁ c₂ : ℕ} (h : ∃ N : ℕ, ∀ q ≥ N, b q ≤ b₁ q + b₂ q)
    (hb₁ : HasGradedGrowthBound b₁ c₁) (hb₂ : HasGradedGrowthBound b₂ c₂) :
    HasGradedGrowthBound b (max c₁ c₂) :=
  ((hb₁.mono (le_max_left _ _)).add (hb₂.mono (le_max_right _ _))).of_eventually_le h

/-- Forward degree shifts preserve polynomial growth bounds. -/
theorem shift_iff (b : ℕ → ℕ) (s c : ℕ) :
    HasGradedGrowthBound (fun q ↦ b (q + s)) c ↔ HasGradedGrowthBound b c := by
  cases c with
  | zero =>
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + s, fun q hq ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun q hq ↦ hN _ (by omega)⟩⟩
    simpa [Nat.sub_add_cancel (show s ≤ q by omega)] using hN (q - s) (by omega)
  | succ d =>
    refine ⟨fun ⟨C, hC, N, hN⟩ ↦ ⟨C, hC, N + s, fun q hq ↦ ?_⟩,
      fun ⟨C, hC, N, hN⟩ ↦ ⟨C * 2 ^ d, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by omega)),
        max N (max s 1), fun q hq ↦ ?_⟩⟩
    · have h1 := hN (q - s) (by omega); dsimp only at h1; rw [Nat.sub_add_cancel (by omega)] at h1
      exact h1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.sub_le q s) d))
    · have h2 : (q + s) ^ d ≤ (2 * q) ^ d := Nat.pow_le_pow_left (by omega) d
      rw [Nat.mul_pow] at h2
      exact (hN (q + s) (by omega)).trans
        ((Nat.mul_le_mul_left C h2).trans_eq (mul_assoc _ _ _).symm)

/-- Backward degree shifts preserve polynomial growth bounds. -/
theorem sub_iff (b : ℕ → ℕ) (s c : ℕ) :
    HasGradedGrowthBound (fun q ↦ b (q - s)) c ↔ HasGradedGrowthBound b c := by
  rw [← shift_iff (fun q ↦ b (q - s)) s c]; simp only [Nat.add_sub_cancel]

/-- Even-degree zero-padding `q ↦ if Even q then f (q / 2) else 0` preserves polynomial growth
bounds. -/
theorem evenPad_iff (f : ℕ → ℕ) (c : ℕ) :
    HasGradedGrowthBound (fun q ↦ if Even q then f (q / 2) else 0) c ↔
      HasGradedGrowthBound f c := by
  cases c with
  | zero =>
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun m hm ↦ by simpa using hN (2 * m) (by omega)⟩,
      fun ⟨N, hN⟩ ↦ ⟨2 * N, fun q hq ↦ ?_⟩⟩
    dsimp only; split_ifs with hev <;> [exact hN (q / 2) (by omega); rfl]
  | succ d =>
    refine ⟨fun ⟨C, hC, N, hN⟩ ↦ ⟨C * 2 ^ d,
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by omega)), N, fun m hm ↦ ?_⟩,
      fun ⟨C, hC, N, hN⟩ ↦ ⟨C, hC, 2 * N, fun q hq ↦ ?_⟩⟩
    · have h1 := hN (2 * m) (by omega); dsimp only at h1
      simp only [even_two, Even.mul_right, ↓reduceIte, Nat.mul_div_right _ Nat.zero_lt_two] at h1
      rw [mul_pow] at h1; linarith [h1]
    · dsimp only; split_ifs with hev
      · exact (hN (q / 2) (by omega)).trans
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.div_le_self q 2) d))
      · exact Nat.zero_le _

/-- Finite sums of shifted even-padded sequences preserve polynomial growth bounds. -/
theorem sum_shifted_evenPad {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ) (shift : ι → ℕ) {D : ℕ}
    (hf : ∀ r ∈ s, HasGradedGrowthBound (f r) D) :
    HasGradedGrowthBound (fun q ↦ ∑ r ∈ s,
      if shift r ≤ q ∧ Even (q - shift r) then f r ((q - shift r) / 2) else 0) D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ((hasGradedGrowthBound_zero_iff _).mpr ⟨0, fun _ _ ↦ by simp⟩).mono (Nat.zero_le D)
  | insert r s hrs ih =>
    have hr : HasGradedGrowthBound (fun q ↦
        if shift r ≤ q ∧ Even (q - shift r) then f r ((q - shift r) / 2) else 0) D := by
      rw [← shift_iff _ (shift r) D]
      have hsimp :
          (fun q ↦ if shift r ≤ q + shift r ∧ Even (q + shift r - shift r) then
            f r ((q + shift r - shift r) / 2) else 0) =
          fun q ↦ if Even q then f r (q / 2) else 0 := by
        ext q; simp
      rw [hsimp, evenPad_iff]; exact hf r (Finset.mem_insert_self r s)
    simpa only [Finset.sum_insert hrs] using
      hr.add (ih fun r' hr' ↦ hf r' (Finset.mem_insert_of_mem hr'))

/-- Cumulative sums `∑ m ∈ Finset.range (M + 1), b m` of a sequence satisfying
`HasGradedGrowthBound b c` grow at most like `C * (M + 1) ^ c` for all `M : ℕ`. -/
theorem exists_sum_range_le {b : ℕ → ℕ} {c : ℕ} (hb : HasGradedGrowthBound b c) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), b m ≤ C * (M + 1) ^ c := by
  cases c with
  | zero =>
    obtain ⟨N, hN⟩ := hb
    refine ⟨max 1 (∑ m ∈ Finset.range N, b m), le_max_left _ _, fun M ↦ ?_⟩
    rw [pow_zero, mul_one]; refine le_trans ?_ (le_max_right _ _)
    rcases le_or_gt (M + 1) N with hMN | hNM
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hMN)
    · rw [← Finset.sum_range_add_sum_Ico b hNM.le,
        Finset.sum_eq_zero (fun m hm ↦ hN m (Finset.mem_Ico.mp hm).1), add_zero]
  | succ e =>
    obtain ⟨C, hC, N, hN⟩ := hb; let C0 := ∑ m ∈ Finset.range N, b m
    refine ⟨C0 + C, le_trans hC (Nat.le_add_left _ _), fun M ↦ ?_⟩
    have hsplit : ∑ m ∈ Finset.range (M + 1), b m ≤
        C0 + ∑ m ∈ Finset.Ico N (M + 1), C * m ^ e := by
      rcases le_or_gt (M + 1) N with hMN | hNM
      · exact (Finset.sum_le_sum_of_subset (Finset.range_mono hMN)).trans (Nat.le_add_right _ _)
      · rw [← Finset.sum_range_add_sum_Ico b hNM.le]
        exact Nat.add_le_add_left (Finset.sum_le_sum fun m hm ↦ hN m (Finset.mem_Ico.mp hm).1) C0
    have htail : ∑ m ∈ Finset.Ico N (M + 1), C * m ^ e ≤ C * (M + 1) ^ (e + 1) := by
      calc ∑ m ∈ Finset.Ico N (M + 1), C * m ^ e
        _ ≤ ∑ _ ∈ Finset.Ico N (M + 1), C * (M + 1) ^ e :=
            Finset.sum_le_sum fun m hm ↦
              Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Finset.mem_Ico.mp hm).2.le e)
        _ = (M + 1 - N) * (C * (M + 1) ^ e) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
        _ ≤ (M + 1) * (C * (M + 1) ^ e) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = C * (M + 1) ^ (e + 1) := by rw [pow_succ']; ring
    refine (hsplit.trans (Nat.add_le_add_left htail C0)).trans ?_; rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right C0 (pow_pos (Nat.succ_pos M) _)) _

end HasGradedGrowthBound

/-- Characterization of `gradedComplexity b ≤ c` when `b` admits a polynomial growth bound. -/
theorem gradedComplexity_le_iff {b : ℕ → ℕ} (hb : ∃ c : ℕ, HasGradedGrowthBound b c) {c : ℕ} :
    gradedComplexity b ≤ c ↔ HasGradedGrowthBound b c :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {c | HasGradedGrowthBound b c}) hb).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Monotonicity of `gradedComplexity` under eventual domination (guarded by finiteness of `b₂`).
-/
theorem gradedComplexity_le_of_eventually_le {b₁ b₂ : ℕ → ℕ}
    (hb₂ : ∃ c : ℕ, HasGradedGrowthBound b₂ c) (h : ∃ N : ℕ, ∀ q ≥ N, b₁ q ≤ b₂ q) :
    gradedComplexity b₁ ≤ gradedComplexity b₂ :=
  Nat.sInf_le ((Nat.sInf_mem (s := {c | HasGradedGrowthBound b₂ c}) hb₂).of_eventually_le h)

/-- Characterization of `gradedComplexity b = 0` when `b` admits a polynomial growth bound. -/
theorem gradedComplexity_eq_zero_iff {b : ℕ → ℕ} (hb : ∃ c : ℕ, HasGradedGrowthBound b c) :
    gradedComplexity b = 0 ↔ ∃ N : ℕ, ∀ q ≥ N, b q = 0 := by
  rw [← Nat.le_zero, gradedComplexity_le_iff hb, hasGradedGrowthBound_zero_iff]

/-- Graded complexity is invariant under forward degree shifts. -/
@[simp]
theorem gradedComplexity_shift (b : ℕ → ℕ) (s : ℕ) :
    gradedComplexity (fun q ↦ b (q + s)) = gradedComplexity b := by
  simp only [gradedComplexity_def]; congr 1; ext c; exact HasGradedGrowthBound.shift_iff b s c

/-- Graded complexity is invariant under backward degree shifts. -/
@[simp]
theorem gradedComplexity_sub (b : ℕ → ℕ) (s : ℕ) :
    gradedComplexity (fun q ↦ b (q - s)) = gradedComplexity b := by
  simp only [gradedComplexity_def]; congr 1; ext c; exact HasGradedGrowthBound.sub_iff b s c

/-- Subadditivity of `gradedComplexity` under eventual sum bounds. -/
theorem gradedComplexity_of_le_add {b b₁ b₂ : ℕ → ℕ}
    (hb₁ : ∃ c : ℕ, HasGradedGrowthBound b₁ c) (hb₂ : ∃ c : ℕ, HasGradedGrowthBound b₂ c)
    (h : ∃ N : ℕ, ∀ q ≥ N, b q ≤ b₁ q + b₂ q) :
    gradedComplexity b ≤ max (gradedComplexity b₁) (gradedComplexity b₂) :=
  Nat.sInf_le (HasGradedGrowthBound.of_le_add h
    (Nat.sInf_mem (s := {c | HasGradedGrowthBound b₁ c}) hb₁)
    (Nat.sInf_mem (s := {c | HasGradedGrowthBound b₂ c}) hb₂))

/-- The identically zero sequence has graded complexity `0`. -/
@[simp]
theorem gradedComplexity_zero : gradedComplexity (fun _ ↦ 0) = 0 :=
  (gradedComplexity_eq_zero_iff ⟨0, 0, fun _ _ ↦ rfl⟩).mpr ⟨0, fun _ _ ↦ rfl⟩

/-- Every nonzero constant sequence has graded complexity `1`. -/
theorem gradedComplexity_const {m : ℕ} (hm : m ≠ 0) : gradedComplexity (fun _ ↦ m) = 1 := by
  have hb : HasGradedGrowthBound (fun _ ↦ m) 1 := ⟨m, Nat.pos_of_ne_zero hm, 0, fun _ _ ↦ by simp⟩
  refine le_antisymm (Nat.sInf_le hb) ?_; by_contra! hlt
  obtain ⟨N, hN⟩ := (gradedComplexity_eq_zero_iff ⟨1, hb⟩).mp (by omega); exact hm (hN N le_rfl)

/-- The power sequence `q ↦ q ^ d` has graded complexity `d + 1`. -/
theorem gradedComplexity_pow (d : ℕ) : gradedComplexity (fun q ↦ q ^ d) = d + 1 := by
  have hb : HasGradedGrowthBound (fun q ↦ q ^ d) (d + 1) := ⟨1, le_rfl, 0, fun _ _ ↦ by simp⟩
  refine le_antisymm (Nat.sInf_le hb) ?_; by_contra! hlt
  have hle := (gradedComplexity_le_iff ⟨d + 1, hb⟩).mp (Nat.lt_succ_iff.mp hlt)
  cases d with
  | zero => obtain ⟨N, hN⟩ := hle; simpa using hN N le_rfl
  | succ e =>
    obtain ⟨C, _, N, hN⟩ := hle
    have h1 := hN (max N (C + 1)) (le_max_left _ _)
    have hqC : C + 1 ≤ max N (C + 1) := le_max_right _ _
    have hpow : (max N (C + 1)) ^ (e + 1) = max N (C + 1) * (max N (C + 1)) ^ e := pow_succ' _ _
    have hpos : 0 < (max N (C + 1)) ^ e := pow_pos (by omega) e
    nlinarith

end GradedComplexity

private lemma finite_of_surjective_pi {k ι N : Type*} [Field k] [_root_.Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [AddCommGroup N] [Module k N]
    [∀ i, Module.Finite k (M i)] (f : (∀ i, M i) →ₗ[k] N) (hf : Function.Surjective f) :
    Module.Finite k N :=
  Module.Finite.of_surjective f hf

private lemma finrank_pi_of_finite {k ι : Type*} [Field k] [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module.Finite k (M i)] :
    Module.finrank k (∀ i, M i) = ∑ i, Module.finrank k (M i) :=
  Module.finrank_pi_fintype k

/-! ### Even-graded modules over `MvPolynomial (Fin n) k` and homogeneous annihilators -/

section EvenGradedModule

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An `ℕ`-graded `k`-module `⨁ q : ℕ, H q` equipped with an `MvPolynomial (Fin n) k`-module
structure is an *even-graded `MvPolynomial (Fin n) k`-module* when scalars in `k` act
compatibly and each indeterminate `MvPolynomial.X i` sends degree `q` into degree `q + 2`. -/
class IsEvenGradedMvModule (k : Type*) [Field k] (n : ℕ) (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)]
    [Module (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] : Prop where
  /-- Scalar multiplication over `MvPolynomial (Fin n) k` restricts compatibly to `k`. -/
  isScalarTower : IsScalarTower k (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)
  /-- Each polynomial indeterminate `MvPolynomial.X i` maps degree `q` into degree `q + 2`. -/
  smul_X_mem : ∀ (i : Fin n) (q : ℕ) (x : H q),
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • DirectSum.of H q x ∈
      LinearMap.range (DirectSum.lof k ℕ H (q + 2))

attribute [instance] IsEvenGradedMvModule.isScalarTower

/-- Definitional unfolding of `IsEvenGradedMvModule`. -/
theorem isEvenGradedMvModule_def (k : Type*) [Field k] (n : ℕ) (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)]
    [Module (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] :
    IsEvenGradedMvModule k n H ↔
      IsScalarTower k (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q) ∧
        ∀ (i : Fin n) (q : ℕ) (x : H q),
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • DirectSum.of H q x ∈
            LinearMap.range (DirectSum.lof k ℕ H (q + 2)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Equational characterization of `IsEvenGradedMvModule`. -/
@[grind =]
theorem isEvenGradedMvModule_iff (k : Type*) [Field k] (n : ℕ) (H : ℕ → Type*)
    [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)]
    [Module (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] :
    IsEvenGradedMvModule k n H ↔
      IsScalarTower k (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q) ∧
        ∀ (i : Fin n) (q : ℕ) (x : H q),
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • DirectSum.of H q x ∈
            LinearMap.range (DirectSum.lof k ℕ H (q + 2)) :=
  isEvenGradedMvModule_def k n H

namespace IsEvenGradedMvModule

variable {k : Type*} [Field k] {n : ℕ} {H : ℕ → Type*}
  [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)]
  [Module (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)]

/-- Membership in `LinearMap.range (DirectSum.lof k ℕ H p)` means all coordinates away from `p`
vanish. -/
theorem mem_range_lof_iff {y : ⨁ q : ℕ, H q} {p : ℕ} :
    y ∈ LinearMap.range (DirectSum.lof k ℕ H p) ↔ ∀ q ≠ p, y q = 0 := by
  refine ⟨fun ⟨x, hx⟩ q hqp ↦ ?_, fun h ↦ ⟨y p, DFinsupp.ext fun q ↦ ?_⟩⟩
  · subst hx; exact DirectSum.of_eq_of_ne _ _ _ hqp
  · by_cases hqp : q = p
    · subst hqp; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hqp, h q hqp]

variable [IsEvenGradedMvModule k n H]

/-- Any homogeneous polynomial of degree `m` maps degree `q` into degree `q + 2 * m`. -/
theorem smul_mem_grade_of_isHomogeneous {m q : ℕ} {f : MvPolynomial (Fin n) k}
    {u : ⨁ r : ℕ, H r} (hf : f.IsHomogeneous m)
    (hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q)) :
    f • u ∈ LinearMap.range (DirectSum.lof k ℕ H (q + 2 * m)) := by
  have hmul : ∀ (g : MvPolynomial (Fin n) k) (p : ℕ) (v : ⨁ r : ℕ, H r),
      g ∈ MvPolynomial.homogeneousSubmodule (Fin n) k 1 →
      v ∈ LinearMap.range (DirectSum.lof k ℕ H p) →
      g • v ∈ LinearMap.range (DirectSum.lof k ℕ H (p + 2)) := by
    intro g p v hg hv; rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hg
    obtain ⟨y, rfl⟩ := hv
    induction hg using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; simpa [DirectSum.lof_eq_of] using smul_X_mem i p y
    | zero => rw [zero_smul]; exact zero_mem _
    | add _ _ _ _ hx₁ hx₂ => rw [add_smul]; exact add_mem hx₁ hx₂
    | smul c _ _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ c hx
  have hf' : f ∈ (MvPolynomial.homogeneousSubmodule (Fin n) k 1) ^ m := by
    rw [MvPolynomial.homogeneousSubmodule_one_pow]; exact hf
  clear hf; induction m generalizing f with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span] at hf'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf'
    simpa [smul_assoc] using Submodule.smul_mem _ c hu
  | succ m ih =>
    rw [pow_succ'] at hf'
    refine Submodule.mul_induction_on hf' (fun g hg _ hh ↦ ?_) (fun _ _ hx hy ↦ by
      rw [add_smul]; exact add_mem hx hy)
    rw [mul_smul, show q + 2 * (m + 1) = (q + 2 * m) + 2 by omega]
    exact hmul g (q + 2 * m) _ hg (ih hh)

private lemma smul_apply_of_mem_grade {q₀ : ℕ} {u : ⨁ r : ℕ, H r}
    (hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀)) (g : MvPolynomial (Fin n) k) (q : ℕ) :
    (g • u) q = if q₀ ≤ q ∧ Even (q - q₀) then
        (MvPolynomial.homogeneousComponent ((q - q₀) / 2) g • u) q else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g, Finset.sum_smul]
  rw [DFinsupp.finsetSum_apply]
  have hvan (m : ℕ) (hm : q₀ + 2 * m ≠ q) : (MvPolynomial.homogeneousComponent m g • u) q = 0 :=
    (mem_range_lof_iff.mp (smul_mem_grade_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous m g) hu)) q hm.symm
  split_ifs with hq
  · obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hq.2; have hmq : (q - q₀) / 2 = m := by omega
    rw [hmq]; by_cases hm_mem : m ∈ Finset.range (g.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem m hm_mem fun j _ _ ↦ hvan j (by omega)
    · have hz : MvPolynomial.homogeneousComponent m g = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero m g
          (by rw [Finset.mem_range, not_lt] at hm_mem; omega)
      rw [hz, zero_smul, DirectSum.zero_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hvan j fun _ ↦ hm_mem (by rwa [← (by omega : j = m)])
  · exact Finset.sum_eq_zero fun j _ ↦ hvan j fun _ ↦ hq ⟨by omega, ⟨j, by omega⟩⟩

/-- Multiplying a homogeneous element of degree `q₀` by `f` vanishes iff every homogeneous
component of `f` annihilates it. -/
theorem smul_eq_zero_iff_forall_homogeneousComponent {q₀ : ℕ} {u : ⨁ q : ℕ, H q}
    (hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀)) (f : MvPolynomial (Fin n) k) :
    f • u = 0 ↔ ∀ m : ℕ, MvPolynomial.homogeneousComponent m f • u = 0 := by
  refine ⟨fun hfu m ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (MvPolynomial.homogeneousComponent m f • u) (q₀ + 2 * m) = 0 := by
      have hc := smul_apply_of_mem_grade hu f (q₀ + 2 * m)
      simp only [Nat.le_add_right, Nat.add_sub_cancel_left, even_two_mul, true_and, ↓reduceIte,
        Nat.mul_div_right _ Nat.zero_lt_two] at hc
      rw [← hc, hfu, DirectSum.zero_apply]
    refine DFinsupp.ext fun q ↦ ?_; by_cases hq : q = q₀ + 2 * m
    · subst hq; exact h0
    · exact (mem_range_lof_iff.mp (smul_mem_grade_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous m f) hu)) q hq
  · conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, Finset.sum_smul]
    exact Finset.sum_eq_zero fun m _ ↦ h m

/-- The annihilator of any homogeneous element of an even-graded module is a homogeneous ideal. -/
theorem isHomogeneous_annihilator_span_singleton {q₀ : ℕ} {u : ⨁ q : ℕ, H q}
    (hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀)) :
    (Submodule.span (MvPolynomial (Fin n) k) {u}).annihilator.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin n) k) := by
  intro m f hf; rw [Submodule.mem_annihilator_span_singleton] at hf ⊢
  change (MvPolynomial.decomposition.decompose' f m : MvPolynomial (Fin n) k) • u = 0
  rw [MvPolynomial.decomposition.decompose'_apply]
  exact (smul_eq_zero_iff_forall_homogeneousComponent hu f).mp hf m

/-- The annihilator of an even-graded `MvPolynomial (Fin n) k`-module is a homogeneous ideal. -/
theorem isHomogeneous_annihilator :
    (Module.annihilator (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin n) k) := by
  have heq : Module.annihilator (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q) =
      ⨅ (q : ℕ) (x : H q),
        (Submodule.span (MvPolynomial (Fin n) k) {DirectSum.of H q x}).annihilator := by
    refine le_antisymm (le_iInf fun q ↦ le_iInf fun x f hf ↦ ?_)
      (fun f hf ↦ Module.mem_annihilator.mpr fun z ↦ ?_)
    · rw [Submodule.mem_annihilator_span_singleton]
      exact Module.mem_annihilator.mp hf (DirectSum.of H q x)
    · induction z using DirectSum.induction_on with
      | zero => simp
      | of q x =>
        rw [Ideal.mem_iInf] at hf; have hq := hf q; rw [Ideal.mem_iInf] at hq
        exact (Submodule.mem_annihilator_span_singleton _ _).mp (hq x)
      | add _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  rw [heq]
  exact Ideal.IsHomogeneous.iInf₂ fun q x ↦ isHomogeneous_annihilator_span_singleton ⟨x, rfl⟩

/-- The radical of the annihilator of an even-graded `MvPolynomial (Fin n) k`-module is
homogeneous. -/
theorem isHomogeneous_radical_annihilator :
    (Module.annihilator (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)).radical.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin n) k) :=
  isHomogeneous_annihilator.radical

private lemma finite_grade_and_hasGradedGrowthBound
    [Module.Finite (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] :
    (∀ q : ℕ, Module.Finite k (H q)) ∧
      HasGradedGrowthBound (fun q ↦ Module.finrank k (H q)) n := by
  classical
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin n) k) (M := ⨁ q : ℕ, H q)
  let G : Finset (Σ i : Fin r, ℕ) := Finset.univ.sigma fun i ↦ (g i).support
  let u : G → ⨁ q : ℕ, H q := fun p ↦ DirectSum.of H p.1.2 (g p.1.1 p.1.2)
  have hgen : Submodule.span (MvPolynomial (Fin n) k) (Set.range u) = ⊤ := by
    refine le_antisymm le_top ?_; rw [← hg, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [← DirectSum.sum_support_of (g i)]
    exact Submodule.sum_mem _ fun q hq ↦ Submodule.subset_span
      ⟨⟨⟨i, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hq⟩⟩, rfl⟩
  let degPiece (q : ℕ) (p : G) : Submodule k (MvPolynomial (Fin n) k) :=
    if p.1.2 ≤ q ∧ Even (q - p.1.2) then
      MvPolynomial.homogeneousSubmodule (Fin n) k ((q - p.1.2) / 2)
    else ⊥
  let mapPiece (q : ℕ) (p : G) : degPiece q p →ₗ[k] H q :=
    { toFun f := (f.1 • u p) q
      map_add' _ _ := by simp [add_smul]
      map_smul' c f := by dsimp; rw [smul_assoc, DirectSum.smul_apply] }
  let totalMap (q : ℕ) : (∀ p : G, degPiece q p) →ₗ[k] H q :=
    ∑ p : G, (mapPiece q p).comp (LinearMap.proj p)
  have hsurj (q : ℕ) : Function.Surjective (totalMap q) := fun y ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin n) k)).mp
      (hgen ▸ Submodule.mem_top : DirectSum.of H q y ∈ _)
    refine ⟨fun p ↦ if hp : p.1.2 ≤ q ∧ Even (q - p.1.2) then
      ⟨MvPolynomial.homogeneousComponent ((q - p.1.2) / 2) (c p), by
        dsimp [degPiece]; simp only [hp, and_self, ↓reduceIte]
        exact MvPolynomial.homogeneousComponent_mem _ _⟩ else 0, ?_⟩
    have hcoord (p : G) : (if hp : p.1.2 ≤ q ∧ Even (q - p.1.2) then
        ((MvPolynomial.homogeneousComponent ((q - p.1.2) / 2) (c p) • u p) q) else 0) =
        (c p • u p) q := by
      have hu_p : u p ∈ LinearMap.range (DirectSum.lof k ℕ H p.1.2) :=
        ⟨g p.1.1 p.1.2, DirectSum.lof_eq_of k ℕ H p.1.2 _⟩
      conv_rhs => rw [smul_apply_of_mem_grade hu_p]
      split_ifs <;> simp
    have hsum_eq : totalMap q (fun p ↦ if hp : p.1.2 ≤ q ∧ Even (q - p.1.2) then
        ⟨MvPolynomial.homogeneousComponent ((q - p.1.2) / 2) (c p), by
          dsimp [degPiece]; simp only [hp, and_self, ↓reduceIte]
          exact MvPolynomial.homogeneousComponent_mem _ _⟩ else 0) =
        ∑ p : G, (c p • u p) q := by
      simp only [totalMap, mapPiece, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
        LinearMap.proj_apply, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hcoord p]; split_ifs with hp <;> simp
    rw [hsum_eq, ← DFinsupp.finsetSum_apply, hc, DirectSum.of_eq_same]
  have hfin_piece (q : ℕ) (p : G) : Module.Finite k (degPiece q p) := by
    by_cases hp : p.1.2 ≤ q ∧ Even (q - p.1.2)
    · rw [show degPiece q p = MvPolynomial.homogeneousSubmodule (Fin n) k ((q - p.1.2) / 2) by
        simp [degPiece, hp]]
      exact TauCeti.homogeneousSubmodule_moduleFinite _
    · rw [show degPiece q p = ⊥ by simp [degPiece, hp]]; exact inferInstance
  refine ⟨fun q ↦ @finite_of_surjective_pi k G (H q) _ _ (fun p ↦ ↥(degPiece q p))
      _ _ _ _ (hfin_piece q) (totalMap q) (hsurj q), ?_⟩
  have hfinrank_le (q : ℕ) : Module.finrank k (H q) ≤ ∑ p : G, Module.finrank k (degPiece q p) :=
    (LinearMap.finrank_le_finrank_of_surjective (hsurj q)).trans
      (@finrank_pi_of_finite k G _ _ (fun p ↦ ↥(degPiece q p)) _ _ (hfin_piece q)).le
  cases n with
  | zero =>
    refine ⟨2 + G.sup (fun p ↦ p.2), fun q hq ↦ Nat.eq_zero_of_le_zero
      ((hfinrank_le q).trans (Finset.sum_eq_zero fun p _ ↦ ?_).le)⟩
    have hsup : p.1.2 ≤ G.sup (fun x ↦ x.2) := Finset.le_sup (f := fun x : Σ _ : Fin r, ℕ ↦ x.2) p.2
    by_cases hp : p.1.2 ≤ q ∧ Even (q - p.1.2)
    · rw [show degPiece q p = MvPolynomial.homogeneousSubmodule (Fin 0) k ((q - p.1.2) / 2) by
        simp [degPiece, hp], TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
        Nat.multichoose_eq, Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [show degPiece q p = ⊥ by simp [degPiece, hp]]; exact _root_.finrank_bot k _
  | succ d =>
    refine ⟨max 1 G.card * 2 ^ d, one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (one_le_pow₀ (by omega)), max d 1, fun q hq ↦ ?_⟩
    have hqd : d ≤ q := (le_max_left _ _).trans hq
    have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
    have hpiece : ∀ p : G, Module.finrank k (degPiece q p) ≤ 2 ^ d * q ^ d := fun p ↦ by
      by_cases hp : p.1.2 ≤ q ∧ Even (q - p.1.2)
      · rw [show degPiece q p = MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k ((q - p.1.2) / 2)
            by simp [degPiece, hp], TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
          Fintype.card_fin, Nat.multichoose_eq,
          show d + 1 + (q - p.1.2) / 2 - 1 = (q - p.1.2) / 2 + d by omega,
          ← Nat.choose_symm (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hdesc := Nat.descFactorial_le_pow ((q - p.1.2) / 2 + d) d
        rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
        have hch2 : ((q - p.1.2) / 2 + d) ^ d ≤ (2 * q) ^ d := Nat.pow_le_pow_left (by omega) d
        rw [Nat.mul_pow] at hch2
        exact ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)).trans hdesc).trans hch2
      · rw [show degPiece q p = ⊥ by simp [degPiece, hp], _root_.finrank_bot]; exact Nat.zero_le _
    refine (hfinrank_le q).trans ((Finset.sum_le_sum fun p _ ↦ hpiece p).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- Every homogeneous component `H q` of a finitely generated even-graded module is
finite-dimensional over `k`. -/
theorem finite_grade [Module.Finite (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] (q : ℕ) :
    Module.Finite k (H q) :=
  finite_grade_and_hasGradedGrowthBound (n := n) (H := H).1 q

/-- The Hilbert sequence `q ↦ Module.finrank k (H q)` of a finitely generated even-graded module
over `MvPolynomial (Fin n) k` always satisfies `HasGradedGrowthBound _ n`. -/
theorem hasGradedGrowthBound_finrank [Module.Finite (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] :
    HasGradedGrowthBound (fun q ↦ Module.finrank k (H q)) n :=
  finite_grade_and_hasGradedGrowthBound.2

end IsEvenGradedMvModule

end EvenGradedModule

/-! ### Variable hyperplane drop and homogeneous prime filtrations -/

section PrimeFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma not_isUnit_mk_X_of_isHomogeneous {k : Type*} [Field k] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) k)}
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (hne : P ≠ ⊤) (i : Fin n) :
    ¬ IsUnit (Ideal.Quotient.mk P (MvPolynomial.X i)) := by
  rintro ⟨u, hu⟩
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : _ˣ) : MvPolynomial (Fin n) k ⧸ P)
  have hmem : MvPolynomial.X i * g - 1 ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hg, Units.mul_inv,
      sub_self]
  have h0 := MvPolynomial.homogeneousComponent_mem_of_mem hP hmem 0
  rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq, map_sub, map_mul,
    map_one, MvPolynomial.constantCoeff_X, zero_mul, zero_sub, map_neg, map_one] at h0
  exact hne ((Ideal.eq_top_iff_one P).mpr (P.neg_mem_iff.mp h0))

/-- **Variable hyperplane drop.** For a homogeneous prime ideal `P` of `MvPolynomial (Fin n) k`
with `ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = d + 1`, there exists an indeterminate
`MvPolynomial.X i ∉ P` such that quotienting by `P ⊔ Ideal.span {MvPolynomial.X i}` drops the
Krull dimension to `d`. -/
theorem exists_X_notMem_ringKrullDim_quotient_sup_span_eq
    {k : Type*} [Field k] {n : ℕ} {P : Ideal (MvPolynomial (Fin n) k)}
    [P.IsPrime] (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    {d : ℕ} (hdim : ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = (d + 1 : ℕ)) :
    ∃ i : Fin n, MvPolynomial.X i ∉ P ∧
      ringKrullDim (MvPolynomial (Fin n) k ⧸ (P ⊔ Ideal.span {MvPolynomial.X i})) = d := by
  let S := MvPolynomial (Fin n) k
  have hX : ∃ i : Fin n, MvPolynomial.X i ∉ P := by
    by_contra! h_all
    have hsurj : Function.Surjective (algebraMap k (S ⧸ P)) := fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨a, rfl⟩
      | add _ _ hp hq => obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; exact ⟨a + b, by simp [ha, hb]⟩
      | mul_X _ i _ => exact ⟨0, by simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h_all i)]⟩
    have : Nontrivial (S ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
    let e : k ≃+* S ⧸ P :=
      RingEquiv.ofBijective (algebraMap k (S ⧸ P)) ⟨(algebraMap k (S ⧸ P)).injective, hsurj⟩
    have h0 : ringKrullDim (S ⧸ P) = 0 :=
      (ringKrullDim_eq_of_ringEquiv e).symm.trans (ringKrullDim_eq_zero_of_field k)
    rw [hdim] at h0; norm_cast at h0
  obtain ⟨i, hi⟩ := hX; refine ⟨i, hi, ?_⟩
  let A := S ⧸ P; let x : A := Ideal.Quotient.mk P (MvPolynomial.X i)
  have hx0 : x ≠ 0 := fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hspan_ne_top : Ideal.span {x} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]; rintro ⟨y, hy⟩
    exact not_isUnit_mk_X_of_isHomogeneous hP Ideal.IsPrime.ne_top' i
      (IsUnit.of_mul_eq_one y hy.symm)
  have hq_dim : ∀ q ∈ (Ideal.span {x}).minimalPrimes, ringKrullDim (A ⧸ q) = (d : ℕ) := by
    intro q hq; have : q.IsPrime := hq.isPrime
    have hq_ht : q.height = 1 := le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) q hq)
      ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hx0)).trans (Ideal.height_mono hq.le))
    have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType k q
    have h1 : (q.height : WithBot ℕ∞) = 1 := by rw [hq_ht]; rfl
    rw [h1, hdim, add_comm] at hform; exact ENat.WithBot.add_one_cancel.mp hform
  obtain ⟨q₀, hq₀⟩ := Ideal.nonempty_minimalPrimes hspan_ne_top
  have hsup_dim : ringKrullDim (A ⧸ Ideal.span {x}) = (d : ℕ) := by
    rw [ringKrullDim_quotient_eq_iSup_minimalPrimes]
    exact le_antisymm (iSup₂_le fun q hq ↦ (hq_dim q hq).le)
      (le_iSup₂_of_le q₀ hq₀ (hq_dim q₀ hq₀).ge)
  rw [show Ideal.span {x} = (Ideal.span {MvPolynomial.X i}).map (Ideal.Quotient.mk P) from by
    rw [Ideal.map_span, Set.image_singleton]] at hsup_dim
  rwa [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup P _)]

/-- For a homogeneous prime ideal `P` of `MvPolynomial (Fin n) k` with zero quotient Krull
dimension, every positive-degree graded quotient piece vanishes. -/
theorem quotientPiece_eq_bot_of_isPrime_of_dim_zero
    {k : Type*} [Field k] {n : ℕ} {P : Ideal (MvPolynomial (Fin n) k)}
    [P.IsPrime] (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (hdim : ringKrullDim (MvPolynomial (Fin n) k ⧸ P) = 0) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) P m = ⊥ := by
  let S := MvPolynomial (Fin n) k
  have hX : ∀ i : Fin n, MvPolynomial.X i ∈ P := fun i ↦ by
    by_contra hi; let A := S ⧸ P; let x : A := Ideal.Quotient.mk P (MvPolynomial.X i)
    have hx0 : x ≠ 0 := fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hspan_ne_top : Ideal.span {x} ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]; rintro ⟨y, hy⟩
      exact not_isUnit_mk_X_of_isHomogeneous hP Ideal.IsPrime.ne_top' i
        (IsUnit.of_mul_eq_one y hy.symm)
    obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (Ideal.span {x}) hspan_ne_top
    have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < ⟨M, hM_max.isPrime⟩ := by
      change (⊥ : Ideal A) < M
      refine lt_of_le_of_ne bot_le fun hbot ↦ hx0 ?_
      exact Ideal.mem_bot.mp (hbot ▸ hM_le (Ideal.mem_span_singleton_self x))
    have hpos : (0 : WithBot ℕ∞) < ringKrullDim A := by
      rw [ringKrullDim, Order.krullDim_pos_iff]; exact ⟨_, _, hlt⟩
    rw [hdim] at hpos; exact lt_irrefl _ hpos
  rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]; intro f hf
  have h1 : (MvPolynomial.homogeneousSubmodule (Fin n) k 1 : Submodule k S) ≤
      P.restrictScalars k := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hX i
  have hf' : f ∈ (MvPolynomial.homogeneousSubmodule (Fin n) k 1) ^ m := by
    rw [MvPolynomial.homogeneousSubmodule_one_pow]; exact hf
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [pow_succ'] at hf'
  refine Submodule.mul_induction_on hf' (fun g hg h _ ↦ ?_) (fun _ _ ha hb ↦ P.add_mem ha hb)
  rw [mul_comm]; exact P.mul_mem_left h (h1 hg)

/-- For any proper ideal `P` of `MvPolynomial (Fin n) k`, the degree-`0` graded quotient piece
has `k`-dimension `1`. -/
theorem finrank_quotientPiece_zero_of_ne_top
    {k : Type*} [Field k] {n : ℕ} {P : Ideal (MvPolynomial (Fin n) k)} (hne : P ≠ ⊤) :
    Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) P 0) =
      1 := by
  let f : k →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) P 0 :=
    { toFun c := ⟨algebraMap k _ c,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ P (MvPolynomial.isHomogeneous_C _ c)⟩
      map_add' a b := Subtype.ext (map_add _ a b)
      map_smul' a b := Subtype.ext (by simp [Algebra.smul_def]) }
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have : Nontrivial (MvPolynomial (Fin n) k ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hne
      exact (algebraMap k _).injective (congrArg Subtype.val hab)
    · obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ P).mp hx
      rw [MvPolynomial.mem_homogeneousSubmodule,
        ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨p.coeff 0, Subtype.ext (by
        change Ideal.Quotient.mk P (MvPolynomial.C (p.coeff 0)) = Ideal.Quotient.mk P p; rw [← hp])⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_self]


namespace IsEvenGradedMvModule

section FiltrationSupport

variable {k : Type*} [Field k] {n : ℕ} {H : ℕ → Type*}
  [∀ q, AddCommGroup (H q)] [Module (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)]

private def IsGradedSubmodule (N : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)) : Prop :=
  ∀ x ∈ N, ∀ q : ℕ, DirectSum.of H q (x q) ∈ N

private lemma isGradedSubmodule_bot :
    IsGradedSubmodule (⊥ : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)) := by
  intro x hx q; rw [Submodule.mem_bot] at hx; subst hx; simp

private lemma isGradedSubmodule_sup {N₁ N₂ : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)}
    (h₁ : IsGradedSubmodule N₁) (h₂ : IsGradedSubmodule N₂) : IsGradedSubmodule (N₁ ⊔ N₂) := by
  intro x hx q
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hx
  rw [DirectSum.add_apply, map_add]; exact Submodule.add_mem_sup (h₁ y₁ hy₁ q) (h₂ y₂ hy₂ q)

private lemma supportDim_eq_max_quotient {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    Module.supportDim R M = max (Module.supportDim R N) (Module.supportDim R (M ⧸ N)) := by
  rw [Module.supportDim, Module.support_of_exact (f := N.subtype) (g := N.mkQ) (fun x ↦ by simp)
      N.injective_subtype (Submodule.mkQ_surjective N),
    Order.krullDim_union_of_isUpperSet (fun _ _ h ↦ Module.mem_support_mono h)
      (fun _ _ h ↦ Module.mem_support_mono h)]
  rfl

/-- The support Krull dimension of a finitely generated even-graded module equals the supremum
of `ringKrullDim (S ⧸ P r)` over the primes of any homogeneous prime filtration. -/
theorem supportDim_eq_iSup_filtration {t : ℕ}
    {M : Fin (t + 1) → Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)}
    {P : Fin t → Ideal (MvPolynomial (Fin n) k)}
    (h0 : M 0 = ⊥) (htop : M (Fin.last t) = ⊤) (hmono : Monotone M)
    (hsubq : ∀ r : Fin t,
      Nonempty ((M r.succ ⧸ (M r.castSucc).comap (M r.succ).subtype) ≃ₗ[MvPolynomial (Fin n) k]
        MvPolynomial (Fin n) k ⧸ P r)) :
    Module.supportDim (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q) =
      ⨆ r : Fin t, ringKrullDim (MvPolynomial (Fin n) k ⧸ P r) := by
  let S := MvPolynomial (Fin n) k
  have hdim_prefix : ∀ (j : ℕ) (hj : j ≤ t),
      Module.supportDim S (M ⟨j, Nat.lt_succ_of_le hj⟩) =
        ⨆ (r : Fin t) (_ : r.1 < j), ringKrullDim (S ⧸ P r) := by
    intro j; induction j with
    | zero =>
      intro hj; have hm0 : M ⟨0, Nat.lt_succ_of_le hj⟩ = ⊥ := h0
      rw [hm0, Module.supportDim_eq_bot_of_subsingleton]; simp
    | succ j ih =>
      intro hj; let r : Fin t := ⟨j, hj⟩
      have hcomap_eq : Module.supportDim S ↥((M r.castSucc).comap (M r.succ).subtype) =
          Module.supportDim S (M r.castSucc) :=
        Module.supportDim_eq_of_equiv
          (Submodule.comapSubtypeEquivOfLe (hmono (Fin.castSucc_le_succ r)))
      obtain ⟨eqv⟩ := hsubq r
      have hquot_eq : Module.supportDim S (M r.succ ⧸ (M r.castSucc).comap (M r.succ).subtype) =
          ringKrullDim (S ⧸ P r) := by
        rw [Module.supportDim_eq_of_equiv eqv, Module.supportDim_quotient_eq_ringKrullDim]
      have hsucc : (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (t + 1)) = r.succ := rfl
      have hcast :
          (⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : Fin (t + 1)) = r.castSucc := rfl
      rw [hsucc, supportDim_eq_max_quotient ((M r.castSucc).comap (M r.succ).subtype),
        hcomap_eq, hquot_eq, ← hcast, ih (Nat.le_of_succ_le hj)]
      refine le_antisymm (max_le (iSup₂_le fun r' hr' ↦ le_iSup₂_of_le r' (by omega) le_rfl)
        (le_iSup₂_of_le r (by dsimp [r]; omega) le_rfl)) (iSup₂_le fun r' hr' ↦ ?_)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hlt | heq
      · exact le_max_of_le_left (le_iSup₂_of_le r' hlt le_rfl)
      · obtain rfl : r' = r := Fin.ext heq; exact le_max_right _ _
  have hfull := hdim_prefix t le_rfl
  have hM_last : M ⟨t, Nat.lt_succ_self t⟩ = ⊤ := htop
  rw [hM_last, Module.supportDim_eq_of_equiv Submodule.topEquiv] at hfull
  rw [hfull]; exact iSup_congr fun r ↦ by simp [r.2]; rfl

end FiltrationSupport

section PrimeFiltrationConstruction

variable {k : Type*} [Field k] {n : ℕ} {H : ℕ → Type*}
  [∀ q, AddCommGroup (H q)] [∀ q, Module k (H q)]
  [Module (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] [IsEvenGradedMvModule k n H]

private noncomputable def gradeSlice
    (N : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)) (q : ℕ) : Submodule k (H q) :=
  (N.restrictScalars k).comap (DirectSum.lof k ℕ H q)

private lemma mem_iff_forall_mem_gradeSlice
    {N : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)}
    (hN : IsGradedSubmodule N) (x : ⨁ q : ℕ, H q) :
    x ∈ N ↔ ∀ q : ℕ, x q ∈ gradeSlice N q := by
  refine ⟨fun hx q ↦ hN x hx q, fun h ↦ ?_⟩
  classical
  rw [← DirectSum.sum_support_of x]
  exact Submodule.sum_mem _ fun q _ ↦ h q

private lemma isGradedSubmodule_span_singleton {q₀ : ℕ}
    {u : ⨁ q : ℕ, H q} (hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀)) :
    IsGradedSubmodule (Submodule.span (MvPolynomial (Fin n) k) {u}) := by
  intro x hx q
  obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_apply_of_mem_grade hu]
  split_ifs with hq
  · obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hq.2
    have hqeq : q₀ + 2 * m = q := by omega
    obtain ⟨y, hy⟩ : MvPolynomial.homogeneousComponent ((q - q₀) / 2) f • u ∈
        LinearMap.range (DirectSum.lof k ℕ H q) := by
      rw [show (q - q₀) / 2 = m by omega, ← hqeq]
      exact smul_mem_grade_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous m f) hu
    have hyq : y = (MvPolynomial.homogeneousComponent ((q - q₀) / 2) f • u) q := by
      rw [← hy, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [← hyq]
    change DirectSum.lof k ℕ H q y ∈ Submodule.span (MvPolynomial (Fin n) k) {u}
    rw [hy]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · rw [map_zero]; exact zero_mem _

private lemma exists_isPrime_annihilator_of_nontrivial [Nontrivial (⨁ q : ℕ, H q)] :
    ∃ (q₀ : ℕ) (x : H q₀), x ≠ 0 ∧
      (Submodule.span (MvPolynomial (Fin n) k) {DirectSum.of H q₀ x}).annihilator.IsPrime := by
  let S := MvPolynomial (Fin n) k
  let 𝒜nn : Set (Ideal S) :=
    { I | ∃ (q : ℕ) (x : H q), x ≠ 0 ∧ I = (Submodule.span S {DirectSum.of H q x}).annihilator }
  have hne : 𝒜nn.Nonempty := by
    obtain ⟨z, hz⟩ := exists_ne (0 : ⨁ q : ℕ, H q)
    obtain ⟨q, hq⟩ := DFunLike.ne_iff.mp hz
    exact ⟨_, q, z q, hq, rfl⟩
  obtain ⟨P, ⟨q₀, x₀, hx₀, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing S) 𝒜nn hne
  refine ⟨q₀, x₀, hx₀, ?_⟩
  let u := DirectSum.of H q₀ x₀
  have hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀) := ⟨x₀, rfl⟩
  rw [(isHomogeneous_annihilator_span_singleton hu).isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {a b} ⟨i, _⟩ ⟨j, hb⟩ hab ↦ ?_⟩
  · have h1 : (1 : S) ∈ (Submodule.span S {u}).annihilator := htop ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul] at h1
    exact hx₀ (by simpa [u, DirectSum.of_eq_same] using congrArg (· q₀) h1)
  · by_cases hbm : b ∈ (Submodule.span S {u}).annihilator
    · exact Or.inr hbm
    · left
      rw [Submodule.mem_annihilator_span_singleton] at hbm ⊢
      obtain ⟨y, hy⟩ := smul_mem_grade_of_isHomogeneous hb hu
      have hy_eq : DirectSum.of H (q₀ + 2 * j) y = b • u := by simpa [DirectSum.lof_eq_of] using hy
      have hy0 : y ≠ 0 := fun hyz ↦ hbm (by rw [← hy_eq, hyz, map_zero])
      have hle : (Submodule.span S {u}).annihilator ≤
          (Submodule.span S {DirectSum.of H (q₀ + 2 * j) y}).annihilator := by
        intro r hr; rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
        rw [hy_eq, smul_comm, hr, smul_zero]
      by_cases heq : (Submodule.span S {u}).annihilator =
          (Submodule.span S {DirectSum.of H (q₀ + 2 * j) y}).annihilator
      · rw [← Submodule.mem_annihilator_span_singleton, heq,
          Submodule.mem_annihilator_span_singleton, hy_eq, ← mul_smul]
        rw [Submodule.mem_annihilator_span_singleton] at hab; exact hab
      · exact absurd (lt_of_le_of_ne hle heq) (hmax _ ⟨q₀ + 2 * j, y, hy0, rfl⟩)

private lemma span_singleton_finrank_eq {q₀ : ℕ} {x : H q₀} (q : ℕ) :
    Module.finrank k
        (gradeSlice (Submodule.span (MvPolynomial (Fin n) k) {DirectSum.of H q₀ x}) q) =
      if q₀ ≤ q ∧ Even (q - q₀) then
        Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n) k)
          (Submodule.span (MvPolynomial (Fin n) k) {DirectSum.of H q₀ x}).annihilator
          ((q - q₀) / 2))
      else 0 := by
  let S := MvPolynomial (Fin n) k; let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) k
  let u : ⨁ r : ℕ, H r := DirectSum.of H q₀ x; let P := (Submodule.span S {u}).annihilator
  have hu : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀) := ⟨x, rfl⟩
  split_ifs with hq
  · obtain ⟨m, hm_eq⟩ := even_iff_exists_two_mul.mp hq.2
    have hmq : (q - q₀) / 2 = m := by omega
    have hq_eq : q₀ + 2 * m = q := by omega
    rw [hmq]
    let f₁ : 𝒜 m →ₗ[k] gradeSlice (Submodule.span S {u}) q :=
      { toFun p := ⟨(p.1 • u) q, by
          obtain ⟨y, hy⟩ := (hq_eq ▸ smul_mem_grade_of_isHomogeneous p.2 hu :
            p.1 • u ∈ LinearMap.range (DirectSum.lof k ℕ H q))
          have hyq : y = (p.1 • u) q := by simp [← hy, DirectSum.lof_eq_of, DirectSum.of_eq_same]
          change DirectSum.lof k ℕ H q ((p.1 • u) q) ∈ Submodule.span S {u}
          rw [← hyq, hy]; exact Submodule.mem_span_singleton.mpr ⟨p.1, rfl⟩⟩
        map_add' _ _ := Subtype.ext (by simp [add_smul])
        map_smul' c p := Subtype.ext (by dsimp; rw [smul_assoc, DirectSum.smul_apply]) }
    let f₂ : 𝒜 m →ₗ[k] TauCeti.GradedAlgebra.quotientPiece 𝒜 P m :=
      { toFun p := ⟨Ideal.Quotient.mk P p.1, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 P p.2⟩
        map_add' _ _ := Subtype.ext (map_add _ _ _)
        map_smul' c p := Subtype.ext (map_smul (Ideal.Quotient.mkₐ k P) c p.1) }
    have hsurj₁ : Function.Surjective f₁ := fun ⟨y, hy⟩ ↦ by
      obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hy
      refine ⟨⟨MvPolynomial.homogeneousComponent m g, MvPolynomial.homogeneousComponent_mem m g⟩,
        Subtype.ext ?_⟩
      have hcoord := smul_apply_of_mem_grade hu g q
      simp only [hq, and_self, ↓reduceIte, hmq] at hcoord
      have hyq : (g • u) q = y := by
        have := congrArg (· q) hg; simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using this
      exact hcoord.symm.trans hyq
    have hsurj₂ : Function.Surjective f₂ := fun ⟨y, hy⟩ ↦ by
      obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 P).mp hy
      exact ⟨⟨p, hp⟩, Subtype.ext rfl⟩
    have hker : LinearMap.ker f₁ = LinearMap.ker f₂ := by
      ext p; simp only [LinearMap.mem_ker, Subtype.ext_iff, f₁, f₂, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem, P,
        Submodule.mem_annihilator_span_singleton]
      refine ⟨fun hpq ↦ DFinsupp.ext fun r ↦ ?_, fun hpu ↦ by rw [hpu, DirectSum.zero_apply]⟩
      by_cases hr : r = q
      · subst hr; exact hpq
      · exact (mem_range_lof_iff.mp (hq_eq ▸ smul_mem_grade_of_isHomogeneous p.2 hu)) r hr
    exact ((LinearMap.quotKerEquivOfSurjective f₁ hsurj₁).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans
        (LinearMap.quotKerEquivOfSurjective f₂ hsurj₂))).finrank_eq
  · have hbot : gradeSlice (Submodule.span S {u}) q = ⊥ := by
      rw [eq_bot_iff]; intro y hy; obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hy
      have hyq : y = (g • u) q := by
        have := congrArg (· q) hg; simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using this.symm
      rw [Submodule.mem_bot, hyq, smul_apply_of_mem_grade hu g q]; simp [hq]
    rw [hbot]; exact _root_.finrank_bot k _

private noncomputable def quotDirectSumEquiv
    (N : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)) (hN : IsGradedSubmodule N) :
    ((⨁ q : ℕ, H q) ⧸ N) ≃ₗ[k] (⨁ q : ℕ, H q ⧸ gradeSlice N q) :=
  let φ : (⨁ q : ℕ, H q) →ₗ[k] (⨁ q : ℕ, H q ⧸ gradeSlice N q) :=
    DirectSum.lmap (R := k) (fun q ↦ (gradeSlice N q).mkQ)
  have hker : LinearMap.ker φ = N.restrictScalars k := by
    ext x; rw [LinearMap.mem_ker, DFinsupp.ext_iff]
    simp only [φ, DirectSum.lmap_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      DirectSum.zero_apply]; exact (mem_iff_forall_mem_gradeSlice hN x).symm
  let toQuot : ((⨁ q : ℕ, H q) ⧸ N) →ₗ[k] (⨁ q : ℕ, H q ⧸ gradeSlice N q) :=
    { toFun x := Quotient.liftOn' x φ fun a b hab ↦ by
        have hab_eq : (Submodule.Quotient.mk a : (⨁ q : ℕ, H q) ⧸ N) = Submodule.Quotient.mk b :=
          Quotient.sound hab
        rw [Submodule.Quotient.eq] at hab_eq; rw [← sub_eq_zero, ← map_sub]
        exact LinearMap.mem_ker.mp (hker ▸ (Submodule.restrictScalars_mem k N (a - b)).mpr hab_eq)
      map_add' := by rintro ⟨a⟩ ⟨b⟩; exact map_add φ a b
      map_smul' c := by rintro ⟨a⟩; exact map_smul φ c a }
  LinearEquiv.ofBijective toQuot
    ⟨by rintro ⟨a⟩ ⟨b⟩ hab; change Submodule.Quotient.mk a = Submodule.Quotient.mk b
        rw [Submodule.Quotient.eq]; change a - b ∈ N
        rw [← Submodule.restrictScalars_mem k, ← hker, LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr hab,
     fun y ↦ by
       obtain ⟨x, rfl⟩ := (DirectSum.lmap_surjective (R := k) (fun q ↦ (gradeSlice N q).mkQ)).mpr
         (fun q ↦ Submodule.mkQ_surjective _) y
       exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

private lemma exists_prime_filtration_step
    [Module.Finite (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)]
    (N : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q))
    (hN : IsGradedSubmodule N) (htop : N ≠ ⊤) :
    ∃ (N' : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q))
      (P₀ : Ideal (MvPolynomial (Fin n) k)) (q₀ : ℕ),
      N < N' ∧ IsGradedSubmodule N' ∧ P₀.IsPrime ∧
      P₀.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) ∧
      Nonempty ((N' ⧸ N.comap N'.subtype) ≃ₗ[MvPolynomial (Fin n) k]
        MvPolynomial (Fin n) k ⧸ P₀) ∧
      (∀ q : ℕ, Module.finrank k (H q ⧸ gradeSlice N q) =
        Module.finrank k (H q ⧸ gradeSlice N' q) +
          if q₀ ≤ q ∧ Even (q - q₀) then
            Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
              (MvPolynomial.homogeneousSubmodule (Fin n) k) P₀ ((q - q₀) / 2))
          else 0) := by
  let S := MvPolynomial (Fin n) k; let H' : ℕ → Type _ := fun q ↦ H q ⧸ gradeSlice N q
  let e_k := quotDirectSumEquiv N hN
  let modS : Module S (⨁ q : ℕ, H' q) :=
    { smul f y := e_k (f • e_k.symm y)
      one_smul y := by change e_k ((1 : S) • e_k.symm y) = y; rw [one_smul, e_k.apply_symm_apply]
      mul_smul f g y := by
        change e_k ((f * g) • e_k.symm y) = e_k (f • e_k.symm (e_k (g • e_k.symm y)))
        rw [e_k.symm_apply_apply, mul_smul]
      smul_zero f := by change e_k (f • e_k.symm 0) = 0; rw [map_zero, smul_zero, map_zero]
      smul_add f y z := by
        change e_k (f • e_k.symm (y + z)) = e_k (f • e_k.symm y) + e_k (f • e_k.symm z)
        rw [map_add, smul_add, map_add]
      add_smul f g y := by
        change e_k ((f + g) • e_k.symm y) = e_k (f • e_k.symm y) + e_k (g • e_k.symm y)
        rw [add_smul, map_add]
      zero_smul y := by change e_k ((0 : S) • e_k.symm y) = 0; rw [zero_smul, map_zero] }
  let : Module S (⨁ q : ℕ, H' q) := modS
  have htower : IsScalarTower k S (⨁ q : ℕ, H' q) := ⟨fun c f y ↦ by
    change e_k ((c • f) • e_k.symm y) = c • e_k (f • e_k.symm y); rw [smul_assoc, map_smul]⟩
  have he_mk (x : ⨁ q : ℕ, H q) :
      e_k (Submodule.Quotient.mk x) = DirectSum.lmap (R := k) (fun q ↦ (gradeSlice N q).mkQ) x :=
    rfl
  have hX_mem : ∀ (i : Fin n) (q : ℕ) (y : H' q), (MvPolynomial.X i : S) • DirectSum.of H' q y ∈
      LinearMap.range (DirectSum.lof k ℕ H' (q + 2)) := by
    intro i q y; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (gradeSlice N q) y
    have he_symm : e_k.symm (DirectSum.of H' q ((gradeSlice N q).mkQ x)) =
        Submodule.Quotient.mk (DirectSum.of H q x) := by
      apply e_k.injective; rw [e_k.apply_symm_apply, he_mk, DirectSum.lmap_of]
    change e_k ((MvPolynomial.X i : S) • e_k.symm _) ∈ _; rw [he_symm]
    change e_k (Submodule.Quotient.mk ((MvPolynomial.X i : S) • DirectSum.of H q x)) ∈ _
    obtain ⟨z, hz⟩ := smul_X_mem (k := k) (n := n) (H := H) i q x
    rw [← hz, DirectSum.lof_eq_of, he_mk]
    exact ⟨(gradeSlice N (q + 2)).mkQ z, by rw [DirectSum.lof_eq_of, DirectSum.lmap_of]⟩
  let : IsEvenGradedMvModule k n H' := ⟨htower, hX_mem⟩
  let e_S : ((⨁ q : ℕ, H q) ⧸ N) ≃ₗ[S] (⨁ q : ℕ, H' q) :=
    { __ := e_k
      map_smul' f y := by
        change e_k (f • y) = e_k (f • e_k.symm (e_k y)); rw [e_k.symm_apply_apply] }
  have : Module.Finite S (⨁ q : ℕ, H' q) := Module.Finite.equiv e_S
  have hnt_H' : Nontrivial (⨁ q : ℕ, H' q) := by
    obtain ⟨x, y, hxy⟩ := (Submodule.Quotient.nontrivial_iff.mpr htop).exists_pair_ne
    exact ⟨⟨e_S x, e_S y, e_S.injective.ne hxy⟩⟩
  obtain ⟨q₀, ū, hū0, hP_prime⟩ :=
    @exists_isPrime_annihilator_of_nontrivial k _ n H' _ _ modS ⟨htower, hX_mem⟩ hnt_H'
  obtain ⟨u₀, rfl⟩ := Submodule.mkQ_surjective (gradeSlice N q₀) ū
  let u : ⨁ q : ℕ, H q := DirectSum.of H q₀ u₀
  let v : ⨁ q : ℕ, H' q := DirectSum.of H' q₀ ((gradeSlice N q₀).mkQ u₀)
  let P₀ : Ideal S := (Submodule.span S {v}).annihilator
  let N' : Submodule S (⨁ q : ℕ, H q) := N ⊔ Submodule.span S {u}
  have hu_mem : u ∈ LinearMap.range (DirectSum.lof k ℕ H q₀) := ⟨u₀, rfl⟩
  have hN' : IsGradedSubmodule N' :=
    isGradedSubmodule_sup hN (isGradedSubmodule_span_singleton hu_mem)
  have hlt : N < N' := lt_of_le_of_ne le_sup_left fun heq ↦ hū0
    ((Submodule.Quotient.mk_eq_zero _).mpr
      (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)))
  have heu : e_S (N.mkQ u) = v := by
    change e_k (N.mkQ u) = v; rw [Submodule.mkQ_apply, he_mk]; exact DirectSum.lmap_of _ _ _
  refine ⟨N', P₀, q₀, hlt, hN', hP_prime,
    isHomogeneous_annihilator_span_singleton (H := H') ⟨_, DirectSum.lof_eq_of _ _ _ _ _⟩,
    ⟨?_⟩, fun q ↦ ?_⟩
  · let qMapN' := (e_S.toLinearMap.comp N.mkQ).domRestrict N'
    have hrange : LinearMap.range qMapN' = Submodule.span S {v} := by
      ext y; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, qMapN',
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Subtype.exists]
      refine ⟨fun ⟨x, hxN', hx⟩ ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hxN'
        obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
        rw [← hx, map_add, map_smul, N.mkQ_apply y₁,
          (Submodule.Quotient.mk_eq_zero N).mpr hy₁, zero_add, map_smul, heu]
        exact Submodule.mem_span_singleton.mpr ⟨f, rfl⟩
      · obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨f • u, Submodule.mem_sup_right (Submodule.smul_mem _ f
          (Submodule.mem_span_singleton_self u)), by rw [map_smul, map_smul, heu]⟩
    have hker : LinearMap.ker qMapN' = N.comap N'.subtype := by
      ext ⟨x, _⟩; simp [qMapN', LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    let toSpan : S →ₗ[S] Submodule.span S {v} :=
      (LinearMap.toSpanSingleton S (⨁ q : ℕ, H' q) v).codRestrict (Submodule.span S {v})
        fun f ↦ Submodule.mem_span_singleton.mpr ⟨f, rfl⟩
    have hspan_surj : Function.Surjective toSpan := fun ⟨y, hy⟩ ↦ by
      obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨f, rfl⟩
    have hspan_ker : LinearMap.ker toSpan = P₀ := by ext f; simp [toSpan, P₀]
    exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (qMapN'.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).trans
      (((toSpan.quotKerEquivRange.trans (LinearEquiv.ofEq _ _
        (LinearMap.range_eq_top.mpr hspan_surj))).trans Submodule.topEquiv).symm.trans
        (Submodule.quotEquivOfEq _ _ hspan_ker))
  · have hfin_Hq : Module.Finite k (H q) := finite_grade (n := n) q
    have hle_slice : gradeSlice N q ≤ gradeSlice N' q := Submodule.comap_mono hlt.le
    let sliceMap : gradeSlice N' q →ₗ[k] gradeSlice (Submodule.span S {v}) q :=
      { toFun x := ⟨(gradeSlice N q).mkQ x.1, by
          obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.mp x.2
          obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
          have hx_eq : x.1 = y₁ q + (f • u) q := by
            have := congrArg (· q) hsum
            simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using this.symm
          have hy₁q : y₁ q ∈ gradeSlice N q := by
            change DirectSum.lof k ℕ H q (y₁ q) ∈ N
            rw [DirectSum.lof_eq_of]; exact hN y₁ hy₁ q
          have hmk : (gradeSlice N q).mkQ x.1 = (gradeSlice N q).mkQ ((f • u) q) := by
            rw [hx_eq, map_add, (gradeSlice N q).mkQ_apply (y₁ q),
              (Submodule.Quotient.mk_eq_zero _).mpr hy₁q, zero_add]
          have hev : DirectSum.of H' q ((gradeSlice N q).mkQ ((f • u) q)) =
              e_S (N.mkQ (DirectSum.of H q ((f • u) q))) := by
            change _ = e_k (N.mkQ _); rw [N.mkQ_apply, he_mk, DirectSum.lmap_of]
          change DirectSum.lof k ℕ H' q _ ∈ Submodule.span S {v}
          rw [hmk, DirectSum.lof_eq_of, hev]
          obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp (isGradedSubmodule_span_singleton
            hu_mem (f • u) (Submodule.mem_span_singleton.mpr ⟨f, rfl⟩) q)
          rw [← hg, map_smul, map_smul, heu]; exact Submodule.mem_span_singleton.mpr ⟨g, rfl⟩⟩
        map_add' _ _ := Subtype.ext (map_add _ _ _)
        map_smul' c a := Subtype.ext (map_smul _ c a.1) }
    have hslice_surj : Function.Surjective sliceMap := fun ⟨y, hy⟩ ↦ by
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (gradeSlice N q) y
      obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hy
      have hgz : (g • v) q = (gradeSlice N q).mkQ z := by
        rw [hg, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      have hmk_g : (gradeSlice N q).mkQ ((g • u) q) = (g • v) q := by
        have h1 : e_S (N.mkQ (g • u)) = g • v := by rw [map_smul, map_smul, heu]
        have h2 : e_S (N.mkQ (g • u)) =
            DirectSum.lmap (R := k) (fun q ↦ (gradeSlice N q).mkQ) (g • u) := by
          change e_k (N.mkQ (g • u)) = _; rw [N.mkQ_apply, he_mk]
        simpa [DirectSum.lmap_apply] using congrArg (· q) (h2.symm.trans h1)
      have hgu_mem : (g • u) q ∈ gradeSlice N' q := by
        change DirectSum.lof k ℕ H q ((g • u) q) ∈ N'
        rw [DirectSum.lof_eq_of]
        exact hN' (g • u) (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨g, rfl⟩)) q
      exact ⟨⟨(g • u) q, hgu_mem⟩, Subtype.ext (by
        change (gradeSlice N q).mkQ ((g • u) q) = (gradeSlice N q).mkQ z; rw [hmk_g, hgz])⟩
    have hslice_ker :
        LinearMap.ker sliceMap = (gradeSlice N q).comap (gradeSlice N' q).subtype := by
      ext ⟨x, _⟩
      simp only [sliceMap, LinearMap.mem_ker, Subtype.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
        ZeroMemClass.coe_zero, Submodule.mkQ_apply, Submodule.mem_comap, Submodule.coe_subtype]
      exact Submodule.Quotient.mk_eq_zero (gradeSlice N q)
    have hfin_sub := ((Submodule.quotEquivOfEq _ _ hslice_ker).symm.trans
      ((sliceMap.quotKerEquivRange.trans (LinearEquiv.ofEq _ _
        (LinearMap.range_eq_top.mpr hslice_surj))).trans Submodule.topEquiv)).finrank_eq
    dsimp only [S, v] at hfin_sub
    have hadd1 := Submodule.finrank_quotient_add_finrank (gradeSlice N q)
    have hadd2 := Submodule.finrank_quotient_add_finrank (gradeSlice N' q)
    have hadd3 :=
      Submodule.finrank_quotient_add_finrank ((gradeSlice N q).comap (gradeSlice N' q).subtype)
    have hsub_eq := (Submodule.comapSubtypeEquivOfLe hle_slice).finrank_eq
    rw [← span_singleton_finrank_eq (H := H') q]; omega

private lemma exists_prime_filtration_from
    [Module.Finite (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)]
    (N : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)) (hN : IsGradedSubmodule N) :
    ∃ (t : ℕ) (M : Fin (t + 1) → Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q))
      (P : Fin t → Ideal (MvPolynomial (Fin n) k)) (shift : Fin t → ℕ),
      M 0 = N ∧ M (Fin.last t) = ⊤ ∧ StrictMono M ∧
      (∀ r : Fin t, (P r).IsPrime ∧
        (P r).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) ∧
        Nonempty ((M r.succ ⧸ (M r.castSucc).comap (M r.succ).subtype) ≃ₗ[MvPolynomial (Fin n) k]
          MvPolynomial (Fin n) k ⧸ P r)) ∧
      (∀ q : ℕ, Module.finrank k (H q ⧸ gradeSlice N q) = ∑ r : Fin t,
        if shift r ≤ q ∧ Even (q - shift r) then
          Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
            (MvPolynomial.homogeneousSubmodule (Fin n) k) (P r) ((q - shift r) / 2))
        else 0) := by
  let S := MvPolynomial (Fin n) k
  have hwf : WellFounded (fun a b : Submodule S (⨁ q : ℕ, H q) ↦ b < a) := wellFounded_gt
  induction N using hwf.induction with
  | h N ih =>
    by_cases htop : N = ⊤
    · subst htop
      refine ⟨0, fun _ ↦ ⊤, Fin.elim0, Fin.elim0, rfl, rfl, fun _ _ h ↦ by omega,
        fun r ↦ r.elim0, fun q ↦ ?_⟩
      have hslice : gradeSlice (⊤ : Submodule S (⨁ q : ℕ, H q)) q = ⊤ := by ext x; simp [gradeSlice]
      rw [hslice]
      have : Subsingleton (H q ⧸ (⊤ : Submodule k (H q))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      simpa using Module.finrank_zero_of_subsingleton (R := k) (M := H q ⧸ (⊤ : Submodule k (H q)))
    · obtain ⟨N', P₀, q₀, hlt, hN', hP_prime, hP_hom, ⟨e_subq⟩, hstep⟩ :=
        exists_prime_filtration_step N hN htop
      obtain ⟨t', M', P', shift', hM'0, hM'top, hM'strict, hP'props, hfin'⟩ := ih N' hlt hN'
      let M_res : Fin (t' + 2) → Submodule S (⨁ q : ℕ, H q) := Fin.cons N M'
      let P_res : Fin (t' + 1) → Ideal S := Fin.cons P₀ P'
      let shift_res : Fin (t' + 1) → ℕ := Fin.cons q₀ shift'
      refine ⟨t' + 1, M_res, P_res, shift_res, rfl,
        by dsimp [M_res]; rw [← Fin.succ_last, Fin.cons_succ, hM'top], ?_, ?_, fun q ↦ ?_⟩
      · intro a b hab
        refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
        · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl _)) (fun b' _ ↦ ?_) b hab
          change N < M' b'
          exact lt_of_lt_of_le (hM'0 ▸ hlt) (hM'strict.monotone (Fin.zero_le b'))
        · refine Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _)) (fun b' hab ↦ ?_) b hab
          exact hM'strict (Fin.succ_lt_succ_iff.mp hab)
      · refine Fin.cases ⟨hP_prime, hP_hom, ⟨?_⟩⟩ hP'props
        change (M' 0 ⧸ N.comap (M' 0).subtype) ≃ₗ[S] S ⧸ P₀
        rw [hM'0]; exact e_subq
      · rw [hstep q, hfin' q, Fin.sum_univ_succ]
        simp only [P_res, shift_res, Fin.cons_zero, Fin.cons_succ]
        exact add_comm _ _

/-- **Homogeneous prime filtration.** A finitely generated even-graded `MvPolynomial (Fin n) k`
module admits a finite strictly increasing filtration by submodules whose subquotients are
isomorphic to `S ⧸ P r` for homogeneous primes `P r` of `S`, with exact degree-by-degree
`k`-dimension decomposition. -/
theorem exists_prime_filtration [Module.Finite (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)] :
    ∃ (t : ℕ) (M : Fin (t + 1) → Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q))
      (P : Fin t → Ideal (MvPolynomial (Fin n) k)) (shift : Fin t → ℕ),
      M 0 = ⊥ ∧ M (Fin.last t) = ⊤ ∧ StrictMono M ∧
      (∀ r : Fin t, (P r).IsPrime ∧
        (P r).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k) ∧
        Nonempty ((M r.succ ⧸ (M r.castSucc).comap (M r.succ).subtype) ≃ₗ[MvPolynomial (Fin n) k]
          MvPolynomial (Fin n) k ⧸ P r)) ∧
      (∀ q : ℕ, Module.finrank k (H q) = ∑ r : Fin t,
        if shift r ≤ q ∧ Even (q - shift r) then
          Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
            (MvPolynomial.homogeneousSubmodule (Fin n) k) (P r) ((q - shift r) / 2))
        else 0) := by
  obtain ⟨t, M, P, shift, h0, htop, hstrict, hprops, hfin⟩ :=
    exists_prime_filtration_from (⊥ : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q))
      isGradedSubmodule_bot
  refine ⟨t, M, P, shift, h0, htop, hstrict, hprops, fun q ↦ ?_⟩
  have hslice : gradeSlice (⊥ : Submodule (MvPolynomial (Fin n) k) (⨁ q : ℕ, H q)) q = ⊥ := by
    ext x; simp only [gradeSlice, Submodule.mem_comap, Submodule.mem_bot, DirectSum.lof_eq_of]
    exact ⟨fun h ↦ by simpa [DirectSum.of_eq_same] using congrArg (· q) h, fun h ↦ by simp [h]⟩
  rw [← (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, ← hslice]; exact hfin q

end PrimeFiltrationConstruction

end IsEvenGradedMvModule

end PrimeFiltration

/-! ### Concrete `[Nontrivial]` rank-2 parity-mixing witness -/

section ConcreteWitness


attribute [local instance] MvPolynomial.gradedAlgebra


/-- Degree-`+2` `MvPolynomial (Fin 1) k`-module structure on
`⨁ q : ℕ, ↥(homogeneousSubmodule (Fin 1) k q)`, where `X 0` acts as multiplication by `(X 0) ^ 2`
(realizing $\mathrm{Ext}^*_{k[x]/(x^2)}(k, k) \cong k[t]$ with $\deg t = 1$ in all even and odd
degrees). -/
@[expose, instance_reducible]
noncomputable def doubleDegreeModule (k : Type*) [Field k] :
    Module (MvPolynomial (Fin 1) k)
      (⨁ q : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin 1) k q)) :=
  let e := DirectSum.decomposeLinearEquiv (MvPolynomial.homogeneousSubmodule (Fin 1) k)
  let φ : MvPolynomial (Fin 1) k →+* MvPolynomial (Fin 1) k :=
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ 2)).toRingHom
  { smul f y := e (φ f * e.symm y)
    one_smul y := by change e (φ 1 * e.symm y) = y; rw [map_one, one_mul, e.apply_symm_apply]
    mul_smul f g y := by
      change e (φ (f * g) * e.symm y) = e (φ f * e.symm (e (φ g * e.symm y)))
      rw [e.symm_apply_apply, φ.map_mul, mul_assoc]
    smul_zero f := by change e (φ f * e.symm 0) = 0; rw [map_zero, mul_zero, map_zero]
    smul_add f y z := by
      change e (φ f * e.symm (y + z)) = e (φ f * e.symm y) + e (φ f * e.symm z)
      rw [map_add, mul_add, map_add]
    add_smul f g y := by
      change e (φ (f + g) * e.symm y) = e (φ f * e.symm y) + e (φ g * e.symm y)
      rw [map_add, add_mul, map_add]
    zero_smul y := by change e (φ 0 * e.symm y) = 0; rw [map_zero, zero_mul, map_zero] }

/-- Over any field `k`, `⨁ q : ℕ, ↥(homogeneousSubmodule (Fin 1) k q)` equipped with
`doubleDegreeModule k` is nontrivial (nonzero in every even and odd degree `q`), finitely
generated of rank `2` over `MvPolynomial (Fin 1) k`, and satisfies `IsEvenGradedMvModule`. -/
theorem nontrivial_finite_isEvenGradedMvModule_doubleDegree (k : Type*) [Field k] :
    let _ := doubleDegreeModule k
    Nontrivial (⨁ q : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin 1) k q)) ∧
      Module.Finite (MvPolynomial (Fin 1) k)
        (⨁ q : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin 1) k q)) ∧
      IsEvenGradedMvModule k 1 (fun q ↦ ↥(MvPolynomial.homogeneousSubmodule (Fin 1) k q)) := by
  let S := MvPolynomial (Fin 1) k; let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) k
  let : Module S (⨁ q : ℕ, ↥(𝒜 q)) := doubleDegreeModule k
  let e := DirectSum.decomposeLinearEquiv 𝒜
  let φ : S →+* S := (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : S) ^ 2)).toRingHom
  have hnt : Nontrivial (⨁ q : ℕ, ↥(𝒜 q)) := e.symm.surjective.nontrivial
  have htower : IsScalarTower k S (⨁ q : ℕ, ↥(𝒜 q)) := ⟨fun c f y ↦ by
    change e (φ (c • f) * e.symm y) = c • e (φ f * e.symm y)
    have hφc : φ (c • f) = c • φ f :=
      map_smul (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : S) ^ 2)) c f
    rw [hφc, smul_mul_assoc, map_smul]⟩
  have hX : ∀ (i : Fin 1) (q : ℕ) (x : 𝒜 q),
      (MvPolynomial.X i : S) • DirectSum.of (fun q ↦ ↥(𝒜 q)) q x ∈
        LinearMap.range (DirectSum.lof k ℕ (fun q ↦ ↥(𝒜 q)) (q + 2)) := by
    intro i q x
    have hφX : φ (MvPolynomial.X i) = (MvPolynomial.X 0 : S) ^ 2 := MvPolynomial.aeval_X _ i
    have hmem : (MvPolynomial.X 0 : S) ^ 2 * x.1 ∈ 𝒜 (q + 2) := by
      rw [add_comm q 2]
      exact SetLike.GradedMul.mul_mem ((MvPolynomial.isHomogeneous_X k 0).pow 2) x.2
    refine ⟨⟨(MvPolynomial.X 0 : S) ^ 2 * x.1, hmem⟩, ?_⟩
    change DirectSum.lof k ℕ _ (q + 2) _ = e (φ (MvPolynomial.X i) * e.symm (DirectSum.of _ q x))
    apply e.symm.injective
    rw [e.symm_apply_apply, hφX]
    simp [e, DirectSum.decomposeLinearEquiv_symm_apply, DirectSum.lof_eq_of]
  have hspan : ∀ p : S, ∃ f₀ f₁ : S, p = φ f₀ + φ f₁ * MvPolynomial.X 0 := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C a, 0, ?_⟩
      change MvPolynomial.C a = (MvPolynomial.aeval _) (MvPolynomial.C a) + φ 0 * _
      rw [MvPolynomial.aeval_C, map_zero, zero_mul, add_zero]; rfl
    | add p q hp hq =>
      obtain ⟨f₀, f₁, rfl⟩ := hp; obtain ⟨g₀, g₁, rfl⟩ := hq
      exact ⟨f₀ + g₀, f₁ + g₁, by rw [map_add, map_add]; ring⟩
    | mul_X p i hp =>
      obtain ⟨f₀, f₁, rfl⟩ := hp
      obtain rfl : i = 0 := Subsingleton.elim i 0
      refine ⟨f₁ * MvPolynomial.X 0, f₀, ?_⟩
      have hφX : φ (MvPolynomial.X 0) = (MvPolynomial.X 0 : S) ^ 2 := MvPolynomial.aeval_X _ 0
      rw [map_mul, hφX]; ring
  have hfin : Module.Finite S (⨁ q : ℕ, ↥(𝒜 q)) := by
    classical
    refine ⟨{e 1, e (MvPolynomial.X 0)}, eq_top_iff.mpr fun y _ ↦ ?_⟩
    obtain ⟨f₀, f₁, hf⟩ := hspan (e.symm y)
    have hy : y = f₀ • e 1 + f₁ • e (MvPolynomial.X 0) := by
      apply e.symm.injective
      change e.symm y = e.symm (e (φ f₀ * e.symm (e 1)) + e (φ f₁ * e.symm (e (MvPolynomial.X 0))))
      rw [map_add, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply,
        e.symm_apply_apply, mul_one, ← hf]
    rw [hy]
    exact add_mem (Submodule.smul_mem _ f₀ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ f₁ (Submodule.subset_span (by simp)))
  exact ⟨hnt, hfin, ⟨htower, hX⟩⟩

end ConcreteWitness

end PaperLib.CohomologicalSupport
