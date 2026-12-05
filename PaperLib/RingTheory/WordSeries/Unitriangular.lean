module

public import PaperLib.RingTheory.WordSeries.Jacobi

import Mathlib.RingTheory.Ideal.Operations

/-!
# Filtration Convergence, Automatic Continuity, and Unitriangular Automorphisms

Filtration Cauchy convergence and limits on `TauCeti.WordSeries ι R`, filtration-closed additive
submodules and the closed commutator submodule, automatic continuity and filtration preservation
of algebra endomorphisms over finite-alphabet fields, powers of the augmentation filtration ideal,
a closed-ideal Nakayama lemma, degree truncation `truncSeries`, unitriangular automorphisms with
finite depth, projective limits of depth-growing automorphisms, the commutator-chase limit lemma,
elementary properties of closed ideals in quotients, and concrete non-trivial witnesses over
`Fin 2` and `ℤ`.

## Main declarations

- `TauCeti.WordSeries.IsFiltCauchy`, `IsFiltLimit`, `filtLimit`, `isFiltLimit_unique`,
  `isFiltLimit_filtLimit`, `isFiltCauchy_iff_exists_isFiltLimit`,
  `isFiltCauchy_of_step_mem_filtration`, `sub_filtLimit_mem_filtration`, `isFiltLimit_add`,
  `isFiltLimit_sub`, `isFiltLimit_neg`, `isFiltLimit_smul`, `isFiltLimit_mul`,
  `isFiltLimit_mem_filtrationClosure`, `isFiltLimit_map_of_filtration_le`.
- `TauCeti.WordSeries.filtClosureSubmodule`, `mem_filtClosureSubmodule_iff`,
  `filtClosureSubmodule_idem`, `isFiltLimit_mem_filtClosureSubmodule`, `commutatorSubmodule`,
  `sub_mul_mem_commutatorSubmodule`, `closedCommutatorSubmodule`,
  `closedCommutatorSubmodule_comap_of_filtration_preserving`,
  `map_mem_closedCommutatorSubmodule_of_algHom`.
- `TauCeti.WordSeries.constantCoeff_algHom_eq`, `algHom_mem_filtration`, `algHom_eq_subst`,
  `map_mem_closedCommutatorSubmodule`, `filtrationClosure_comap_of_algEquiv`,
  `pow_filtration_one_eq_filtration`, `TwoSidedIdeal.pow_le_of_filtrationClosure_eq`.
- `TauCeti.WordSeries.truncSeries`, `truncSeries_def`, `coeff_truncSeries`, `ker_truncSeries`,
  `TauCeti.WordSeries.unitriangularAlgEquiv`, `HasUnitriangularDepth`,
  `hasUnitriangularDepth_iff_truncSeries`, `hasUnitriangularDepth_iff_sub_mem_filtration`,
  `isUnitriangular_bijective_of_depth`, `hasUnitriangularDepth_unitriangularAlgEquiv`,
  `hasUnitriangularDepth_comp`, `hasUnitriangularDepth_symm`, `compPrefix`,
  `unitriangularLimitAlgEquiv`, `isFiltLimit_compPrefix`,
  `unitriangularLimitAlgEquiv_mem_filtration_iff`, `chaseLimitEquiv`, `chase_limit_exists`,
  `chase_limit_exists_of_depth`.
- `TauCeti.WordSeries.closedTwoSidedIdeal_range_mul_units`, `quotientFiltrationClosure`,
  `comap_quotientFiltrationClosure`, `quotientAlgEquivOfFiltrationPreserving`.
- `TauCeti.WordSeries.shearUnitriangular_depth_and_action`,
  `TauCeti.WordSeries.chaseLimitEquiv_witness_coeff_zero_one_one`,
  `TauCeti.WordSeries.commutator_mem_and_X_zero_not_mem_closedCommutatorSubmodule`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

/-! ### 1. Filtration Cauchy and limit convergence -/

section FiltrationConvergence

variable {ι R : Type*} [Ring R]

private theorem coeff_sub_eq {w : FreeMonoid ι} (f g : WordSeries ι R) :
    coeff w (f - g) = coeff w f - coeff w g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

private theorem sub_mem_filtration_of_mem_sub {f g : WordSeries ι R} {n : ℕ}
    (h : f - g ∈ filtration n) : g - f ∈ filtration n := by
  simpa only [neg_sub] using neg_mem h

/-- A sequence is filtration-Cauchy if differences eventually enter every `filtration n`. -/
def IsFiltCauchy (a : ℕ → WordSeries ι R) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → a i - a j ∈ filtration n

/-- Definitional unfolding of `IsFiltCauchy`. -/
theorem isFiltCauchy_def (a : ℕ → WordSeries ι R) :
    IsFiltCauchy a = ∀ n, ∃ N, ∀ i j, N ≤ i → N ≤ j → a i - a j ∈ filtration n := by rfl

/-- Characterization of `IsFiltCauchy`. -/
theorem isFiltCauchy_iff (a : ℕ → WordSeries ι R) :
    IsFiltCauchy a ↔ ∀ n, ∃ N, ∀ i j, N ≤ i → N ≤ j → a i - a j ∈ filtration n := by rfl

/-- `f` is a filtration limit of `a` if `a i - f ∈ filtration n` eventually for every `n`. -/
def IsFiltLimit (a : ℕ → WordSeries ι R) (f : WordSeries ι R) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ i : ℕ, N ≤ i → a i - f ∈ filtration n

/-- Definitional unfolding of `IsFiltLimit`. -/
theorem isFiltLimit_def (a : ℕ → WordSeries ι R) (f : WordSeries ι R) :
    IsFiltLimit a f = ∀ n, ∃ N, ∀ i, N ≤ i → a i - f ∈ filtration n := by rfl

/-- Characterization of `IsFiltLimit`. -/
theorem isFiltLimit_iff (a : ℕ → WordSeries ι R) (f : WordSeries ι R) :
    IsFiltLimit a f ↔ ∀ n, ∃ N, ∀ i, N ≤ i → a i - f ∈ filtration n := by rfl

/-- Chosen filtration limit of a sequence of word series when one exists, defaulting to `0`. -/
def filtLimit (a : ℕ → WordSeries ι R) : WordSeries ι R :=
  @dite _ (∃ f, IsFiltLimit a f) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `filtLimit`. -/
theorem filtLimit_def (a : ℕ → WordSeries ι R) :
    filtLimit a = @dite _ (∃ f, IsFiltLimit a f) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Filtration limits are unique. -/
theorem isFiltLimit_unique {a : ℕ → WordSeries ι R} {f g : WordSeries ι R}
    (hf : IsFiltLimit a f) (hg : IsFiltLimit a g) : f = g := by
  refine eq_of_sub_eq_zero (eq_zero_of_mem_filtration fun n ↦ ?_)
  obtain ⟨Nf, hNf⟩ := hf n; obtain ⟨Ng, hNg⟩ := hg n
  rw [show f - g = (a (max Nf Ng) - g) - (a (max Nf Ng) - f) by abel]
  exact sub_mem (hNg _ (le_max_right Nf Ng)) (hNf _ (le_max_left Nf Ng))

/-- If `a` converges to `f` in the filtration topology, then `filtLimit a = f`. -/
theorem isFiltLimit_eq_filtLimit {a : ℕ → WordSeries ι R} {f : WordSeries ι R}
    (hf : IsFiltLimit a f) : filtLimit a = f := by
  classical
  rw [filtLimit_def]; split_ifs with h
  · exact isFiltLimit_unique (Classical.choose_spec h) hf
  · exact absurd ⟨f, hf⟩ h

/-- A sequence is filtration-Cauchy if and only if it admits a filtration limit. -/
theorem isFiltCauchy_iff_exists_isFiltLimit (a : ℕ → WordSeries ι R) :
    IsFiltCauchy a ↔ ∃ f : WordSeries ι R, IsFiltLimit a f := by
  constructor
  · intro ha
    have hstab : ∀ n : ℕ, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
        ∀ w : FreeMonoid ι, w.toList.length < n → coeff w (a j) = coeff w (a k) := fun n ↦ by
      obtain ⟨N, hN⟩ := ha n; refine ⟨N, fun j k hj hk w hw ↦ ?_⟩
      have hmem := (mem_filtration _ _).mp (hN j k hj hk) w hw
      rwa [coeff_sub_eq, sub_eq_zero] at hmem
    let idx : FreeMonoid ι → ℕ := fun w ↦ Classical.choose (hstab (w.toList.length + 1))
    refine ⟨mk fun w ↦ coeff w (a (idx w)), fun n ↦ ?_⟩
    obtain ⟨M, hM⟩ := ha n
    refine ⟨M, fun i hi ↦ (mem_filtration _ _).mpr fun w hw ↦ ?_⟩
    have h1 := (mem_filtration _ _).mp (hM i (max M (idx w)) hi (le_max_left M (idx w))) w hw
    rw [coeff_sub_eq, sub_eq_zero] at h1
    have h2 : coeff w (a (max M (idx w))) = coeff w (a (idx w)) :=
      Classical.choose_spec (hstab (w.toList.length + 1)) _ (idx w)
        (le_max_right M (idx w)) le_rfl w (Nat.lt_succ_self _)
    rw [coeff_sub_eq, h1, h2, coeff_mk, sub_self]
  · rintro ⟨f, hf⟩ n; obtain ⟨N, hN⟩ := hf n
    exact ⟨N, fun i j hi hj ↦ by
      rw [show a i - a j = (a i - f) - (a j - f) by abel]; exact sub_mem (hN i hi) (hN j hj)⟩

/-- Every filtration-Cauchy sequence converges to `filtLimit a`. -/
theorem isFiltLimit_filtLimit {a : ℕ → WordSeries ι R} (ha : IsFiltCauchy a) :
    IsFiltLimit a (filtLimit a) := by
  obtain ⟨f, hf⟩ := (isFiltCauchy_iff_exists_isFiltLimit a).mp ha
  rwa [isFiltLimit_eq_filtLimit hf]

private theorem sub_mem_filtration_of_step {a : ℕ → WordSeries ι R} {d : ℕ}
    (hstep : ∀ i : ℕ, a (i + 1) - a i ∈ filtration (i + d)) {m n : ℕ} (hmn : m ≤ n) :
    a n - a m ∈ filtration (m + d) := by
  induction n, hmn using Nat.le_induction with
  | base => rw [sub_self]; exact (filtration (m + d)).zero_mem
  | succ k _ ih =>
    rw [show a (k + 1) - a m = (a (k + 1) - a k) + (a k - a m) by abel]
    exact (filtration (m + d)).add_mem (filtration_antitone (by omega) (hstep k)) ih

/-- If `a (i + 1) - a i ∈ filtration (i + d)` for all `i`, then `a` is filtration-Cauchy. -/
theorem isFiltCauchy_of_step_mem_filtration_add {a : ℕ → WordSeries ι R} {d : ℕ}
    (hstep : ∀ i : ℕ, a (i + 1) - a i ∈ filtration (i + d)) : IsFiltCauchy a := fun n ↦
  ⟨n, fun i j hi hj ↦ by
    rcases le_total i j with hij | hji
    · exact sub_mem_filtration_of_mem_sub
        (filtration_antitone (by omega) (sub_mem_filtration_of_step hstep hij))
    · exact filtration_antitone (by omega) (sub_mem_filtration_of_step hstep hji)⟩

/-- If `a (i + 1) - a i ∈ filtration (i + 1)` for all `i`, then `a` is filtration-Cauchy. -/
theorem isFiltCauchy_of_step_mem_filtration {a : ℕ → WordSeries ι R}
    (hstep : ∀ i : ℕ, a (i + 1) - a i ∈ filtration (i + 1)) : IsFiltCauchy a :=
  isFiltCauchy_of_step_mem_filtration_add (d := 1) hstep

/-- Error bound against any filtration limit when steps lie in `filtration (i + d)`. -/
theorem sub_isFiltLimit_mem_filtration_of_step {a : ℕ → WordSeries ι R} {f : WordSeries ι R}
    {d : ℕ} (hstep : ∀ i : ℕ, a (i + 1) - a i ∈ filtration (i + d)) (hlim : IsFiltLimit a f)
    (n : ℕ) : a n - f ∈ filtration (n + d) := by
  obtain ⟨N, hN⟩ := hlim (n + d)
  rw [show a n - f = (a (max n N) - f) - (a (max n N) - a n) by abel]
  exact sub_mem (hN _ (le_max_right n N)) (sub_mem_filtration_of_step hstep (le_max_left n N))

/-- Error bound against `filtLimit a` when steps lie in `filtration (i + d)`. -/
theorem sub_filtLimit_mem_filtration_of_step {a : ℕ → WordSeries ι R} {d : ℕ}
    (hstep : ∀ i : ℕ, a (i + 1) - a i ∈ filtration (i + d)) (n : ℕ) :
    a n - filtLimit a ∈ filtration (n + d) :=
  sub_isFiltLimit_mem_filtration_of_step hstep
    (isFiltLimit_filtLimit (isFiltCauchy_of_step_mem_filtration_add hstep)) n

/-- Error bound `a n - filtLimit a ∈ filtration (n + 1)` when steps lie in
`filtration (i + 1)`. -/
theorem sub_filtLimit_mem_filtration {a : ℕ → WordSeries ι R}
    (hstep : ∀ i : ℕ, a (i + 1) - a i ∈ filtration (i + 1)) (n : ℕ) :
    a n - filtLimit a ∈ filtration (n + 1) :=
  sub_filtLimit_mem_filtration_of_step (d := 1) hstep n

/-- Constant sequences converge to their constant value. -/
theorem isFiltLimit_const (f : WordSeries ι R) : IsFiltLimit (fun _ ↦ f) f := fun n ↦
  ⟨0, fun _ _ ↦ by rw [sub_self]; exact (filtration n).zero_mem⟩

/-- Filtration limits respect addition. -/
theorem isFiltLimit_add {a b : ℕ → WordSeries ι R} {f g : WordSeries ι R}
    (ha : IsFiltLimit a f) (hb : IsFiltLimit b g) :
    IsFiltLimit (fun i ↦ a i + b i) (f + g) := fun n ↦ by
  obtain ⟨Na, hNa⟩ := ha n; obtain ⟨Nb, hNb⟩ := hb n; refine ⟨max Na Nb, fun i hi ↦ ?_⟩
  rw [show (a i + b i) - (f + g) = (a i - f) + (b i - g) by abel]
  exact (filtration n).add_mem (hNa i (le_trans (le_max_left Na Nb) hi))
    (hNb i (le_trans (le_max_right Na Nb) hi))

/-- Filtration limits respect negation. -/
theorem isFiltLimit_neg {a : ℕ → WordSeries ι R} {f : WordSeries ι R}
    (ha : IsFiltLimit a f) : IsFiltLimit (fun i ↦ -a i) (-f) := fun n ↦ by
  obtain ⟨N, hN⟩ := ha n
  exact ⟨N, fun i hi ↦ by rw [show -a i - -f = -(a i - f) by abel]; exact neg_mem (hN i hi)⟩

/-- Filtration limits respect subtraction. -/
theorem isFiltLimit_sub {a b : ℕ → WordSeries ι R} {f g : WordSeries ι R}
    (ha : IsFiltLimit a f) (hb : IsFiltLimit b g) :
    IsFiltLimit (fun i ↦ a i - b i) (f - g) := by
  simpa only [sub_eq_add_neg] using isFiltLimit_add ha (isFiltLimit_neg hb)

/-- Filtration limits respect scalar multiplication by any semiring acting on `R`. -/
theorem isFiltLimit_smul {S : Type*} [Semiring S] [Module S R] (c : S)
    {a : ℕ → WordSeries ι R} {f : WordSeries ι R} (ha : IsFiltLimit a f) :
    IsFiltLimit (fun i ↦ c • a i) (c • f) := fun n ↦ by
  obtain ⟨N, hN⟩ := ha n; refine ⟨N, fun i hi ↦ (mem_filtration _ _).mpr fun w hw ↦ ?_⟩
  have hmem := (mem_filtration _ _).mp (hN i hi) w hw
  rw [coeff_sub_eq, coeff_smul, coeff_smul, ← smul_sub, ← coeff_sub_eq, hmem, smul_zero]

/-- Filtration limits respect multiplication via two-sidedness of the degree filtration. -/
theorem isFiltLimit_mul {a b : ℕ → WordSeries ι R} {f g : WordSeries ι R}
    (ha : IsFiltLimit a f) (hb : IsFiltLimit b g) :
    IsFiltLimit (fun i ↦ a i * b i) (f * g) := fun n ↦ by
  obtain ⟨Na, hNa⟩ := ha n; obtain ⟨Nb, hNb⟩ := hb n; refine ⟨max Na Nb, fun i hi ↦ ?_⟩
  rw [show a i * b i - f * g = (a i - f) * b i + f * (b i - g) by rw [sub_mul, mul_sub]; abel]
  exact (filtration n).add_mem
    ((filtration n).mul_mem_right (b i) (hNa i (le_trans (le_max_left Na Nb) hi)))
    ((filtration n).mul_mem_left f (hNb i (le_trans (le_max_right Na Nb) hi)))

/-- A filtration limit of elements of a two-sided ideal `I` lies in `filtrationClosure I`. -/
theorem isFiltLimit_mem_filtrationClosure {a : ℕ → WordSeries ι R} {f : WordSeries ι R}
    {I : TwoSidedIdeal (WordSeries ι R)} (hlim : IsFiltLimit a f) (ha : ∀ i, a i ∈ I) :
    f ∈ filtrationClosure I := by
  rw [mem_filtrationClosure_iff]; intro n; obtain ⟨N, hN⟩ := hlim n
  exact ⟨a N, ha N, sub_mem_filtration_of_mem_sub (hN N le_rfl)⟩

/-- Any ring homomorphism preserving every `filtration n` preserves filtration limits. -/
theorem isFiltLimit_map_of_filtration_le {κ S : Type*} [Ring S]
    (ψ : WordSeries ι R →+* WordSeries κ S)
    (hψ : ∀ n g, g ∈ filtration n → ψ g ∈ filtration n)
    {a : ℕ → WordSeries ι R} {f : WordSeries ι R} (hlim : IsFiltLimit a f) :
    IsFiltLimit (fun i ↦ ψ (a i)) (ψ f) := fun n ↦ by
  obtain ⟨N, hN⟩ := hlim n
  exact ⟨N, fun i hi ↦ by rw [← map_sub]; exact hψ n (a i - f) (hN i hi)⟩

end FiltrationConvergence

/-! ### 2. Additive submodule closures and closed commutator submodule -/

section SubmoduleClosures

variable {ι R : Type*} [CommRing R]

/-- The degree-filtration closure `⋂_{n ≥ 0} (S + F_n)` of an `R`-submodule
`S ≤ WordSeries ι R`. -/
def filtClosureSubmodule (S : Submodule R (WordSeries ι R)) : Submodule R (WordSeries ι R) :=
  ⨅ n : ℕ, S ⊔ (filtration (ι := ι) (R := R) n).restrictScalars R

/-- Definitional unfolding of `filtClosureSubmodule`. -/
theorem filtClosureSubmodule_def (S : Submodule R (WordSeries ι R)) :
    filtClosureSubmodule S =
      ⨅ n : ℕ, S ⊔ (filtration (ι := ι) (R := R) n).restrictScalars R := by rfl

/-- Membership characterization for `filtClosureSubmodule S`. -/
theorem mem_filtClosureSubmodule_iff (S : Submodule R (WordSeries ι R)) (f : WordSeries ι R) :
    f ∈ filtClosureSubmodule S ↔ ∀ n : ℕ, ∃ g ∈ S, f - g ∈ filtration n := by
  rw [filtClosureSubmodule_def, Submodule.mem_iInf]
  refine forall_congr' fun n ↦ ?_; rw [Submodule.mem_sup]
  refine ⟨fun ⟨g, hg, h, hh, heq⟩ ↦ ⟨g, hg, ?_⟩, fun ⟨g, hg, hfg⟩ ↦
    ⟨g, hg, f - g, (Submodule.restrictScalars_mem R _ _).mpr hfg, add_sub_cancel g f⟩⟩
  rw [← heq, add_sub_cancel_left]; exact (Submodule.restrictScalars_mem R _ _).mp hh

/-- Every submodule is contained in its filtration closure. -/
theorem le_filtClosureSubmodule (S : Submodule R (WordSeries ι R)) : S ≤ filtClosureSubmodule S :=
  le_iInf fun _ ↦ le_sup_left

/-- `filtClosureSubmodule` is monotone. -/
theorem filtClosureSubmodule_mono {S T : Submodule R (WordSeries ι R)} (h : S ≤ T) :
    filtClosureSubmodule S ≤ filtClosureSubmodule T := iInf_mono fun _ ↦ sup_le_sup_right h _

/-- `filtClosureSubmodule` is idempotent. -/
@[simp] theorem filtClosureSubmodule_idem (S : Submodule R (WordSeries ι R)) :
    filtClosureSubmodule (filtClosureSubmodule S) = filtClosureSubmodule S := by
  refine le_antisymm (fun f hf ↦ ?_) (le_filtClosureSubmodule _)
  rw [mem_filtClosureSubmodule_iff] at hf ⊢; intro n
  obtain ⟨g, hg, hfg⟩ := hf n; obtain ⟨h, hh, hgh⟩ := (mem_filtClosureSubmodule_iff S g).mp hg n
  exact ⟨h, hh, by
    rw [show f - h = (f - g) + (g - h) by abel]; exact (filtration n).add_mem hfg hgh⟩

/-- Any filtration limit of a sequence in an `R`-submodule `S` belongs to
`filtClosureSubmodule S`. -/
theorem isFiltLimit_mem_filtClosureSubmodule {S : Submodule R (WordSeries ι R)}
    {a : ℕ → WordSeries ι R} {f : WordSeries ι R} (hlim : IsFiltLimit a f)
    (ha : ∀ i, a i ∈ S) : f ∈ filtClosureSubmodule S := by
  rw [mem_filtClosureSubmodule_iff]; intro n; obtain ⟨N, hN⟩ := hlim n
  exact ⟨a N, ha N, sub_mem_filtration_of_mem_sub (hN N le_rfl)⟩

/-- The `R`-submodule of `WordSeries ι R` spanned by all additive commutators `a * b - b * a`. -/
def commutatorSubmodule : Submodule R (WordSeries ι R) :=
  Submodule.span R {c | ∃ a b : WordSeries ι R, c = a * b - b * a}

/-- Definitional unfolding of `commutatorSubmodule`. -/
theorem commutatorSubmodule_def :
    (commutatorSubmodule : Submodule R (WordSeries ι R)) =
      Submodule.span R {c | ∃ a b : WordSeries ι R, c = a * b - b * a} := by rfl

/-- Every additive commutator `a * b - b * a` belongs to `commutatorSubmodule`. -/
theorem sub_mul_mem_commutatorSubmodule (a b : WordSeries ι R) :
    a * b - b * a ∈ (commutatorSubmodule : Submodule R (WordSeries ι R)) :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- The filtration closure of `commutatorSubmodule` in `WordSeries ι R`. -/
def closedCommutatorSubmodule : Submodule R (WordSeries ι R) :=
  filtClosureSubmodule commutatorSubmodule

/-- Definitional unfolding of `closedCommutatorSubmodule`. -/
theorem closedCommutatorSubmodule_def :
    (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) =
      filtClosureSubmodule commutatorSubmodule := by rfl

/-- Membership characterization for `closedCommutatorSubmodule`. -/
theorem mem_closedCommutatorSubmodule_iff (f : WordSeries ι R) :
    f ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) ↔
      ∀ n : ℕ, ∃ g ∈ (commutatorSubmodule : Submodule R (WordSeries ι R)),
        f - g ∈ filtration n := mem_filtClosureSubmodule_iff commutatorSubmodule f

/-- `closedCommutatorSubmodule` is fixed by `filtClosureSubmodule`. -/
@[simp] theorem filtClosureSubmodule_closedCommutatorSubmodule :
    filtClosureSubmodule (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) =
      closedCommutatorSubmodule := filtClosureSubmodule_idem _

/-- `commutatorSubmodule` is contained in `closedCommutatorSubmodule`. -/
theorem commutatorSubmodule_le_closedCommutatorSubmodule :
    (commutatorSubmodule : Submodule R (WordSeries ι R)) ≤ closedCommutatorSubmodule :=
  le_filtClosureSubmodule _

/-- Every additive commutator `a * b - b * a` belongs to `closedCommutatorSubmodule`. -/
theorem sub_mul_mem_closedCommutatorSubmodule (a b : WordSeries ι R) :
    a * b - b * a ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) :=
  commutatorSubmodule_le_closedCommutatorSubmodule (sub_mul_mem_commutatorSubmodule a b)

private theorem map_mem_commutatorSubmodule_of_algHom {κ : Type*}
    (φ : WordSeries ι R →ₐ[R] WordSeries κ R) {f : WordSeries ι R}
    (hf : f ∈ (commutatorSubmodule : Submodule R (WordSeries ι R))) :
    φ f ∈ (commutatorSubmodule : Submodule R (WordSeries κ R)) := by
  have hle : (commutatorSubmodule : Submodule R (WordSeries ι R)) ≤
      (commutatorSubmodule : Submodule R (WordSeries κ R)).comap φ.toLinearMap := by
    rw [commutatorSubmodule_def, Submodule.span_le]; rintro _ ⟨a, b, rfl⟩
    change φ (a * b - b * a) ∈ (commutatorSubmodule : Submodule R (WordSeries κ R))
    rw [map_sub, map_mul, map_mul]; exact sub_mul_mem_commutatorSubmodule (φ a) (φ b)
  exact hle hf

/-- Any `R`-algebra homomorphism preserving every `filtration n` maps
`closedCommutatorSubmodule` into `closedCommutatorSubmodule`. -/
theorem map_mem_closedCommutatorSubmodule_of_algHom {κ : Type*}
    (φ : WordSeries ι R →ₐ[R] WordSeries κ R)
    (hφ : ∀ n g, g ∈ filtration n → φ g ∈ filtration n)
    {f : WordSeries ι R} (hf : f ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R))) :
    φ f ∈ (closedCommutatorSubmodule : Submodule R (WordSeries κ R)) := by
  rw [mem_closedCommutatorSubmodule_iff] at hf ⊢; intro n
  obtain ⟨g, hg, hfg⟩ := hf n
  exact ⟨φ g, map_mem_commutatorSubmodule_of_algHom φ hg, by rw [← map_sub]; exact hφ n _ hfg⟩

/-- Any filtration-preserving `R`-algebra equivalence pulls back `closedCommutatorSubmodule` to
`closedCommutatorSubmodule`. -/
theorem closedCommutatorSubmodule_comap_of_filtration_preserving {κ : Type*}
    (e : WordSeries ι R ≃ₐ[R] WordSeries κ R)
    (he : ∀ n g, g ∈ filtration n → e g ∈ filtration n)
    (hesymm : ∀ n g, g ∈ filtration n → e.symm g ∈ filtration n) :
    (closedCommutatorSubmodule : Submodule R (WordSeries κ R)).comap e.toLinearMap =
      closedCommutatorSubmodule := by
  ext f; rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply]
  refine ⟨fun hf ↦ ?_, fun hf ↦ map_mem_closedCommutatorSubmodule_of_algHom e.toAlgHom he hf⟩
  simpa using map_mem_closedCommutatorSubmodule_of_algHom e.symm.toAlgHom hesymm hf

end SubmoduleClosures

/-! ### 3. Automatic continuity, filtration powers, and closed-ideal Nakayama lemma -/

section AutomaticContinuity

variable {ι κ : Type*}

/-- Every `K`-algebra homomorphism between word-series algebras over a field `K` preserves
constant coefficients. -/
theorem constantCoeff_algHom_eq {K : Type*} [Field K]
    (φ : WordSeries ι K →ₐ[K] WordSeries κ K) (f : WordSeries ι K) :
    constantCoeff (φ f) = constantCoeff f := by
  let g := f - C (constantCoeff f)
  have hg0 : constantCoeff g = 0 := by simp [g]
  have h0 : constantCoeff (φ g) = 0 := by
    by_contra hne
    have hunit : IsUnit (φ (g - C (constantCoeff (φ g)))) :=
      (by rw [isUnit_iff_isUnit_constantCoeff, map_sub, hg0, constantCoeff_C, zero_sub]
          exact (neg_ne_zero.mpr hne).isUnit :
            IsUnit (g - C (constantCoeff (φ g)))).map φ.toRingHom
    rw [map_sub, ← algebraMap_eq_C, φ.commutes, algebraMap_eq_C, isUnit_iff_isUnit_constantCoeff,
      map_sub, constantCoeff_C, sub_self] at hunit
    exact not_isUnit_zero hunit
  conv_lhs =>
    rw [show f = g + C (constantCoeff f) by simp [g], map_add, ← algebraMap_eq_C, φ.commutes,
      algebraMap_eq_C]
  rw [map_add, h0, constantCoeff_C, zero_add]

/-- Over a finite alphabet and any commutative ring, an `R`-algebra homomorphism sending every
generator `X i` into `filtration 1` preserves every `filtration n`. -/
theorem algHom_mem_filtration_of_constantCoeff_X_eq_zero {R : Type*} [Finite ι] [CommRing R]
    (φ : WordSeries ι R →ₐ[R] WordSeries κ R) (hX : ∀ i, constantCoeff (φ (X i)) = 0)
    {n : ℕ} {f : WordSeries ι R} (hf : f ∈ filtration n) : φ f ∈ filtration n := by
  cases nonempty_fintype ι
  rw [eq_sum_wordsOfLength_mul_tail hf, map_sum]
  refine sum_mem fun u hu ↦ ?_
  rw [map_mul, map_monomial_one_eq_lift]
  exact (filtration n).mul_mem_right _
    (by rw [← mem_wordsOfLength.mp hu]; exact lift_mem_filtration hX u)

/-- Over a finite alphabet and a field `K`, every `K`-algebra homomorphism between word-series
algebras automatically preserves every `filtration n`. -/
theorem algHom_mem_filtration {K : Type*} [Finite ι] [Field K]
    (φ : WordSeries ι K →ₐ[K] WordSeries κ K) {n : ℕ} {f : WordSeries ι K}
    (hf : f ∈ filtration n) : φ f ∈ filtration n :=
  algHom_mem_filtration_of_constantCoeff_X_eq_zero φ
    (fun i ↦ by rw [constantCoeff_algHom_eq, constantCoeff_X]) hf

/-- Over a finite alphabet and any commutative ring, an `R`-algebra homomorphism sending every
generator `X i` into `filtration 1` equals substitution by `fun i ↦ φ (X i)`. -/
theorem algHom_eq_subst_of_constantCoeff_X_eq_zero {R : Type*} [Fintype ι] [CommRing R]
    (φ : WordSeries ι R →ₐ[R] WordSeries κ R) (hX : ∀ i, constantCoeff (φ (X i)) = 0)
    (f : WordSeries ι R) : φ f = subst f (fun i ↦ φ (X i)) := by
  refine eq_of_sub_eq_zero (eq_zero_of_mem_filtration fun N ↦ ?_)
  let P : WordSeries ι R := ∑ u ∈ wordsOfLengthLt N, coeff u f • monomial u (1 : R)
  have hr : f - P ∈ filtration N := sub_truncSum_mem_filtration N f
  have h1 := algHom_mem_filtration_of_constantCoeff_X_eq_zero φ hX hr
  have h2 : subst (f - P) (fun i ↦ φ (X i)) ∈ filtration N := subst_mem_filtration _ hr
  have hP : φ P = subst P (fun i ↦ φ (X i)) := by
    rw [← substAlgHom_apply _ hX]
    simp only [P, map_sum, map_smul, map_monomial_one_eq_lift, substAlgHom_apply, subst_X hX]
  have hsub : subst (f - P) (fun i ↦ φ (X i)) =
      subst f (fun i ↦ φ (X i)) - subst P (fun i ↦ φ (X i)) := by
    rw [← substAlgHom_apply _ hX, map_sub, substAlgHom_apply, substAlgHom_apply]
  rw [show φ f - subst f (fun i ↦ φ (X i)) = φ (f - P) - subst (f - P) (fun i ↦ φ (X i)) by
    rw [map_sub, hsub, hP]; abel]
  exact sub_mem h1 h2

/-- Over a finite alphabet and a field `K`, every `K`-algebra homomorphism between word-series
algebras is given by formal substitution at `fun i ↦ φ (X i)`. -/
theorem algHom_eq_subst {K : Type*} [Fintype ι] [Field K]
    (φ : WordSeries ι K →ₐ[K] WordSeries κ K) (f : WordSeries ι K) :
    φ f = subst f (fun i ↦ φ (X i)) :=
  algHom_eq_subst_of_constantCoeff_X_eq_zero φ
    (fun i ↦ by rw [constantCoeff_algHom_eq, constantCoeff_X]) f

/-- Over a finite alphabet and a field `K`, every `K`-algebra homomorphism preserves
`closedCommutatorSubmodule`. -/
theorem map_mem_closedCommutatorSubmodule {K : Type*} [Finite ι] [Field K]
    (φ : WordSeries ι K →ₐ[K] WordSeries κ K) {f : WordSeries ι K}
    (hf : f ∈ (closedCommutatorSubmodule : Submodule K (WordSeries ι K))) :
    φ f ∈ (closedCommutatorSubmodule : Submodule K (WordSeries κ K)) :=
  map_mem_closedCommutatorSubmodule_of_algHom φ (fun _ _ h ↦ algHom_mem_filtration φ h) hf

/-- Over a finite alphabet and a field `K`, any `K`-algebra automorphism commutes with
`filtrationClosure` under pullback. -/
theorem filtrationClosure_comap_of_algEquiv {K : Type*} [Finite ι] [Field K]
    (e : WordSeries ι K ≃ₐ[K] WordSeries ι K) (I : TwoSidedIdeal (WordSeries ι K)) :
    (filtrationClosure I).comap e.toRingHom = filtrationClosure (I.comap e.toRingHom) :=
  filtrationClosure_comap_of_filtration_preserving e.toRingEquiv
    (fun _ _ h ↦ algHom_mem_filtration e.toAlgHom h)
    (fun _ _ h ↦ algHom_mem_filtration e.symm.toAlgHom h) I

private theorem monomial_ofList_mem_filtration {R : Type*} [Semiring R] {l : List ι} {m : ℕ}
    (hl : l.length = m) : monomial (FreeMonoid.ofList l) (1 : R) ∈ filtration m := by
  rw [mem_filtration]; intro w hw
  have hne : w ≠ FreeMonoid.ofList l := fun h ↦ by
    rw [h, FreeMonoid.toList_ofList, hl] at hw; exact lt_irrefl _ hw
  classical simp [coeff_monomial, hne]

private theorem monomial_split_mem_filtration {R : Type*} [Semiring R]
    (u : FreeMonoid ι) {m k : ℕ} (hu : u.toList.length = m + k) (f : WordSeries ι R) :
    monomial (FreeMonoid.ofList (u.toList.take m)) (1 : R) ∈ filtration m ∧
      monomial (FreeMonoid.ofList (u.toList.drop m)) (1 : R) * mk (fun v ↦ coeff (u * v) f) ∈
        filtration k :=
  ⟨monomial_ofList_mem_filtration (by simp [hu]), by
    simpa only [add_zero] using mul_mem_filtration
      (monomial_ofList_mem_filtration (l := u.toList.drop m) (by simp [hu]))
      (show mk (fun v ↦ coeff (u * v) f) ∈ filtration 0 by simp)⟩

/-- Over a finite alphabet and any semiring, `(filtration 1) ^ n = filtration n`. -/
theorem pow_filtration_one_eq_filtration {R : Type*} [Finite ι] [Semiring R] (n : ℕ) :
    (filtration (ι := ι) (R := R) 1) ^ n = filtration n := by
  cases nonempty_fintype ι; induction n with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, filtration_zero]
  | succ n ih =>
    rw [Submodule.pow_succ, ih]
    refine le_antisymm (Ideal.mul_le.mpr fun _ ha _ hb ↦ mul_mem_filtration ha hb) fun f hf ↦ ?_
    rw [eq_sum_wordsOfLength_mul_tail hf]; refine sum_mem fun u hu ↦ ?_
    obtain ⟨hm1, hm2⟩ := monomial_split_mem_filtration u (mem_wordsOfLength.mp hu) f
    have hmon : monomial u (1 : R) = monomial (FreeMonoid.ofList (u.toList.take n)) (1 : R) *
        monomial (FreeMonoid.ofList (u.toList.drop n)) (1 : R) := by
      conv_lhs => rw [(FreeMonoid.ext (by simp) :
        u = FreeMonoid.ofList (u.toList.take n) * FreeMonoid.ofList (u.toList.drop n))]
      rw [monomial_mul_monomial, one_mul]
    rw [hmon, mul_assoc]; exact Ideal.mul_mem_mul hm1 hm2

end AutomaticContinuity

end TauCeti.WordSeries

namespace TwoSidedIdeal

open TauCeti TauCeti.WordSeries

/-- **Closed-ideal Nakayama lemma**: over a finite alphabet, if a filtration-closed two-sided
ideal `I` satisfies `filtrationTwoSided n ≤ filtrationTwoSided (n + 1) ⊔ I`, then
`filtrationTwoSided n ≤ I`. -/
theorem pow_le_of_filtrationClosure_eq {ι R : Type*} [Finite ι] [Ring R]
    {I : TwoSidedIdeal (WordSeries ι R)} (hI : filtrationClosure I = I) {n : ℕ}
    (hn : filtrationTwoSided n ≤ filtrationTwoSided (n + 1) ⊔ I) :
    filtrationTwoSided n ≤ I := by
  cases nonempty_fintype ι
  have hstep : ∀ k : ℕ, filtrationTwoSided (n + k) ≤ filtrationTwoSided (n + k + 1) ⊔ I := by
    intro k; cases k with
    | zero => simpa using hn
    | succ k =>
      intro f hf; rw [mem_filtrationTwoSided] at hf; rw [eq_sum_wordsOfLength_mul_tail hf]
      refine sum_mem fun u hu ↦ ?_
      obtain ⟨hu₁_filt, htail⟩ := monomial_split_mem_filtration u (mem_wordsOfLength.mp hu) f
      let u₁ := FreeMonoid.ofList (u.toList.take n)
      let u₂ := FreeMonoid.ofList (u.toList.drop n)
      have hmon : monomial u (1 : R) = monomial u₁ (1 : R) * monomial u₂ (1 : R) := by
        conv_lhs => rw [(FreeMonoid.ext (by simp [u₁, u₂]) : u = u₁ * u₂)]
        rw [monomial_mul_monomial, one_mul]
      obtain ⟨z, hz, y, hy, hzy⟩ :=
        TwoSidedIdeal.mem_sup.mp (hn ((mem_filtrationTwoSided _ _).mpr hu₁_filt))
      rw [hmon, mul_assoc, ← hzy, add_mul]
      refine (filtrationTwoSided (n + (k + 1) + 1) ⊔ I).add_mem (TwoSidedIdeal.mem_sup_left ?_)
        (TwoSidedIdeal.mem_sup_right (I.mul_mem_right _ _ hy))
      rw [mem_filtrationTwoSided] at hz ⊢
      simpa only [show n + 1 + (k + 1) = n + (k + 1) + 1 by omega] using
        mul_mem_filtration hz htail
  have hshift : ∀ k : ℕ, filtrationTwoSided n ≤ filtrationTwoSided (n + k) ⊔ I := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact ih.trans (sup_le ((hstep k).trans
        (sup_le (by rw [← add_assoc]; exact le_sup_left) le_sup_right)) le_sup_right)
  have hclosure : filtrationTwoSided n ≤ filtrationClosure I := by
    rw [filtrationClosure_def, le_iInf_iff]; intro m
    by_cases hm : m ≤ n
    · exact (filtrationTwoSided_antitone hm).trans le_sup_right
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
      exact (hshift k).trans (by rw [sup_comm])
  rwa [hI] at hclosure

end TwoSidedIdeal

namespace TauCeti.WordSeries

/-! ### 4. Unitriangular automorphisms, depth, and projective limits -/

section UnitriangularAutomorphisms

variable {ι R : Type*}

private theorem constantCoeff_X_add_of_mem_filtration_two [CommRing R] {g : ι → WordSeries ι R}
    (hg : ∀ i, g i ∈ filtration 2) (i : ι) : constantCoeff (X i + g i) = 0 := by
  have hg0 : constantCoeff (g i) = 0 := by
    rw [constantCoeff_apply]; exact (mem_filtration _ _).mp (hg i) 1 (by simp)
  simp [hg0]

section BasicUnitriangular

variable [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem isUnit_linearPart_X_add {g : ι → WordSeries ι R}
    (hg : ∀ i, g i ∈ filtration 2) : IsUnit (linearPart (fun i ↦ X i + g i)) := by
  have h1 : linearPart (fun i ↦ X i + g i) = 1 := by
    ext i j
    rw [linearPart_apply, coeff_add, (mem_filtration _ _).mp (hg i) (FreeMonoid.of j) (by simp),
      add_zero, ← linearPart_apply, linearPart_X]
  rw [h1]; exact isUnit_one

variable (g : ι → WordSeries ι R) (hg : ∀ i, g i ∈ filtration 2)

/-- The unitriangular `R`-algebra automorphism of `WordSeries ι R` sending `X i ↦ X i + g i`
for a family `g : ι → WordSeries ι R` with `g i ∈ filtration 2`. -/
def unitriangularAlgEquiv : WordSeries ι R ≃ₐ[R] WordSeries ι R :=
  formalSubstAlgEquiv (fun i ↦ X i + g i)
    (constantCoeff_X_add_of_mem_filtration_two hg) (isUnit_linearPart_X_add hg)

/-- Applying `unitriangularAlgEquiv g hg` evaluates formal substitution at `fun i ↦ X i + g i`. -/
@[simp] theorem unitriangularAlgEquiv_apply (f : WordSeries ι R) :
    unitriangularAlgEquiv g hg f = subst f (fun i ↦ X i + g i) :=
  formalSubstAlgEquiv_apply _ _ _ f

/-- Applying `(unitriangularAlgEquiv g hg).symm` evaluates substitution by `formalInv`. -/
@[simp] theorem unitriangularAlgEquiv_symm_apply (f : WordSeries ι R) :
    (unitriangularAlgEquiv g hg).symm f = subst f (formalInv (fun i ↦ X i + g i)) :=
  formalSubstAlgEquiv_symm_apply _ _ _ f

/-- Action of `unitriangularAlgEquiv g hg` on generators `X i`. -/
theorem unitriangularAlgEquiv_X (i : ι) : unitriangularAlgEquiv g hg (X i) = X i + g i := by
  rw [unitriangularAlgEquiv_apply, subst_X (constantCoeff_X_add_of_mem_filtration_two hg)]

/-- Every `unitriangularAlgEquiv` preserves every degree filtration ideal `filtration m`. -/
theorem unitriangularAlgEquiv_mem_filtration {m : ℕ} {f : WordSeries ι R}
    (hf : f ∈ filtration m) : unitriangularAlgEquiv g hg f ∈ filtration m := by
  rw [unitriangularAlgEquiv_apply]; exact subst_mem_filtration _ hf

/-- The inverse of `unitriangularAlgEquiv` preserves every `filtration m`. -/
theorem unitriangularAlgEquiv_symm_mem_filtration {m : ℕ} {f : WordSeries ι R}
    (hf : f ∈ filtration m) : (unitriangularAlgEquiv g hg).symm f ∈ filtration m := by
  rw [unitriangularAlgEquiv_symm_apply]; exact subst_mem_filtration _ hf

/-- If `∀ i, g i ∈ filtration m`, then `unitriangularAlgEquiv g hg f - f ∈ filtration m`. -/
theorem unitriangularAlgEquiv_sub_mem_filtration_of_mem {m : ℕ} (hm : ∀ i, g i ∈ filtration m)
    (f : WordSeries ι R) : unitriangularAlgEquiv g hg f - f ∈ filtration m := by
  rw [mem_filtration]; intro w hw; rw [coeff_sub_eq, unitriangularAlgEquiv_apply]
  have hcongr : ∀ i v, v.toList.length < m → coeff v (X i + g i) = coeff v (X i) := fun i v hv ↦
    by rw [coeff_add, (mem_filtration _ _).mp (hm i) v hv, add_zero]
  rw [coeff_subst_congr_right f hcongr hw, subst_X_self, sub_self]

/-- `unitriangularAlgEquiv g hg f - f ∈ filtration 2` for every `f`. -/
theorem unitriangularAlgEquiv_sub_mem_filtration (f : WordSeries ι R) :
    unitriangularAlgEquiv g hg f - f ∈ filtration 2 :=
  unitriangularAlgEquiv_sub_mem_filtration_of_mem g hg hg f

/-- If `∀ i, g i ∈ filtration m`, then
`(unitriangularAlgEquiv g hg).symm f - f ∈ filtration m`. -/
theorem unitriangularAlgEquiv_symm_sub_mem_filtration_of_mem {m : ℕ}
    (hm : ∀ i, g i ∈ filtration m) (f : WordSeries ι R) :
    (unitriangularAlgEquiv g hg).symm f - f ∈ filtration m := by
  have hsub := unitriangularAlgEquiv_sub_mem_filtration_of_mem g hg hm
    ((unitriangularAlgEquiv g hg).symm f)
  rw [AlgEquiv.apply_symm_apply] at hsub; exact sub_mem_filtration_of_mem_sub hsub

/-- `(unitriangularAlgEquiv g hg).symm f - f ∈ filtration 2` for every `f`. -/
theorem unitriangularAlgEquiv_symm_sub_mem_filtration (f : WordSeries ι R) :
    (unitriangularAlgEquiv g hg).symm f - f ∈ filtration 2 :=
  unitriangularAlgEquiv_symm_sub_mem_filtration_of_mem g hg hg f

end BasicUnitriangular

section Truncation
/-- Degree-`< n` coefficient truncation linear map `τ_n : WordSeries ι R →ₗ[R] WordSeries ι R`. -/
def truncSeries (R ι : Type*) [CommSemiring R] (n : ℕ) : WordSeries ι R →ₗ[R] WordSeries ι R where
  toFun f := mk fun w ↦ if w.toList.length < n then coeff w f else 0
  map_add' _ _ := by ext w; simp only [coeff_mk, coeff_add]; split_ifs <;> simp
  map_smul' _ _ := by
    ext w; simp only [RingHom.id_apply, coeff_mk, coeff_smul, smul_eq_mul]; split_ifs <;> simp

/-- Definitional unfolding of `truncSeries`. -/
theorem truncSeries_def (R ι : Type*) [CommSemiring R] (n : ℕ) (f : WordSeries ι R) :
    truncSeries R ι n f = mk fun w ↦ if w.toList.length < n then coeff w f else 0 := by rfl

/-- Coefficient formula for `truncSeries`. -/
@[simp] theorem coeff_truncSeries {R ι : Type*} [CommSemiring R] (n : ℕ) (w : FreeMonoid ι)
    (f : WordSeries ι R) :
    coeff w (truncSeries R ι n f) = if w.toList.length < n then coeff w f else 0 := by
  rw [truncSeries_def, coeff_mk]

/-- The kernel of `truncSeries R ι n` is the degree filtration `filtration n`. -/
theorem ker_truncSeries (R ι : Type*) [CommSemiring R] (n : ℕ) :
    LinearMap.ker (truncSeries R ι n) = (filtration (ι := ι) (R := R) n).restrictScalars R := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_filtration]
  refine ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (coeff w) h; simpa [hw] using hc
  · ext w; rw [coeff_truncSeries, coeff_zero]; split_ifs with hw
    · exact h w hw
    · rfl
end Truncation

section Depth

variable [CommRing R]

/-- An `R`-algebra endomorphism `φ` of `WordSeries ι R` has unitriangular depth `e ≥ 1` if
`φ (X i) - X i ∈ filtration (e + 1)` for every generator `i`. -/
def HasUnitriangularDepth (φ : WordSeries ι R →ₐ[R] WordSeries ι R) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ i : ι, φ (X i) - X i ∈ filtration (e + 1)

/-- Definitional unfolding of `HasUnitriangularDepth`. -/
theorem hasUnitriangularDepth_def (φ : WordSeries ι R →ₐ[R] WordSeries ι R) (e : ℕ) :
    HasUnitriangularDepth φ e = (1 ≤ e ∧ ∀ i : ι, φ (X i) - X i ∈ filtration (e + 1)) := by rfl

/-- Characterization of `HasUnitriangularDepth`. -/
theorem hasUnitriangularDepth_iff (φ : WordSeries ι R →ₐ[R] WordSeries ι R) (e : ℕ) :
    HasUnitriangularDepth φ e ↔ 1 ≤ e ∧ ∀ i : ι, φ (X i) - X i ∈ filtration (e + 1) := by rfl

private theorem constantCoeff_X_eq_zero_of_hasUnitriangularDepth
    {φ : WordSeries ι R →ₐ[R] WordSeries ι R} {e : ℕ} (hφ : HasUnitriangularDepth φ e)
    (i : ι) : constantCoeff (φ (X i)) = 0 := by
  have h0 : constantCoeff (φ (X i) - X i) = 0 := by
    rw [constantCoeff_apply]
    exact (mem_filtration _ _).mp
      (filtration_antitone (by omega : 1 ≤ e + 1) (hφ.2 i)) 1 (by simp)
  simpa using h0

/-- Over a finite alphabet and any commutative ring, an endomorphism of unitriangular depth `e`
moves every series by an element of `filtration (e + 1)`. -/
theorem hasUnitriangularDepth_sub_mem_filtration_of_finite [Finite ι]
    {φ : WordSeries ι R →ₐ[R] WordSeries ι R} {e : ℕ} (hφ : HasUnitriangularDepth φ e)
    (f : WordSeries ι R) : φ f - f ∈ filtration (e + 1) := by
  cases nonempty_fintype ι
  rw [algHom_eq_subst_of_constantCoeff_X_eq_zero φ
    (constantCoeff_X_eq_zero_of_hasUnitriangularDepth hφ) f, mem_filtration]
  intro w hw
  have hcongr : ∀ i v, v.toList.length < e + 1 → coeff v (φ (X i)) = coeff v (X i) :=
    fun i v hv ↦ by
      have hmem := (mem_filtration _ _).mp (hφ.2 i) v hv; rwa [coeff_sub_eq, sub_eq_zero] at hmem
  rw [coeff_sub_eq, coeff_subst_congr_right f hcongr hw, subst_X_self, sub_self]

/-- Over a finite alphabet and any commutative ring, `HasUnitriangularDepth φ e` holds iff
`1 ≤ e` and `φ` acts as the identity modulo `truncSeries R ι (e + 1)`. -/
theorem hasUnitriangularDepth_iff_truncSeries [Finite ι]
    (φ : WordSeries ι R →ₐ[R] WordSeries ι R) (e : ℕ) :
    HasUnitriangularDepth φ e ↔
      1 ≤ e ∧ ∀ f, truncSeries R ι (e + 1) (φ f) = truncSeries R ι (e + 1) f := by
  have hiff : ∀ g : WordSeries ι R,
      truncSeries R ι (e + 1) (φ g) = truncSeries R ι (e + 1) g ↔
        φ g - g ∈ filtration (e + 1) := fun g ↦ by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_truncSeries,
      Submodule.restrictScalars_mem]
  exact ⟨fun hφ ↦ ⟨hφ.1, fun f ↦ (hiff f).mpr
      (hasUnitriangularDepth_sub_mem_filtration_of_finite hφ f)⟩,
    fun ⟨he, htr⟩ ↦ ⟨he, fun i ↦ (hiff (X i)).mp (htr (X i))⟩⟩

/-- Over a finite alphabet and any commutative ring, `HasUnitriangularDepth φ e` holds iff
`1 ≤ e` and `φ f - f ∈ filtration (e + 1)` for every `f`. -/
theorem hasUnitriangularDepth_iff_sub_mem_filtration [Finite ι]
    (φ : WordSeries ι R →ₐ[R] WordSeries ι R) (e : ℕ) :
    HasUnitriangularDepth φ e ↔ 1 ≤ e ∧ ∀ f, φ f - f ∈ filtration (e + 1) := by
  rw [hasUnitriangularDepth_iff_truncSeries]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_truncSeries,
    Submodule.restrictScalars_mem]

/-- Over a finite alphabet and any commutative ring, every algebra endomorphism of finite
unitriangular depth `e ≥ 1` is an algebra automorphism. -/
theorem isUnitriangular_bijective_of_depth [Finite ι]
    {φ : WordSeries ι R →ₐ[R] WordSeries ι R} {e : ℕ} (hφ : HasUnitriangularDepth φ e) :
    ∃ e' : WordSeries ι R ≃ₐ[R] WordSeries ι R, e'.toAlgHom = φ := by
  classical
  cases nonempty_fintype ι
  have hg : ∀ i, φ (X i) - X i ∈ filtration 2 := fun i ↦
    filtration_antitone (by have := hφ.1; omega : 2 ≤ e + 1) (hφ.2 i)
  refine ⟨unitriangularAlgEquiv (fun i ↦ φ (X i) - X i) hg, AlgHom.ext fun f ↦ ?_⟩
  rw [AlgEquiv.coe_toAlgHom, unitriangularAlgEquiv_apply,
    show (fun i ↦ X i + (φ (X i) - X i)) = fun i ↦ φ (X i) by funext i; abel]
  exact (algHom_eq_subst_of_constantCoeff_X_eq_zero φ
    (constantCoeff_X_eq_zero_of_hasUnitriangularDepth hφ) f).symm

/-- `unitriangularAlgEquiv g hg₂` has unitriangular depth `e` whenever `1 ≤ e` and
`∀ i, g i ∈ filtration (e + 1)`. -/
theorem hasUnitriangularDepth_unitriangularAlgEquiv [Fintype ι] [DecidableEq ι]
    {g : ι → WordSeries ι R} (hg₂ : ∀ i, g i ∈ filtration 2) {e : ℕ} (he : 1 ≤ e)
    (hg : ∀ i, g i ∈ filtration (e + 1)) :
    HasUnitriangularDepth (unitriangularAlgEquiv g hg₂).toAlgHom e :=
  ⟨he, fun i ↦ by
    change unitriangularAlgEquiv g hg₂ (X i) - X i ∈ filtration (e + 1)
    rw [unitriangularAlgEquiv_X, add_sub_cancel_left]; exact hg i⟩

/-- Composition of unitriangular endomorphisms preserves depth up to `min e₁ e₂`. -/
theorem hasUnitriangularDepth_comp [Finite ι]
    {φ₁ φ₂ : WordSeries ι R →ₐ[R] WordSeries ι R} {e₁ e₂ : ℕ}
    (h₁ : HasUnitriangularDepth φ₁ e₁) (h₂ : HasUnitriangularDepth φ₂ e₂) :
    HasUnitriangularDepth (φ₂.comp φ₁) (min e₁ e₂) := by
  refine ⟨le_min h₁.1 h₂.1, fun i ↦ ?_⟩
  rw [AlgHom.comp_apply,
    show φ₂ (φ₁ (X i)) - X i = φ₂ (φ₁ (X i) - X i) + (φ₂ (X i) - X i) by rw [map_sub]; abel]
  exact (filtration _).add_mem
    (algHom_mem_filtration_of_constantCoeff_X_eq_zero φ₂
      (constantCoeff_X_eq_zero_of_hasUnitriangularDepth h₂)
      (filtration_antitone (by omega) (h₁.2 i)))
    (filtration_antitone (by omega) (h₂.2 i))

/-- Inversion of a finite-alphabet unitriangular automorphism preserves unitriangular depth. -/
theorem hasUnitriangularDepth_symm [Finite ι] {e : WordSeries ι R ≃ₐ[R] WordSeries ι R}
    {d : ℕ} (he : HasUnitriangularDepth e.toAlgHom d) :
    HasUnitriangularDepth e.symm.toAlgHom d := by
  have he_filt : ∀ m g, g ∈ filtration m → e g ∈ filtration m := fun _ _ hg ↦
    algHom_mem_filtration_of_constantCoeff_X_eq_zero e.toAlgHom
      (constantCoeff_X_eq_zero_of_hasUnitriangularDepth he) hg
  have hX_symm : ∀ i, constantCoeff (e.symm (X i)) = 0 := fun i ↦ by
    have h1 : e.symm (X i) - C (constantCoeff (e.symm (X i))) ∈ filtration 1 := by
      rw [filtration_one, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
    have h2 := he_filt 1 _ h1
    rw [map_sub, AlgEquiv.apply_symm_apply, ← algebraMap_eq_C, e.commutes, algebraMap_eq_C,
      filtration_one, RingHom.mem_ker, map_sub, constantCoeff_X, constantCoeff_C, zero_sub,
      neg_eq_zero] at h2
    exact h2
  refine ⟨he.1, fun i ↦ ?_⟩
  have h3 := algHom_mem_filtration_of_constantCoeff_X_eq_zero e.symm.toAlgHom hX_symm (he.2 i)
  rw [map_sub] at h3
  change e.symm (e (X i)) - e.symm (X i) ∈ filtration (d + 1) at h3
  rw [e.symm_apply_apply] at h3; exact sub_mem_filtration_of_mem_sub h3

end Depth

section ProjectiveLimit

variable [CommRing R]

/-- The finite left-composed prefix `(φ (n - 1)) ∘ ... ∘ (φ 0)` as an `R`-algebra
automorphism of `WordSeries ι R`. -/
def compPrefix (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R)) :
    ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R)
  | 0 => AlgEquiv.refl
  | n + 1 => (compPrefix φ n).trans (φ n)

/-- Base case of `compPrefix`. -/
@[simp] theorem compPrefix_zero (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R)) :
    compPrefix φ 0 = AlgEquiv.refl := by rfl

/-- Recursive step of `compPrefix`. -/
@[simp] theorem compPrefix_succ (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R)) (n : ℕ) :
    compPrefix φ (n + 1) = (compPrefix φ n).trans (φ n) := by rfl

/-- Evaluation of `compPrefix φ (n + 1)` at `f`. -/
theorem compPrefix_succ_apply (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R)) (n : ℕ)
    (f : WordSeries ι R) : compPrefix φ (n + 1) f = φ n (compPrefix φ n f) := by rfl

/-- Evaluation of `(compPrefix φ (n + 1)).symm` at `f`. -/
theorem compPrefix_symm_succ_apply (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R)) (n : ℕ)
    (f : WordSeries ι R) : (compPrefix φ (n + 1)).symm f = (compPrefix φ n).symm ((φ n).symm f) :=
  by rfl

private theorem compPrefix_mem_filtration (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt : ∀ n m g, g ∈ filtration m → (φ n) g ∈ filtration m)
    (n m : ℕ) {g : WordSeries ι R} (hg : g ∈ filtration m) : compPrefix φ n g ∈ filtration m := by
  induction n with | zero => simpa using hg | succ n ih => exact hfilt n m _ ih

private theorem compPrefix_symm_mem_filtration (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt_symm : ∀ n m g, g ∈ filtration m → (φ n).symm g ∈ filtration m)
    (n m : ℕ) {g : WordSeries ι R} (hg : g ∈ filtration m) :
    (compPrefix φ n).symm g ∈ filtration m := by
  induction n generalizing g with
  | zero => simpa using hg | succ n ih => exact ih (hfilt_symm n m g hg)

private theorem isFiltCauchy_compPrefix (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hφ : ∀ n g, (φ n) g - g ∈ filtration (n + 2)) (f : WordSeries ι R) :
    IsFiltCauchy (fun n ↦ compPrefix φ n f) :=
  isFiltCauchy_of_step_mem_filtration_add (d := 2) fun n ↦ by
    rw [compPrefix_succ_apply]; exact hφ n (compPrefix φ n f)

private theorem isFiltCauchy_compPrefix_symm (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt_symm : ∀ n m g, g ∈ filtration m → (φ n).symm g ∈ filtration m)
    (hφ_symm : ∀ n g, (φ n).symm g - g ∈ filtration (n + 2)) (f : WordSeries ι R) :
    IsFiltCauchy (fun n ↦ (compPrefix φ n).symm f) :=
  isFiltCauchy_of_step_mem_filtration_add (d := 2) fun n ↦ by
    rw [compPrefix_symm_succ_apply, ← map_sub]
    exact compPrefix_symm_mem_filtration φ hfilt_symm n (n + 2) (hφ_symm n f)

private theorem compPrefix_sub_filtLimit (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hφ : ∀ n g, (φ n) g - g ∈ filtration (n + 2)) (n : ℕ) (g : WordSeries ι R) :
    compPrefix φ n g - filtLimit (fun k ↦ compPrefix φ k g) ∈ filtration (n + 2) :=
  sub_filtLimit_mem_filtration_of_step (d := 2) (a := fun k ↦ compPrefix φ k g)
    (fun k ↦ by rw [compPrefix_succ_apply]; exact hφ k _) n

private theorem compPrefix_symm_sub_filtLimit (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt_symm : ∀ n m g, g ∈ filtration m → (φ n).symm g ∈ filtration m)
    (hφ_symm : ∀ n g, (φ n).symm g - g ∈ filtration (n + 2)) (n : ℕ) (g : WordSeries ι R) :
    (compPrefix φ n).symm g - filtLimit (fun k ↦ (compPrefix φ k).symm g) ∈
      filtration (n + 2) :=
  sub_filtLimit_mem_filtration_of_step (d := 2) (a := fun k ↦ (compPrefix φ k).symm g)
    (fun k ↦ by
      rw [compPrefix_symm_succ_apply, ← map_sub]
      exact compPrefix_symm_mem_filtration φ hfilt_symm k (k + 2) (hφ_symm k g)) n

private def filtLimitAlgHom (ψ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hcauchy : ∀ f, IsFiltCauchy (fun n ↦ ψ n f)) :
    WordSeries ι R →ₐ[R] WordSeries ι R where
  toFun f := filtLimit (fun n ↦ ψ n f)
  map_one' := isFiltLimit_eq_filtLimit (by simp_rw [map_one]; exact isFiltLimit_const 1)
  map_mul' f g := isFiltLimit_eq_filtLimit (by
    simp_rw [map_mul]; exact isFiltLimit_mul
      (isFiltLimit_filtLimit (hcauchy f)) (isFiltLimit_filtLimit (hcauchy g)))
  map_zero' := isFiltLimit_eq_filtLimit (by simp_rw [map_zero]; exact isFiltLimit_const 0)
  map_add' f g := isFiltLimit_eq_filtLimit (by
    simp_rw [map_add]; exact isFiltLimit_add
      (isFiltLimit_filtLimit (hcauchy f)) (isFiltLimit_filtLimit (hcauchy g)))
  commutes' r := isFiltLimit_eq_filtLimit
    (by simp_rw [AlgEquiv.commutes]; exact isFiltLimit_const _)

private theorem filtLimitAlgHom_comp_eq_id
    (ψ₁ ψ₂ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt₁ : ∀ n m g, g ∈ filtration m → ψ₁ n g ∈ filtration m)
    (hc₁ : ∀ g, IsFiltCauchy (fun n ↦ ψ₁ n g)) (hc₂ : ∀ g, IsFiltCauchy (fun n ↦ ψ₂ n g))
    (herr₁ : ∀ n g, ψ₁ n g - filtLimit (fun k ↦ ψ₁ k g) ∈ filtration (n + 2))
    (herr₂ : ∀ n g, ψ₂ n g - filtLimit (fun k ↦ ψ₂ k g) ∈ filtration (n + 2))
    (hcancel : ∀ n g, ψ₁ n (ψ₂ n g) = g) :
    (filtLimitAlgHom ψ₁ hc₁).comp (filtLimitAlgHom ψ₂ hc₂) = AlgHom.id R _ := by
  refine AlgHom.ext fun g ↦ eq_of_sub_eq_zero (eq_zero_of_mem_filtration fun n ↦ ?_)
  rw [AlgHom.comp_apply, AlgHom.id_apply]; let y := filtLimit (fun k ↦ ψ₂ k g)
  change filtLimitAlgHom ψ₁ hc₁ y - g ∈ filtration n
  have h1 : filtLimitAlgHom ψ₁ hc₁ y - ψ₁ n y ∈ filtration (n + 2) :=
    sub_mem_filtration_of_mem_sub (herr₁ n y)
  have h3 : ψ₁ n y - g ∈ filtration (n + 2) := by
    have hsub := hfilt₁ n (n + 2) (y - ψ₂ n g) (sub_mem_filtration_of_mem_sub (herr₂ n g))
    rwa [map_sub, hcancel n g] at hsub
  exact filtration_antitone (by omega : n ≤ n + 2)
    (by rw [show filtLimitAlgHom ψ₁ hc₁ y - g =
        (filtLimitAlgHom ψ₁ hc₁ y - ψ₁ n y) + (ψ₁ n y - g) by abel]
        exact (filtration (n + 2)).add_mem h1 h3)

/-- Projective limit `R`-algebra automorphism of a sequence of depth-growing filtration-preserving
automorphisms `φ n` with `(φ n) g - g ∈ filtration (n + 2)` and
`(φ n).symm g - g ∈ filtration (n + 2)`. -/
def unitriangularLimitAlgEquiv (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt : ∀ n m g, g ∈ filtration m → (φ n) g ∈ filtration m)
    (hfilt_symm : ∀ n m g, g ∈ filtration m → (φ n).symm g ∈ filtration m)
    (hφ : ∀ n g, (φ n) g - g ∈ filtration (n + 2))
    (hφ_symm : ∀ n g, (φ n).symm g - g ∈ filtration (n + 2)) :
    WordSeries ι R ≃ₐ[R] WordSeries ι R :=
  AlgEquiv.ofAlgHom
    (filtLimitAlgHom (compPrefix φ) (isFiltCauchy_compPrefix φ hφ))
    (filtLimitAlgHom (fun n ↦ (compPrefix φ n).symm)
      (isFiltCauchy_compPrefix_symm φ hfilt_symm hφ_symm))
    (filtLimitAlgHom_comp_eq_id _ _ (compPrefix_mem_filtration φ hfilt) _ _
      (compPrefix_sub_filtLimit φ hφ) (compPrefix_symm_sub_filtLimit φ hfilt_symm hφ_symm)
      fun n g ↦ (compPrefix φ n).apply_symm_apply g)
    (filtLimitAlgHom_comp_eq_id _ _ (compPrefix_symm_mem_filtration φ hfilt_symm) _ _
      (compPrefix_symm_sub_filtLimit φ hfilt_symm hφ_symm) (compPrefix_sub_filtLimit φ hφ)
      fun n g ↦ (compPrefix φ n).symm_apply_apply g)

section UnitriangularLimitAPI

variable (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
  (hfilt : ∀ n m g, g ∈ filtration m → (φ n) g ∈ filtration m)
  (hfilt_symm : ∀ n m g, g ∈ filtration m → (φ n).symm g ∈ filtration m)
  (hφ : ∀ n g, (φ n) g - g ∈ filtration (n + 2))
  (hφ_symm : ∀ n g, (φ n).symm g - g ∈ filtration (n + 2))

/-- Evaluation of `unitriangularLimitAlgEquiv` as the filtration limit of `compPrefix φ n f`. -/
@[simp] theorem unitriangularLimitAlgEquiv_apply (f : WordSeries ι R) :
    unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm f =
      filtLimit (fun n ↦ compPrefix φ n f) := by
  dsimp only [unitriangularLimitAlgEquiv]; rw [AlgEquiv.ofAlgHom_apply]; rfl

/-- Evaluation of `(unitriangularLimitAlgEquiv ...).symm` as `filtLimit` of
`(compPrefix φ n).symm`. -/
@[simp] theorem unitriangularLimitAlgEquiv_symm_apply (f : WordSeries ι R) :
    (unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm).symm f =
      filtLimit (fun n ↦ (compPrefix φ n).symm f) := by
  dsimp only [unitriangularLimitAlgEquiv]; rw [AlgEquiv.ofAlgHom_symm_apply]; rfl

/-- The sequence `compPrefix φ n f` converges to `unitriangularLimitAlgEquiv ... f`. -/
theorem isFiltLimit_compPrefix (f : WordSeries ι R) :
    IsFiltLimit (fun n ↦ compPrefix φ n f)
      (unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm f) := by
  rw [unitriangularLimitAlgEquiv_apply]
  exact isFiltLimit_filtLimit (isFiltCauchy_compPrefix φ hφ f)

/-- `unitriangularLimitAlgEquiv` preserves every `filtration m` in both directions. -/
theorem unitriangularLimitAlgEquiv_mem_filtration_iff (m : ℕ) (f : WordSeries ι R) :
    unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm f ∈ filtration m ↔
      f ∈ filtration m := by
  set e := unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm
  have herr_fwd : compPrefix φ m f - e f ∈ filtration m := by
    rw [show e f = filtLimit (fun k ↦ compPrefix φ k f) from
      unitriangularLimitAlgEquiv_apply φ hfilt hfilt_symm hφ hφ_symm f]
    exact filtration_antitone (by omega : m ≤ m + 2) (compPrefix_sub_filtLimit φ hφ m f)
  refine ⟨fun hef ↦ ?_, fun hf ↦ ?_⟩
  · have hcomp : compPrefix φ m f ∈ filtration m := by
      rw [show compPrefix φ m f = (compPrefix φ m f - e f) + e f by abel]
      exact (filtration m).add_mem herr_fwd hef
    simpa using compPrefix_symm_mem_filtration φ hfilt_symm m m hcomp
  · rw [show e f = compPrefix φ m f - (compPrefix φ m f - e f) by abel]
    exact sub_mem (compPrefix_mem_filtration φ hfilt m m hf) herr_fwd

/-- `unitriangularLimitAlgEquiv ... f - f ∈ filtration 2` for every `f`. -/
theorem unitriangularLimitAlgEquiv_sub_mem_filtration (f : WordSeries ι R) :
    unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm f - f ∈ filtration 2 := by
  have h := compPrefix_sub_filtLimit φ hφ 0 f
  rw [compPrefix_zero, AlgEquiv.coe_refl, id_eq, zero_add,
    ← unitriangularLimitAlgEquiv_apply φ hfilt hfilt_symm hφ hφ_symm f] at h
  exact sub_mem_filtration_of_mem_sub h

end UnitriangularLimitAPI

/-- **Main chase lemma (general form)**: given `a 0 = f`, filtration-preserving automorphisms
`φ n` shifting elements by `filtration (n + 2)` in both directions, and approximations
`φ n (a n) - a (n + 1) ∈ closedCommutatorSubmodule ⊓ (filtration (n + 2)).restrictScalars R`,
the sequence `a` is filtration-Cauchy and
`unitriangularLimitAlgEquiv ... f - filtLimit a ∈ closedCommutatorSubmodule`. -/
theorem chase_limit_exists (f : WordSeries ι R) (a : ℕ → WordSeries ι R) (ha0 : a 0 = f)
    (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hfilt : ∀ n m g, g ∈ filtration m → (φ n) g ∈ filtration m)
    (hfilt_symm : ∀ n m g, g ∈ filtration m → (φ n).symm g ∈ filtration m)
    (hφ : ∀ n g, (φ n) g - g ∈ filtration (n + 2))
    (hφ_symm : ∀ n g, (φ n).symm g - g ∈ filtration (n + 2))
    (hstep : ∀ n : ℕ, (φ n) (a n) - a (n + 1) ∈
      (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) ⊓
        (filtration (n + 2)).restrictScalars R) :
    IsFiltCauchy a ∧
      unitriangularLimitAlgEquiv φ hfilt hfilt_symm hφ hφ_symm f - filtLimit a ∈
        (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) := by
  have ha_cauchy : IsFiltCauchy a := isFiltCauchy_of_step_mem_filtration_add (d := 2) fun n ↦ by
    have hs := (Submodule.restrictScalars_mem R _ _).mp (Submodule.mem_inf.mp (hstep n)).2
    rw [show a (n + 1) - a n = ((φ n) (a n) - a n) - ((φ n) (a n) - a (n + 1)) by abel]
    exact sub_mem (hφ n (a n)) hs
  refine ⟨ha_cauchy, ?_⟩
  have hcomm : ∀ n : ℕ, compPrefix φ n f - a n ∈
      (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) := fun n ↦ by
    induction n with
    | zero => rw [compPrefix_zero, AlgEquiv.coe_refl, id_eq, ha0, sub_self]; exact zero_mem _
    | succ n ih =>
      rw [compPrefix_succ_apply,
        show (φ n) (compPrefix φ n f) - a (n + 1) =
          (φ n) (compPrefix φ n f - a n) + ((φ n) (a n) - a (n + 1)) by rw [map_sub]; abel]
      exact add_mem (map_mem_closedCommutatorSubmodule_of_algHom (φ n).toAlgHom (hfilt n) ih)
        (Submodule.mem_inf.mp (hstep n)).1
  simpa only [filtClosureSubmodule_closedCommutatorSubmodule] using
    isFiltLimit_mem_filtClosureSubmodule
      (isFiltLimit_sub (isFiltLimit_compPrefix φ hfilt hfilt_symm hφ hφ_symm f)
        (isFiltLimit_filtLimit ha_cauchy)) hcomm

private theorem hasUnitriangularDepth_mem_filtration [Finite ι]
    {e : WordSeries ι R ≃ₐ[R] WordSeries ι R} {d : ℕ} (he : HasUnitriangularDepth e.toAlgHom d)
    {m : ℕ} {g : WordSeries ι R} (hg : g ∈ filtration m) : e g ∈ filtration m :=
  algHom_mem_filtration_of_constantCoeff_X_eq_zero e.toAlgHom
    (constantCoeff_X_eq_zero_of_hasUnitriangularDepth he) hg

/-- Projective limit `R`-algebra automorphism of a sequence of automorphisms over a finite
alphabet satisfying `HasUnitriangularDepth (φ n).toAlgHom (n + 1)`. -/
def chaseLimitEquiv [Finite ι] (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hdepth : ∀ n : ℕ, HasUnitriangularDepth (φ n).toAlgHom (n + 1)) :
    WordSeries ι R ≃ₐ[R] WordSeries ι R :=
  unitriangularLimitAlgEquiv φ
    (fun n _ _ hg ↦ hasUnitriangularDepth_mem_filtration (hdepth n) hg)
    (fun n _ _ hg ↦
      hasUnitriangularDepth_mem_filtration (hasUnitriangularDepth_symm (hdepth n)) hg)
    (fun n g ↦ hasUnitriangularDepth_sub_mem_filtration_of_finite (hdepth n) g)
    (fun n g ↦ hasUnitriangularDepth_sub_mem_filtration_of_finite
      (hasUnitriangularDepth_symm (hdepth n)) g)

section ChaseLimitAPI

variable [Finite ι] (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
  (hdepth : ∀ n : ℕ, HasUnitriangularDepth (φ n).toAlgHom (n + 1))

/-- Evaluation of `chaseLimitEquiv` as the filtration limit of `compPrefix φ n f`. -/
@[simp] theorem chaseLimitEquiv_apply (f : WordSeries ι R) :
    chaseLimitEquiv φ hdepth f = filtLimit (fun n ↦ compPrefix φ n f) :=
  unitriangularLimitAlgEquiv_apply φ _ _ _ _ f

/-- Evaluation of `(chaseLimitEquiv φ hdepth).symm` as `filtLimit` of `(compPrefix φ n).symm`. -/
@[simp] theorem chaseLimitEquiv_symm_apply (f : WordSeries ι R) :
    (chaseLimitEquiv φ hdepth).symm f = filtLimit (fun n ↦ (compPrefix φ n).symm f) :=
  unitriangularLimitAlgEquiv_symm_apply φ _ _ _ _ f

/-- The sequence `compPrefix φ n f` converges to `chaseLimitEquiv φ hdepth f`. -/
theorem isFiltLimit_compPrefix_chaseLimitEquiv (f : WordSeries ι R) :
    IsFiltLimit (fun n ↦ compPrefix φ n f) (chaseLimitEquiv φ hdepth f) :=
  isFiltLimit_compPrefix φ _ _ _ _ f

/-- `chaseLimitEquiv` preserves every `filtration m` in both directions. -/
theorem chaseLimitEquiv_mem_filtration_iff (m : ℕ) (f : WordSeries ι R) :
    chaseLimitEquiv φ hdepth f ∈ filtration m ↔ f ∈ filtration m :=
  unitriangularLimitAlgEquiv_mem_filtration_iff φ _ _ _ _ m f

/-- `chaseLimitEquiv φ hdepth f - f ∈ filtration 2` for every `f`. -/
theorem chaseLimitEquiv_sub_mem_filtration (f : WordSeries ι R) :
    chaseLimitEquiv φ hdepth f - f ∈ filtration 2 :=
  unitriangularLimitAlgEquiv_sub_mem_filtration φ _ _ _ _ f

end ChaseLimitAPI

/-- **Finite-alphabet chase lemma**: over a finite alphabet and any commutative ring,
`HasUnitriangularDepth (φ n).toAlgHom (n + 1)` alone implies filtration convergence of `a` and
`chaseLimitEquiv φ hdepth f - filtLimit a ∈ closedCommutatorSubmodule`. -/
theorem chase_limit_exists_of_depth [Finite ι] (f : WordSeries ι R) (a : ℕ → WordSeries ι R)
    (ha0 : a 0 = f) (φ : ℕ → (WordSeries ι R ≃ₐ[R] WordSeries ι R))
    (hdepth : ∀ n : ℕ, HasUnitriangularDepth (φ n).toAlgHom (n + 1))
    (hstep : ∀ n : ℕ, (φ n) (a n) - a (n + 1) ∈
      (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) ⊓
        (filtration (n + 2)).restrictScalars R) :
    IsFiltCauchy a ∧
      chaseLimitEquiv φ hdepth f - filtLimit a ∈
        (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) :=
  chase_limit_exists f a ha0 φ _ _ _ _ hstep

end ProjectiveLimit

end UnitriangularAutomorphisms

/-! ### 5. Elementary properties of closed ideals and quotients -/

section ClosedIdealsAndQuotients

variable {ι κ R : Type*}

/-- Multiplying generators on the right by units does not change the closed two-sided ideal they
generate. -/
theorem closedTwoSidedIdeal_range_mul_units [Ring R] (f : κ → WordSeries ι R)
    (u : κ → (WordSeries ι R)ˣ) :
    closedTwoSidedIdeal (Set.range fun j ↦ f j * (u j : WordSeries ι R)) =
      closedTwoSidedIdeal (Set.range f) := by
  have hspan : TwoSidedIdeal.span (Set.range fun j ↦ f j * (u j : WordSeries ι R)) =
      TwoSidedIdeal.span (Set.range f) := by
    refine le_antisymm ?_ ?_ <;> rw [TwoSidedIdeal.span_le] <;> rintro _ ⟨j, rfl⟩
    · exact (TwoSidedIdeal.span _).mul_mem_right _ _ (TwoSidedIdeal.subset_span ⟨j, rfl⟩)
    · have hmem := (TwoSidedIdeal.span
        (Set.range fun j ↦ f j * (u j : WordSeries ι R))).mul_mem_right _
          ((u j)⁻¹ : (WordSeries ι R)ˣ) (TwoSidedIdeal.subset_span ⟨j, rfl⟩)
      simpa only [SetLike.mem_coe, mul_assoc, Units.mul_inv, mul_one] using hmem
  rw [closedTwoSidedIdeal_def, closedTwoSidedIdeal_def, hspan]

section QuotientClosure

variable [Ring R]

private def quotientImageTwoSided (I J : TwoSidedIdeal (WordSeries ι R)) :
    TwoSidedIdeal (WordSeries ι R ⧸ I.asIdeal) :=
  let π := Ideal.Quotient.mk I.asIdeal
  TwoSidedIdeal.mk' (π '' (J : Set (WordSeries ι R))) ⟨0, J.zero_mem, map_zero π⟩
    (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, J.add_mem ha hb, map_add π a b⟩)
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, J.neg_mem ha, map_neg π a⟩)
    (by rintro y _ ⟨a, ha, rfl⟩; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨r * a, J.mul_mem_left r a ha, map_mul π r a⟩)
    (by rintro _ y ⟨a, ha, rfl⟩; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨a * r, J.mul_mem_right a r ha, map_mul π a r⟩)

private theorem mem_quotientImageTwoSided_iff (I J : TwoSidedIdeal (WordSeries ι R))
    (x : WordSeries ι R ⧸ I.asIdeal) :
    x ∈ quotientImageTwoSided I J ↔ ∃ a ∈ J, Ideal.Quotient.mk I.asIdeal a = x := by
  dsimp only [quotientImageTwoSided]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- The filtration closure of a two-sided ideal `J` in `WordSeries ι R ⧸ I.asIdeal`. -/
def quotientFiltrationClosure (I : TwoSidedIdeal (WordSeries ι R))
    (J : TwoSidedIdeal (WordSeries ι R ⧸ I.asIdeal)) :
    TwoSidedIdeal (WordSeries ι R ⧸ I.asIdeal) :=
  ⨅ n : ℕ, J ⊔ TwoSidedIdeal.map (Ideal.Quotient.mk I.asIdeal) (filtrationTwoSided n)

/-- Definitional unfolding of `quotientFiltrationClosure`. -/
theorem quotientFiltrationClosure_def (I : TwoSidedIdeal (WordSeries ι R))
    (J : TwoSidedIdeal (WordSeries ι R ⧸ I.asIdeal)) :
    quotientFiltrationClosure I J =
      ⨅ n : ℕ, J ⊔ TwoSidedIdeal.map (Ideal.Quotient.mk I.asIdeal) (filtrationTwoSided n) :=
  by rfl

private theorem mem_map_filtrationTwoSided_mk_iff (I : TwoSidedIdeal (WordSeries ι R))
    (n : ℕ) (x : WordSeries ι R ⧸ I.asIdeal) :
    x ∈ TwoSidedIdeal.map (Ideal.Quotient.mk I.asIdeal) (filtrationTwoSided n) ↔
      ∃ z ∈ filtration n, Ideal.Quotient.mk I.asIdeal z = x := by
  have hle : TwoSidedIdeal.map (Ideal.Quotient.mk I.asIdeal) (filtrationTwoSided n) ≤
      quotientImageTwoSided I (filtrationTwoSided n) := by
    rw [TwoSidedIdeal.map, TwoSidedIdeal.span_le]; rintro _ ⟨z, hz, rfl⟩
    exact (mem_quotientImageTwoSided_iff I (filtrationTwoSided n) _).mpr ⟨z, hz, rfl⟩
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ hzx ▸
      TwoSidedIdeal.subset_span ⟨z, (mem_filtrationTwoSided _ _).mpr hz, rfl⟩⟩
  obtain ⟨z, hz, hzx⟩ := (mem_quotientImageTwoSided_iff I (filtrationTwoSided n) x).mp (hle hx)
  exact ⟨z, (mem_filtrationTwoSided _ _).mp hz, hzx⟩

/-- Membership characterization for `quotientFiltrationClosure`. -/
theorem mem_quotientFiltrationClosure_iff (I : TwoSidedIdeal (WordSeries ι R))
    (J : TwoSidedIdeal (WordSeries ι R ⧸ I.asIdeal)) (x : WordSeries ι R ⧸ I.asIdeal) :
    x ∈ quotientFiltrationClosure I J ↔
      ∀ n : ℕ, ∃ y ∈ J, ∃ z ∈ filtration n, y + Ideal.Quotient.mk I.asIdeal z = x := by
  rw [quotientFiltrationClosure_def, TwoSidedIdeal.mem_iInf]
  refine forall_congr' fun n ↦ ?_; rw [TwoSidedIdeal.mem_sup]
  refine ⟨fun ⟨y, hy, w, hw, heq⟩ ↦ ?_, fun ⟨y, hy, z, hz, heq⟩ ↦
    ⟨y, hy, Ideal.Quotient.mk I.asIdeal z,
      (mem_map_filtrationTwoSided_mk_iff I n _).mpr ⟨z, hz, rfl⟩, heq⟩⟩
  obtain ⟨z, hz, rfl⟩ := (mem_map_filtrationTwoSided_mk_iff I n w).mp hw
  exact ⟨y, hy, z, hz, heq⟩

/-- Pullback of `quotientFiltrationClosure I J` along the quotient map equals `filtrationClosure`
of the pullback of `J`. -/
theorem comap_quotientFiltrationClosure_eq (I : TwoSidedIdeal (WordSeries ι R))
    (J : TwoSidedIdeal (WordSeries ι R ⧸ I.asIdeal)) :
    (quotientFiltrationClosure I J).comap (Ideal.Quotient.mk I.asIdeal) =
      filtrationClosure (J.comap (Ideal.Quotient.mk I.asIdeal)) := by
  let π := Ideal.Quotient.mk I.asIdeal; ext a
  rw [TwoSidedIdeal.mem_comap, mem_quotientFiltrationClosure_iff, mem_filtrationClosure_iff]
  refine forall_congr' fun n ↦ ⟨fun ⟨y, hy, z, hz, heq⟩ ↦ ?_, fun ⟨g, hg, hag⟩ ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hdiff : a - (b + z) ∈ I := by
      rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
        ← heq, add_comm (π b), sub_self]
    refine ⟨b + (a - (b + z)), ?_, by rwa [show a - (b + (a - (b + z))) = z by abel]⟩
    rwa [TwoSidedIdeal.mem_comap, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hdiff), add_zero]
  · rw [TwoSidedIdeal.mem_comap] at hg
    exact ⟨π g, hg, a - g, hag, by rw [← map_add, add_sub_cancel]⟩

/-- The pullback of the quotient filtration closure of `span {mk f}` in
`WordSeries ι R ⧸ (closedTwoSidedIdeal S).asIdeal` equals `closedTwoSidedIdeal (insert f S)`. -/
theorem comap_quotientFiltrationClosure (S : Set (WordSeries ι R)) (f : WordSeries ι R) :
    (quotientFiltrationClosure (closedTwoSidedIdeal S)
      (TwoSidedIdeal.span {Ideal.Quotient.mk (closedTwoSidedIdeal S).asIdeal f})).comap
        (Ideal.Quotient.mk (closedTwoSidedIdeal S).asIdeal) =
      closedTwoSidedIdeal (insert f S) := by
  let I := closedTwoSidedIdeal S; let π := Ideal.Quotient.mk I.asIdeal
  let J := TwoSidedIdeal.span ({π f} : Set (WordSeries ι R ⧸ I.asIdeal))
  rw [comap_quotientFiltrationClosure_eq]; refine le_antisymm ?_ ?_
  · have hJ : J.comap π ≤ closedTwoSidedIdeal (insert f S) := by
      let M := closedTwoSidedIdeal (insert f S)
      have hJK : J ≤ quotientImageTwoSided I M := TwoSidedIdeal.span_le.mpr fun _ hx ↦ by
        rw [Set.mem_singleton_iff] at hx; rw [SetLike.mem_coe, mem_quotientImageTwoSided_iff]
        exact ⟨f, subset_closedTwoSidedIdeal (insert f S) (Set.mem_insert f S), hx.symm⟩
      intro a ha; rw [TwoSidedIdeal.mem_comap] at ha
      obtain ⟨m, hm, hma⟩ := (mem_quotientImageTwoSided_iff I M _).mp (hJK ha)
      have hdiff : a - m ∈ I := by
        rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hma, sub_self]
      rw [show a = m + (a - m) by abel]
      exact M.add_mem hm (closedTwoSidedIdeal_mono (Set.subset_insert f S) hdiff)
    exact (filtrationClosure_mono hJ).trans_eq (filtrationClosure_closedTwoSidedIdeal _)
  · rw [closedTwoSidedIdeal_le_iff (filtrationClosure_idem _)]; rintro x (rfl | hx)
    · exact le_filtrationClosure _
        (by rw [TwoSidedIdeal.mem_comap]; exact TwoSidedIdeal.subset_span rfl)
    · exact le_filtrationClosure _ (by
        rw [TwoSidedIdeal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr
          (TwoSidedIdeal.mem_asIdeal.mpr (subset_closedTwoSidedIdeal S hx))]
        exact J.zero_mem)

end QuotientClosure

section QuotientEquiv

variable [CommRing R]

private theorem closedTwoSidedIdeal_insert_le_comap
    (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (he : ∀ n h, h ∈ filtration n → e h ∈ filtration n)
    (hesymm : ∀ n h, h ∈ filtration n → e.symm h ∈ filtration n)
    {S : Set (WordSeries ι R)} {f g : WordSeries ι R}
    (hf : e f ∈ closedTwoSidedIdeal (insert g S))
    (hS : ∀ s ∈ S, e s ∈ closedTwoSidedIdeal (insert g S)) :
    closedTwoSidedIdeal (insert f S) ≤ (closedTwoSidedIdeal (insert g S)).comap e.toRingHom := by
  have hclosed : filtrationClosure ((closedTwoSidedIdeal (insert g S)).comap e.toRingHom) =
      (closedTwoSidedIdeal (insert g S)).comap e.toRingHom := by
    rw [closedTwoSidedIdeal_def,
      ← filtrationClosure_comap_of_filtration_preserving e.toRingEquiv he hesymm,
      ← closedTwoSidedIdeal_def, filtrationClosure_closedTwoSidedIdeal]
  rw [closedTwoSidedIdeal_le_iff hclosed]; rintro x (rfl | hx)
  · exact (TwoSidedIdeal.mem_comap e.toRingHom).mpr hf
  · exact (TwoSidedIdeal.mem_comap e.toRingHom).mpr (hS x hx)

private def quotientLiftHom (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (I J : TwoSidedIdeal (WordSeries ι R)) (hIJ : I ≤ J.comap e.toRingHom) :
    (WordSeries ι R ⧸ I.asIdeal) →ₐ[R] (WordSeries ι R ⧸ J.asIdeal) :=
  Ideal.Quotient.liftₐ I.asIdeal ((Ideal.Quotient.mkₐ R J.asIdeal).comp e.toAlgHom) fun a ha ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      TwoSidedIdeal.mem_asIdeal]
    exact (TwoSidedIdeal.mem_comap e.toRingHom).mp (hIJ (TwoSidedIdeal.mem_asIdeal.mp ha))

private theorem quotientLiftHom_mkₐ (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (I J : TwoSidedIdeal (WordSeries ι R)) (hIJ : I ≤ J.comap e.toRingHom)
    (a : WordSeries ι R) :
    quotientLiftHom e I J hIJ (Ideal.Quotient.mkₐ R I.asIdeal a) =
      Ideal.Quotient.mkₐ R J.asIdeal (e a) := by
  dsimp only [quotientLiftHom]; rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

/-- A filtration-preserving `R`-algebra automorphism `e` mapping `insert f S` into
`closedTwoSidedIdeal (insert g S)` and `e.symm` mapping `insert g S` into
`closedTwoSidedIdeal (insert f S)` induces an `R`-algebra equivalence between the quotient
algebras. -/
def quotientAlgEquivOfFiltrationPreserving
    (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (he : ∀ n h, h ∈ filtration n → e h ∈ filtration n)
    (hesymm : ∀ n h, h ∈ filtration n → e.symm h ∈ filtration n)
    (S : Set (WordSeries ι R)) (f g : WordSeries ι R)
    (hf : e f ∈ closedTwoSidedIdeal (insert g S))
    (hS : ∀ s ∈ S, e s ∈ closedTwoSidedIdeal (insert g S))
    (hg : e.symm g ∈ closedTwoSidedIdeal (insert f S))
    (hS' : ∀ s ∈ S, e.symm s ∈ closedTwoSidedIdeal (insert f S)) :
    (WordSeries ι R ⧸ (closedTwoSidedIdeal (insert f S)).asIdeal) ≃ₐ[R]
      (WordSeries ι R ⧸ (closedTwoSidedIdeal (insert g S)).asIdeal) :=
  let I := closedTwoSidedIdeal (insert f S); let J := closedTwoSidedIdeal (insert g S)
  let hIJ := closedTwoSidedIdeal_insert_le_comap e he hesymm hf hS
  let hJI := closedTwoSidedIdeal_insert_le_comap e.symm hesymm
    (fun n h hh ↦ by simpa using he n h hh) hg hS'
  AlgEquiv.ofAlgHom (quotientLiftHom e I J hIJ) (quotientLiftHom e.symm J I hJI)
    (AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J.asIdeal x
      rw [AlgHom.comp_apply, AlgHom.id_apply, quotientLiftHom_mkₐ, quotientLiftHom_mkₐ,
        AlgEquiv.apply_symm_apply])
    (AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I.asIdeal x
      rw [AlgHom.comp_apply, AlgHom.id_apply, quotientLiftHom_mkₐ, quotientLiftHom_mkₐ,
        AlgEquiv.symm_apply_apply])

section QuotientEquivMk

variable (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
  (he : ∀ n h, h ∈ filtration n → e h ∈ filtration n)
  (hesymm : ∀ n h, h ∈ filtration n → e.symm h ∈ filtration n)
  (S : Set (WordSeries ι R)) (f g : WordSeries ι R)
  (hf : e f ∈ closedTwoSidedIdeal (insert g S))
  (hS : ∀ s ∈ S, e s ∈ closedTwoSidedIdeal (insert g S))
  (hg : e.symm g ∈ closedTwoSidedIdeal (insert f S))
  (hS' : ∀ s ∈ S, e.symm s ∈ closedTwoSidedIdeal (insert f S))

/-- Action of `quotientAlgEquivOfFiltrationPreserving` on quotient classes. -/
@[simp] theorem quotientAlgEquivOfFiltrationPreserving_mk (a : WordSeries ι R) :
    quotientAlgEquivOfFiltrationPreserving e he hesymm S f g hf hS hg hS'
        (Ideal.Quotient.mk (closedTwoSidedIdeal (insert f S)).asIdeal a) =
      Ideal.Quotient.mk (closedTwoSidedIdeal (insert g S)).asIdeal (e a) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← Ideal.Quotient.mkₐ_eq_mk R]
  dsimp only [quotientAlgEquivOfFiltrationPreserving]
  rw [AlgEquiv.ofAlgHom_apply]; exact quotientLiftHom_mkₐ e _ _ _ a

/-- Action of `(quotientAlgEquivOfFiltrationPreserving ...).symm` on quotient classes. -/
@[simp] theorem quotientAlgEquivOfFiltrationPreserving_symm_mk (a : WordSeries ι R) :
    (quotientAlgEquivOfFiltrationPreserving e he hesymm S f g hf hS hg hS').symm
        (Ideal.Quotient.mk (closedTwoSidedIdeal (insert g S)).asIdeal a) =
      Ideal.Quotient.mk (closedTwoSidedIdeal (insert f S)).asIdeal (e.symm a) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← Ideal.Quotient.mkₐ_eq_mk R]
  dsimp only [quotientAlgEquivOfFiltrationPreserving]
  rw [AlgEquiv.ofAlgHom_symm_apply]; exact quotientLiftHom_mkₐ e.symm _ _ _ a

end QuotientEquivMk

/-- Quotient isomorphism when `e` stabilizes `closedTwoSidedIdeal S` and `e f - g` lies in
`closedTwoSidedIdeal S`. -/
def quotientAlgEquivOfFiltrationPreservingOfSubMem
    (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (he : ∀ n h, h ∈ filtration n → e h ∈ filtration n)
    (hesymm : ∀ n h, h ∈ filtration n → e.symm h ∈ filtration n)
    (S : Set (WordSeries ι R)) (f g : WordSeries ι R)
    (hS : (closedTwoSidedIdeal S).comap e.toRingHom = closedTwoSidedIdeal S)
    (hfg : e f - g ∈ closedTwoSidedIdeal S) :
    (WordSeries ι R ⧸ (closedTwoSidedIdeal (insert f S)).asIdeal) ≃ₐ[R]
      (WordSeries ι R ⧸ (closedTwoSidedIdeal (insert g S)).asIdeal) :=
  let hS₁ : ∀ s ∈ S, e s ∈ closedTwoSidedIdeal (insert g S) := fun s hs ↦
    closedTwoSidedIdeal_mono (Set.subset_insert g S) ((TwoSidedIdeal.mem_comap e.toRingHom).mp
      (by rw [hS]; exact subset_closedTwoSidedIdeal S hs))
  let hS₂ : ∀ s ∈ S, e.symm s ∈ closedTwoSidedIdeal (insert f S) := fun s hs ↦ by
    refine closedTwoSidedIdeal_mono (Set.subset_insert f S) ?_
    have hmem : e.symm s ∈ (closedTwoSidedIdeal S).comap e.toRingHom := by
      rw [TwoSidedIdeal.mem_comap]; simpa using subset_closedTwoSidedIdeal S hs
    rwa [hS] at hmem
  let hf' : e f ∈ closedTwoSidedIdeal (insert g S) := by
    rw [show e f = (e f - g) + g by abel]
    exact (closedTwoSidedIdeal _).add_mem (closedTwoSidedIdeal_mono (Set.subset_insert g S) hfg)
      (subset_closedTwoSidedIdeal (insert g S) (Set.mem_insert g S))
  let hg' : e.symm g ∈ closedTwoSidedIdeal (insert f S) := by
    have h1 : f - e.symm g ∈ (closedTwoSidedIdeal S).comap e.toRingHom := by
      rw [TwoSidedIdeal.mem_comap]; simpa [map_sub] using hfg
    rw [hS] at h1; rw [show e.symm g = f - (f - e.symm g) by abel]
    exact (closedTwoSidedIdeal _).sub_mem (subset_closedTwoSidedIdeal _ (Set.mem_insert f S))
      (closedTwoSidedIdeal_mono (Set.subset_insert f S) h1)
  quotientAlgEquivOfFiltrationPreserving e he hesymm S f g hf' hS₁ hg' hS₂

/-- Action of `quotientAlgEquivOfFiltrationPreservingOfSubMem` on quotient classes. -/
@[simp] theorem quotientAlgEquivOfFiltrationPreservingOfSubMem_mk
    (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (he : ∀ n h, h ∈ filtration n → e h ∈ filtration n)
    (hesymm : ∀ n h, h ∈ filtration n → e.symm h ∈ filtration n)
    (S : Set (WordSeries ι R)) (f g : WordSeries ι R)
    (hS : (closedTwoSidedIdeal S).comap e.toRingHom = closedTwoSidedIdeal S)
    (hfg : e f - g ∈ closedTwoSidedIdeal S) (a : WordSeries ι R) :
    quotientAlgEquivOfFiltrationPreservingOfSubMem e he hesymm S f g hS hfg
        (Ideal.Quotient.mk (closedTwoSidedIdeal (insert f S)).asIdeal a) =
      Ideal.Quotient.mk (closedTwoSidedIdeal (insert g S)).asIdeal (e a) := by
  dsimp only [quotientAlgEquivOfFiltrationPreservingOfSubMem]
  exact quotientAlgEquivOfFiltrationPreserving_mk _ _ _ _ _ _ _ _ _ _ a

/-- Action of `(quotientAlgEquivOfFiltrationPreservingOfSubMem ...).symm` on quotient classes. -/
@[simp] theorem quotientAlgEquivOfFiltrationPreservingOfSubMem_symm_mk
    (e : WordSeries ι R ≃ₐ[R] WordSeries ι R)
    (he : ∀ n h, h ∈ filtration n → e h ∈ filtration n)
    (hesymm : ∀ n h, h ∈ filtration n → e.symm h ∈ filtration n)
    (S : Set (WordSeries ι R)) (f g : WordSeries ι R)
    (hS : (closedTwoSidedIdeal S).comap e.toRingHom = closedTwoSidedIdeal S)
    (hfg : e f - g ∈ closedTwoSidedIdeal S) (b : WordSeries ι R) :
    (quotientAlgEquivOfFiltrationPreservingOfSubMem e he hesymm S f g hS hfg).symm
        (Ideal.Quotient.mk (closedTwoSidedIdeal (insert g S)).asIdeal b) =
      Ideal.Quotient.mk (closedTwoSidedIdeal (insert f S)).asIdeal (e.symm b) := by
  dsimp only [quotientAlgEquivOfFiltrationPreservingOfSubMem]
  exact quotientAlgEquivOfFiltrationPreserving_symm_mk _ _ _ _ _ _ _ _ _ _ b

end QuotientEquiv

end ClosedIdealsAndQuotients

/-! ### 6. Concrete non-trivial witnesses over `Fin 2` and `ℤ` -/

section Witnesses

private theorem shear_g_mem_filtration_two (i : Fin 2) :
    (if i = 0 then (X (1 : Fin 2) : WordSeries (Fin 2) ℤ) * X 1 else 0) ∈ filtration 2 := by
  fin_cases i
  · have hx1 : (X (1 : Fin 2) : WordSeries (Fin 2) ℤ) ∈ filtration 1 := by
      rw [filtration_one, RingHom.mem_ker, constantCoeff_X]
    simpa using mul_mem_filtration hx1 hx1
  · simp

/-- Concrete unitriangular shear automorphism `x₀ ↦ x₀ + x₁²`, `x₁ ↦ x₁` on
`WordSeries (Fin 2) ℤ`, witnessing depth `1`, non-identity action, and explicit inversion. -/
theorem shearUnitriangular_depth_and_action :
    ∃ (e : WordSeries (Fin 2) ℤ ≃ₐ[ℤ] WordSeries (Fin 2) ℤ),
      HasUnitriangularDepth e.toAlgHom 1 ∧ e (X 0) = X 0 + X 1 * X 1 ∧ e (X 0) ≠ X 0 ∧
        e.symm (X 0) = X 0 - X 1 * X 1 := by
  let g : Fin 2 → WordSeries (Fin 2) ℤ := fun i ↦ if i = 0 then X 1 * X 1 else 0
  let e := unitriangularAlgEquiv g shear_g_mem_filtration_two
  have hX0 : e (X 0) = X 0 + X 1 * X 1 := by rw [unitriangularAlgEquiv_X]; simp [g]
  have hX1 : e (X 1) = X 1 := by rw [unitriangularAlgEquiv_X]; simp [g]
  have hne : e (X 0) ≠ X 0 := fun heq ↦ by
    have hc := congrArg (coeff (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 1)) heq
    rw [hX0, coeff_add] at hc; simp [X_eq_monomial, coeff_monomial, FreeMonoid.ext_iff] at hc
  have hsymm : e.symm (X 0) = X 0 - X 1 * X 1 := by
    rw [eq_sub_iff_add_eq]; apply e.injective
    rw [map_add, AlgEquiv.apply_symm_apply, map_mul, hX1, hX0]
  exact ⟨e, hasUnitriangularDepth_unitriangularAlgEquiv shear_g_mem_filtration_two le_rfl
    shear_g_mem_filtration_two, hX0, hne, hsymm⟩

private theorem witness_phi_g_mem_filtration (n : ℕ) (i : Fin 2) :
    (if i = 0 then (X (1 : Fin 2) : WordSeries (Fin 2) ℤ) ^ (n + 2) else 0) ∈
      filtration (n + 2) := by
  fin_cases i
  · simpa [Nat.mul_one] using pow_mem_filtration
      (show (X (1 : Fin 2) : WordSeries (Fin 2) ℤ) ∈ filtration 1 by
        rw [filtration_one, RingHom.mem_ker, constantCoeff_X]) (n + 2)
  · simp

/-- Concrete projective limit automorphism of `x₀ ↦ x₀ + x₁^(n+2)`, `x₁ ↦ x₁` over `Fin 2` and
`ℤ`, witnessing a non-identity `chaseLimitEquiv` stabilizing low-degree coefficients. -/
theorem chaseLimitEquiv_witness_coeff_zero_one_one :
    ∃ (Φ : WordSeries (Fin 2) ℤ ≃ₐ[ℤ] WordSeries (Fin 2) ℤ),
      coeff (FreeMonoid.ofList [(1 : Fin 2), 1]) (Φ (X 0)) = 1 ∧ Φ (X 0) ≠ X 0 := by
  let φ : ℕ → (WordSeries (Fin 2) ℤ ≃ₐ[ℤ] WordSeries (Fin 2) ℤ) :=
    fun n ↦ unitriangularAlgEquiv (fun i ↦ if i = 0 then X 1 ^ (n + 2) else 0)
      (fun i ↦ filtration_antitone (by omega) (witness_phi_g_mem_filtration n i))
  let hdepth : ∀ n, HasUnitriangularDepth (φ n).toAlgHom (n + 1) := fun n ↦
    hasUnitriangularDepth_unitriangularAlgEquiv _ (by omega) (witness_phi_g_mem_filtration n)
  let Φ := chaseLimitEquiv φ hdepth
  have herr : compPrefix φ 1 (X 0) - Φ (X 0) ∈ filtration (1 + 2) :=
    sub_isFiltLimit_mem_filtration_of_step
      (fun n ↦ by rw [compPrefix_succ_apply]
                  exact hasUnitriangularDepth_sub_mem_filtration_of_finite (hdepth n) _)
      (isFiltLimit_compPrefix_chaseLimitEquiv φ hdepth (X 0)) 1
  have hc : coeff (FreeMonoid.ofList [(1 : Fin 2), 1]) (Φ (X 0)) =
      coeff (FreeMonoid.ofList [(1 : Fin 2), 1]) (compPrefix φ 1 (X 0)) := by
    have h0 := (mem_filtration _ _).mp herr (FreeMonoid.ofList [(1 : Fin 2), 1]) (by simp)
    rw [coeff_sub_eq, sub_eq_zero] at h0; exact h0.symm
  have hcomp1 : compPrefix φ 1 (X 0) = X 0 + X 1 ^ 2 := by
    rw [compPrefix_succ_apply, compPrefix_zero, AlgEquiv.coe_refl, id_eq,
      unitriangularAlgEquiv_X]; simp
  have hval : coeff (FreeMonoid.ofList [(1 : Fin 2), 1]) (Φ (X 0)) = 1 := by
    rw [hc, hcomp1, coeff_add, X_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    simp [FreeMonoid.ext_iff]
  refine ⟨Φ, hval, fun heq ↦ ?_⟩
  have hc0 := congrArg (coeff (FreeMonoid.ofList [(1 : Fin 2), 1])) heq
  rw [hval, coeff_X] at hc0; norm_num [FreeMonoid.ext_iff] at hc0

/-- Non-triviality of `closedCommutatorSubmodule` over `Fin 2` and `ℤ`: the commutator
`X 0 * X 1 - X 1 * X 0` is nonzero and belongs to `closedCommutatorSubmodule`, while `X 0` does
not belong to `closedCommutatorSubmodule`. -/
theorem commutator_mem_and_X_zero_not_mem_closedCommutatorSubmodule :
    ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) * X 1 - X 1 * X 0 ≠ 0) ∧
      ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) * X 1 - X 1 * X 0 ∈
        (closedCommutatorSubmodule : Submodule ℤ (WordSeries (Fin 2) ℤ))) ∧
      ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) ∉
        (closedCommutatorSubmodule : Submodule ℤ (WordSeries (Fin 2) ℤ))) := by
  refine ⟨sub_ne_zero.mpr X_mul_X_ne_comm, sub_mul_mem_closedCommutatorSubmodule _ _, fun hx ↦ ?_⟩
  obtain ⟨g, hg, hdiff⟩ := (mem_closedCommutatorSubmodule_iff (X (0 : Fin 2))).mp hx 2
  have hcd_comm : ∀ s ∈ (commutatorSubmodule : Submodule ℤ (WordSeries (Fin 2) ℤ)),
      cyclicDeriv (0 : Fin 2) s = 0 := fun s hs ↦ by
    induction hs using Submodule.span_induction with
    | mem _ h => obtain ⟨a, b, rfl⟩ := h; exact cyclicDeriv_commutator 0 a b
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | smul r _ _ ih => rw [map_smul, ih, smul_zero]
  have h1 : cyclicDeriv (0 : Fin 2) ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) - g) ∈
      filtration 1 := cyclicDeriv_mem_filtration hdiff
  rw [map_sub, cyclicDeriv_X_self, hcd_comm g hg, sub_zero, filtration_one, RingHom.mem_ker,
    map_one] at h1
  exact one_ne_zero h1

end Witnesses

end TauCeti.WordSeries
