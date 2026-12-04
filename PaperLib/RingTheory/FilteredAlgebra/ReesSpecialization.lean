module

public import PaperLib.RingTheory.FilteredAlgebra.ReesAlgebra
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Rees Specializations and Congruence-Level Filtrations

Building on `PaperLib.RingTheory.FilteredAlgebra.ReesAlgebra`, this module develops the Rees
specialization `reesSpecialization F μ ⊆ A` with its congruence-level filtration for
`[IsRingFiltration F (prev F)]`:

1. **Rees specialization & congruence-level filtration**: `reesSpecialization F μ`, exhaustive
   `reesSpecializationFiltration F μ`, `restrictSubalgebra_reesSpecialization_eq`,
   `inf_reesSpecialization_eq_sum`, `associatedGradedReesSpecializationEquiv` under
   `IsSMulRegular (AssociatedGraded F) μ`, `isNoetherianRing_reesSpecialization`, and
   functoriality (`reesSpecializationMap`, `reesSpecializationEquiv`,
   `reesSpecializationEquivOfImageEq`).
2. **Examples**: `(ℤ[X], polyDegreeFiltration ℤ)` at `μ = 2` vs `μ = 0`.

## Main declarations

- `PaperLib.RingTheory.FilteredAlgebra.reesSpecialization`,
  `mem_reesSpecialization_iff_exists_sum`, `reesSpecializationFiltration`,
  `map_reesSpecializationFiltration`, `isSMulRegular_associatedGraded_iff`,
  `restrictSubalgebra_reesSpecialization_eq`, `inf_reesSpecialization_eq_sum`,
  `associatedGradedToReesSpecialization`, `associatedGradedReesSpecializationEquiv`,
  `isNoetherianRing_reesSpecialization`, `reesSpecializationMap`,
  `isFilteredAlgHom_reesSpecializationMap`, `reesSpecializationEquiv`,
  `reesSpecializationEquivOfImageEq`.
- `PaperLib.RingTheory.FilteredAlgebra.isNoetherianRing_associatedGraded_polyDegreeFiltration`,
  `isSMulRegular_associatedGraded_polyDegreeFiltration_int_two`,
  `isNoetherianRing_reesSpecialization_polyDegreeFiltration_int_two`,
  `not_isSMulRegular_polyDegreeFiltration_int_zero`.
-/

public section

open Algebra.Filtration
open scoped DirectSum Polynomial Pointwise

namespace PaperLib.RingTheory.FilteredAlgebra

/-! ### Rees specialization subalgebra and congruence-level filtration -/

section ReesSpecialization

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma mem_sum_smul_pow_iff (F : ℕ → Submodule R A) (μ : R) (d : ℕ) (x : A) :
    x ∈ ∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i ↔
      ∃ a : ℕ → A, (∀ i ≤ d, a i ∈ F i) ∧
        x = ∑ i ∈ Finset.range (d + 1), μ ^ i • a i := by
  induction d generalizing x with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨b, hb, hbx⟩ ↦
        ⟨fun _ ↦ b, fun i hi ↦ Nat.eq_zero_of_le_zero hi ▸ hb, by simpa using hbx.symm⟩,
      fun ⟨a, ha, hx⟩ ↦ ⟨a 0, ha 0 le_rfl, by simpa using hx.symm⟩⟩
  | succ d ih =>
    rw [Finset.sum_range_succ, Submodule.add_eq_sup, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ ?_, fun ⟨a, ha, hx⟩ ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (ih y).mp hy
      obtain ⟨c, hc, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z _ _).mp hz
      classical
      refine ⟨fun i ↦ if i = d + 1 then c else a i, fun i hi ↦ ?_, ?_⟩
      · rcases eq_or_ne i (d + 1) with rfl | hne
        · simpa using hc
        · simp [hne, ha i (by omega)]
      · rw [Finset.sum_range_succ, ← hyz]; simp only [↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by simp [ne_of_lt (Finset.mem_range.mp hi)]
    · refine ⟨∑ i ∈ Finset.range (d + 1), μ ^ i • a i,
        (ih _).mpr ⟨a, fun i hi ↦ ha i (Nat.le_succ_of_le hi), rfl⟩,
        μ ^ (d + 1) • a (d + 1), Submodule.smul_mem_pointwise_smul _ _ _ (ha (d + 1) le_rfl),
        by rw [hx, Finset.sum_range_succ (n := d + 1)]⟩

private lemma smul_pow_le_sum_range (F : ℕ → Submodule R A) (μ : R) {i d : ℕ}
    (hid : i ≤ d) :
    (μ ^ i) • F i ≤ ∑ j ∈ Finset.range (d + 1), (μ ^ j) • F j := fun x hx ↦ by
  obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x _ _).mp hx
  rw [mem_sum_smul_pow_iff]; classical
  refine ⟨fun j ↦ if j = i then b else 0, fun j _ ↦ ?_,
    by simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hid)]⟩
  rcases eq_or_ne j i with rfl | hji <;> simp [*]

private lemma sum_smul_pow_mono (F : ℕ → Submodule R A) (μ : R) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.range (m + 1), (μ ^ i) • F i ≤
      ∑ i ∈ Finset.range (n + 1), (μ ^ i) • F i := fun x hx ↦ by
  obtain ⟨a, ha, rfl⟩ := (mem_sum_smul_pow_iff F μ m x).mp hx
  exact Submodule.sum_mem _ fun i hi ↦
    smul_pow_le_sum_range F μ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hmn)
      (Submodule.smul_mem_pointwise_smul _ _ _
        (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

variable (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]

private lemma sum_smul_pow_le_step (μ : R) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i ≤ F d := fun x hx ↦ by
  obtain ⟨a, ha, rfl⟩ := (mem_sum_smul_pow_iff F μ d x).mp hx
  exact Submodule.sum_mem (F d) fun i hi ↦ (F d).smul_mem _
    (mono F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

/-- The Rees specialization subalgebra `A_μ := (reesEvalHom F μ).range ⊆ A` at `μ : R`. -/
noncomputable def reesSpecialization (μ : R) : Subalgebra R A := (reesEvalHom F μ).range

/-- Definitional characterization of `reesSpecialization F μ`. -/
theorem reesSpecialization_def (μ : R) :
    reesSpecialization F μ = (reesEvalHom F μ).range := by rfl

/-- For `a ∈ F n`, `μ ^ n • a` belongs to `reesSpecialization F μ`. -/
theorem smul_pow_mem_reesSpecialization (μ : R) {n : ℕ} {a : A} (ha : a ∈ F n) :
    μ ^ n • a ∈ reesSpecialization F μ :=
  ⟨reesMonomial F n ⟨a, ha⟩, reesEvalHom_reesMonomial F μ n ⟨a, ha⟩⟩

/-- `x ∈ reesSpecialization F μ` iff `x ∈ ∑ i ≤ n, (μ ^ i) • F i` for some `n : ℕ`. -/
theorem mem_reesSpecialization_iff_exists_sum (μ : R) (x : A) :
    x ∈ reesSpecialization F μ ↔
      ∃ n : ℕ, x ∈ ∑ i ∈ Finset.range (n + 1), (μ ^ i) • F i := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · refine ⟨p.1.natDegree, (mem_sum_smul_pow_iff F μ p.1.natDegree x).mpr
      ⟨fun i ↦ p.1.coeff i, fun i _ ↦ (mem_reesSubalgebra_iff F p.1).mp p.2 i, ?_⟩⟩
    exact hp.symm.trans ((reesEvalHom_apply F μ p).trans
      (Polynomial.sum_eq_of_subset _ (fun _ ↦ smul_zero _) fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))))
  · obtain ⟨a, ha, rfl⟩ := (mem_sum_smul_pow_iff F μ n x).mp hn
    exact (reesSpecialization F μ).sum_mem fun i hi ↦
      smul_pow_mem_reesSpecialization F μ (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- When `F` is exhaustive and `μ` is a unit, `reesSpecialization F μ` equals `⊤`. -/
theorem reesSpecialization_eq_top_of_isUnit [IsExhaustive F] {μ : R} (hμ : IsUnit μ) :
    reesSpecialization F μ = ⊤ := by
  rcases hμ with ⟨u, rfl⟩; exact top_unique fun a _ ↦ reesEvalHom_unit_surjective F u a

/-- Congruence-level filtration `F_d A_μ` on `reesSpecialization F μ`, whose image in `A` is
`∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i`. -/
noncomputable def reesSpecializationFiltration (μ : R) (d : ℕ) :
    Submodule R (reesSpecialization F μ) :=
  (∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i).comap (reesSpecialization F μ).val.toLinearMap

/-- Definitional characterization of `reesSpecializationFiltration F μ d`. -/
theorem reesSpecializationFiltration_def (μ : R) (d : ℕ) :
    reesSpecializationFiltration F μ d =
      (∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i).comap
        (reesSpecialization F μ).val.toLinearMap := by rfl

@[simp, grind =]
theorem mem_reesSpecializationFiltration_iff (μ : R) (d : ℕ) (x : reesSpecialization F μ) :
    x ∈ reesSpecializationFiltration F μ d ↔
      (x : A) ∈ ∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i := Iff.rfl

/-- The image of `reesSpecializationFiltration F μ d` in `A` is
`∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i`. -/
theorem map_reesSpecializationFiltration (μ : R) (d : ℕ) :
    (reesSpecializationFiltration F μ d).map (reesSpecialization F μ).val.toLinearMap =
      ∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i :=
  le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) fun x hx ↦
    ⟨⟨x, (mem_reesSpecialization_iff_exists_sum F μ x).mpr ⟨d, hx⟩⟩, hx, rfl⟩

/-- For `i ≤ d` and `a ∈ F i`, `μ ^ i • a` lies in `reesSpecializationFiltration F μ d`. -/
theorem smul_pow_mem_reesSpecializationFiltration (μ : R) {i d : ℕ} (hid : i ≤ d) {a : A}
    (ha : a ∈ F i) :
    (⟨μ ^ i • a, smul_pow_mem_reesSpecialization F μ ha⟩ : reesSpecialization F μ) ∈
      reesSpecializationFiltration F μ d :=
  smul_pow_le_sum_range F μ hid (Submodule.smul_mem_pointwise_smul a (μ ^ i) (F i) ha)

/-- `reesSpecializationFiltration F μ d` is contained in `restrictSubalgebra F _ d`. -/
theorem reesSpecializationFiltration_le_restrictSubalgebra (μ : R) (d : ℕ) :
    reesSpecializationFiltration F μ d ≤ restrictSubalgebra F (reesSpecialization F μ) d :=
  fun x hx ↦ (mem_restrictSubalgebra_iff F (reesSpecialization F μ) d x).mpr
    (sum_smul_pow_le_step F μ d hx)

/-- Graded monoid structure on `reesSpecializationFiltration F μ`. -/
instance instGradedMonoidReesSpecializationFiltration (μ : R) :
    SetLike.GradedMonoid (reesSpecializationFiltration F μ) where
  one_mem := by
    change (1 : A) ∈ ∑ i ∈ Finset.range 1, (μ ^ i) • F i
    simpa using SetLike.one_mem_graded F
  mul_mem {d₁ d₂ x y} hx hy := by
    rw [mem_reesSpecializationFiltration_iff] at hx hy ⊢
    obtain ⟨a, ha, hax⟩ := (mem_sum_smul_pow_iff F μ d₁ (x : A)).mp hx
    obtain ⟨b, hb, hby⟩ := (mem_sum_smul_pow_iff F μ d₂ (y : A)).mp hy
    change (x : A) * (y : A) ∈ _; rw [hax, hby, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i hi ↦ ?_; rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_mul_smul_comm, ← pow_add]
    exact smul_pow_le_sum_range F μ (Nat.add_le_add hi' hj')
      (Submodule.smul_mem_pointwise_smul _ _ _ (SetLike.mul_mem_graded (ha i hi') (hb j hj')))

/-- `reesSpecializationFiltration F μ` is a ring filtration on `reesSpecialization F μ`. -/
instance instIsRingFiltrationReesSpecializationFiltration (μ : R) :
    IsRingFiltration (reesSpecializationFiltration F μ)
      (prev (reesSpecializationFiltration F μ)) :=
  isRingFiltration fun _ _ hmn _ hx ↦ sum_smul_pow_mono F μ hmn hx

/-- `reesSpecializationFiltration F μ` is unconditionally exhaustive. -/
instance instIsExhaustiveReesSpecializationFiltration (μ : R) :
    IsExhaustive (reesSpecializationFiltration F μ) :=
  (isExhaustive_iff_forall_exists_mem (mono (reesSpecializationFiltration F μ))).mpr fun x ↦
    (mem_reesSpecialization_iff_exists_sum F μ (x : A)).mp x.2

/-- Scalar regularity `IsSMulRegular (AssociatedGraded F) μ` holds iff for every `d : ℕ` and
`a ∈ F d`, `μ • a ∈ prev F d` implies `a ∈ prev F d`. -/
theorem isSMulRegular_associatedGraded_iff (μ : R) :
    IsSMulRegular (AssociatedGraded F) μ ↔
      ∀ (d : ℕ) ⦃a : A⦄, a ∈ F d → μ • a ∈ prev F d → a ∈ prev F d := by
  refine ⟨fun hμ d a ha hμa ↦
      (symbol_eq_zero_iff F ⟨a, ha⟩).mp (hμ ?_), fun h x y hxy ↦ ?_⟩
  · change μ • symbol F d ⟨a, ha⟩ = μ • (0 : AssociatedGraded F)
    simp only [smul_zero, ← map_smul, symbol_eq_zero_iff]; exact hμa
  · rw [← sub_eq_zero] at hxy ⊢; change μ • x - μ • y = 0 at hxy
    rw [← smul_sub] at hxy; set z := x - y; ext d
    obtain ⟨a, ha⟩ := principalSymbol_surjective F d (z d)
    have hμz : μ • principalSymbol F d a = 0 := by
      rw [ha]; have hd := congrArg (fun w : AssociatedGraded F ↦ w d) hxy
      rwa [DirectSum.smul_apply, DirectSum.zero_apply] at hd
    rw [← map_smul, principalSymbol_eq_zero_iff] at hμz
    rw [← ha, DirectSum.zero_apply, principalSymbol_eq_zero_iff]; exact h d a.2 hμz

private lemma mem_of_pow_smul_mem_of_le {μ : R} (hμ : IsSMulRegular (AssociatedGraded F) μ)
    (k : ℕ) {i j : ℕ} (hij : i ≤ j) {a : A} (ha : a ∈ F j) (hμa : μ ^ k • a ∈ F i) :
    a ∈ F i := by
  have h1 :
      ∀ {m n : ℕ}, m ≤ n → ∀ {b : A}, b ∈ F n → μ • b ∈ F m → b ∈ F m := by
    intro m n hmn; induction n, hmn using Nat.le_induction with
    | base => exact fun hb _ ↦ hb
    | succ r hmr ih =>
      intro b hb hμb
      have h := (isSMulRegular_associatedGraded_iff F μ).mp hμ (r + 1) hb
        (by rw [prev_succ]; exact mono F hmr hμb)
      rw [prev_succ] at h; exact ih h hμb
  induction k generalizing a with
  | zero => simpa using hμa
  | succ k ih =>
    exact h1 hij ha (ih ((F j).smul_mem μ ha) (by simpa [pow_succ, mul_smul] using hμa))

/-- When `IsSMulRegular (AssociatedGraded F) μ`, the subspace filtration induced by `F` on
`reesSpecialization F μ` coincides with `reesSpecializationFiltration F μ`. -/
theorem restrictSubalgebra_reesSpecialization_eq {μ : R}
    (hμ : IsSMulRegular (AssociatedGraded F) μ) (d : ℕ) :
    restrictSubalgebra F (reesSpecialization F μ) d = reesSpecializationFiltration F μ d := by
  refine le_antisymm ?_ (reesSpecializationFiltration_le_restrictSubalgebra F μ d)
  intro x hx
  have hxd : (x : A) ∈ F d := (mem_restrictSubalgebra_iff F (reesSpecialization F μ) d x).mp hx
  obtain ⟨m, hm⟩ := (mem_reesSpecialization_iff_exists_sum F μ (x : A)).mp x.2
  have hred : ∀ (k : ℕ) (a : ℕ → A), (∀ i ≤ d + k, a i ∈ F i) →
      (∑ i ∈ Finset.range (d + k + 1), μ ^ i • a i) ∈ F d →
      (∑ i ∈ Finset.range (d + k + 1), μ ^ i • a i) ∈
        ∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i := fun k ↦ by
    induction k with
    | zero =>
      intro a ha _; exact (mem_sum_smul_pow_iff F μ d _).mpr ⟨a, by simpa using ha, by simp⟩
    | succ k ih =>
      intro a ha hsum
      have hsplit : ∑ i ∈ Finset.range (d + (k + 1) + 1), μ ^ i • a i =
          (∑ i ∈ Finset.range (d + k + 1), μ ^ i • a i) +
            μ ^ (d + k + 1) • a (d + k + 1) := by
        rw [show d + (k + 1) + 1 = (d + k + 1) + 1 by omega, Finset.sum_range_succ]
      have hlow : (∑ i ∈ Finset.range (d + k + 1), μ ^ i • a i) ∈ F (d + k) :=
        Submodule.sum_mem (F (d + k)) fun i hi ↦ (F (d + k)).smul_mem _
          (mono F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
            (ha i (by have := Finset.mem_range.mp hi; omega)))
      have htop : a (d + k + 1) ∈ F (d + k) :=
        mem_of_pow_smul_mem_of_le F hμ (d + k + 1) (Nat.le_succ (d + k))
          (ha (d + k + 1) (by omega)) (by
            have hsub := (F (d + k)).sub_mem (mono F (Nat.le_add_right d k) hsum) hlow
            rwa [hsplit, add_sub_cancel_left] at hsub)
      classical
      let a' : ℕ → A := fun i ↦ if i = d + k then a (d + k) + μ • a (d + k + 1) else a i
      have ha' : ∀ i ≤ d + k, a' i ∈ F i := fun i hi ↦ by
        rcases eq_or_ne i (d + k) with rfl | hne
        · simpa [a'] using (F (d + k)).add_mem (ha (d + k) (by omega))
            ((F (d + k)).smul_mem μ htop)
        · simp [a', hne, ha i (by omega)]
      have hcongr : ∑ i ∈ Finset.range (d + k), μ ^ i • a' i =
          ∑ i ∈ Finset.range (d + k), μ ^ i • a i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [a', ne_of_lt (Finset.mem_range.mp hi)]
      have hsum_eq : ∑ i ∈ Finset.range (d + k + 1), μ ^ i • a' i =
          ∑ i ∈ Finset.range (d + (k + 1) + 1), μ ^ i • a i := by
        rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, hcongr]
        simp only [a', ↓reduceIte, smul_add, ← add_assoc, ← mul_smul, ← pow_succ]
      rw [← hsum_eq] at hsum ⊢; exact ih a' ha' hsum
  obtain ⟨a, ha, hax⟩ := (mem_sum_smul_pow_iff F μ (d + (m - d)) (x : A)).mp
    (sum_smul_pow_mono F μ (by omega : m ≤ d + (m - d)) hm)
  rw [mem_reesSpecializationFiltration_iff, hax]; exact hred (m - d) a ha (hax ▸ hxd)

/-- Ambient-submodule form: under `IsSMulRegular (AssociatedGraded F) μ`,
`F d ⊓ (reesSpecialization F μ).toSubmodule` equals
`∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i`. -/
theorem inf_reesSpecialization_eq_sum {μ : R}
    (hμ : IsSMulRegular (AssociatedGraded F) μ) (d : ℕ) :
    F d ⊓ (reesSpecialization F μ).toSubmodule =
      ∑ i ∈ Finset.range (d + 1), (μ ^ i) • F i := by
  ext x
  refine ⟨fun ⟨hxd, hxspec⟩ ↦ ?_, fun hx ↦ ⟨sum_smul_pow_le_step F μ d hx,
    (mem_reesSpecialization_iff_exists_sum F μ x).mpr ⟨d, hx⟩⟩⟩
  have hmem : (⟨x, hxspec⟩ : reesSpecialization F μ) ∈
      restrictSubalgebra F (reesSpecialization F μ) d :=
    (mem_restrictSubalgebra_iff F (reesSpecialization F μ) d ⟨x, hxspec⟩).mpr hxd
  rwa [restrictSubalgebra_reesSpecialization_eq F hμ d] at hmem

private noncomputable def gradedPieceToReesSpecialization (μ : R) (d : ℕ) :
    GradedPiece F d →ₗ[R] GradedPiece (reesSpecializationFiltration F μ) d :=
  Submodule.liftQ ((prev F d).comap (F d).subtype)
    { toFun := fun a ↦ principalSymbol (reesSpecializationFiltration F μ) d
        ⟨⟨μ ^ d • a.1, smul_pow_mem_reesSpecialization F μ a.2⟩,
          smul_pow_mem_reesSpecializationFiltration F μ le_rfl a.2⟩
      map_add' := fun a b ↦ by
        rw [← map_add]; exact congrArg _ (Subtype.ext (Subtype.ext (smul_add (μ ^ d) a.1 b.1)))
      map_smul' := fun r a ↦ by
        rw [← map_smul]; exact congrArg _ (Subtype.ext (Subtype.ext (smul_comm (μ ^ d) r a.1))) }
    (fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, principalSymbol_eq_zero_iff]
      rw [Submodule.mem_comap, Submodule.subtype_apply] at ha
      cases d with
      | zero => rw [prev_zero, Submodule.mem_bot] at ha ⊢; exact Subtype.ext (by simp [ha])
      | succ k =>
        rw [prev_succ] at ha ⊢; rw [mem_reesSpecializationFiltration_iff]
        change μ ^ (k + 1) • a.1 ∈ ∑ i ∈ Finset.range (k + 1), (μ ^ i) • F i
        rw [pow_succ, mul_smul]
        exact smul_pow_le_sum_range F μ le_rfl
          (Submodule.smul_mem_pointwise_smul _ _ _ ((F k).smul_mem μ ha)))

/-- Canonical graded `R`-algebra homomorphism sending `symbol F d a` to
`symbol (reesSpecializationFiltration F μ) d (μ ^ d • a)`. -/
noncomputable def associatedGradedToReesSpecialization (μ : R) :
    AssociatedGraded F →ₐ[R] AssociatedGraded (reesSpecializationFiltration F μ) :=
  AlgHom.ofLinearMap
    (DirectSum.toModule R ℕ (AssociatedGraded (reesSpecializationFiltration F μ)) fun d ↦
      DirectSum.lof R ℕ (GradedPiece (reesSpecializationFiltration F μ)) d ∘ₗ
        gradedPieceToReesSpecialization F μ d)
    (by
      rw [← symbol_one F, symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.comp_apply]
      change symbol (reesSpecializationFiltration F μ) 0 _ = 1
      rw [← symbol_one (reesSpecializationFiltration F μ)]
      exact congrArg (symbol _ 0) (Subtype.ext (Subtype.ext (by simp))))
    (fun x y ↦ by
      let L := DirectSum.toModule R ℕ (AssociatedGraded (reesSpecializationFiltration F μ))
        fun d ↦ DirectSum.lof R ℕ (GradedPiece (reesSpecializationFiltration F μ)) d ∘ₗ
          gradedPieceToReesSpecialization F μ d
      have hsym : ∀ {d : ℕ} (a : F d), L (symbol F d a) =
          symbol (reesSpecializationFiltration F μ) d
            ⟨⟨μ ^ d • a.1, smul_pow_mem_reesSpecialization F μ a.2⟩,
              smul_pow_mem_reesSpecializationFiltration F μ le_rfl a.2⟩ := fun {d} a ↦ by
        rw [symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof]; rfl
      induction x using DirectSum.induction_on with
      | zero => simp
      | add _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul]
      | of i u =>
        obtain ⟨a, rfl⟩ := principalSymbol_surjective F i u
        induction y using DirectSum.induction_on with
        | zero => simp
        | add _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add]
        | of j v =>
          obtain ⟨b, rfl⟩ := principalSymbol_surjective F j v
          change L (symbol F i a * symbol F j b) = L (symbol F i a) * L (symbol F j b)
          rw [symbol_mul_symbol, hsym, hsym, hsym, symbol_mul_symbol]
          refine congrArg (symbol _ (i + j)) (Subtype.ext (Subtype.ext ?_))
          change μ ^ (i + j) • (a.1 * b.1) = (μ ^ i • a.1) * (μ ^ j • b.1)
          rw [smul_mul_smul_comm, ← pow_add])

@[simp, grind =]
theorem associatedGradedToReesSpecialization_symbol (μ : R) {d : ℕ} (a : F d) :
    associatedGradedToReesSpecialization F μ (symbol F d a) =
      symbol (reesSpecializationFiltration F μ) d
        ⟨⟨μ ^ d • a.1, smul_pow_mem_reesSpecialization F μ a.2⟩,
          smul_pow_mem_reesSpecializationFiltration F μ le_rfl a.2⟩ := by
  change (DirectSum.toModule R ℕ _ _) (symbol F d a) = _
  rw [symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof]; rfl

private lemma associatedGradedToReesSpecialization_apply_deg (μ : R) (x : AssociatedGraded F)
    (k : ℕ) :
    (associatedGradedToReesSpecialization F μ x) k =
      gradedPieceToReesSpecialization F μ k (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hu hv => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hu, hv]
  | of i w =>
    obtain ⟨a, rfl⟩ := principalSymbol_surjective F i w
    change (associatedGradedToReesSpecialization F μ (symbol F i a)) k =
      gradedPieceToReesSpecialization F μ k
        ((DirectSum.of (GradedPiece F) i (principalSymbol F i a)) k)
    rw [associatedGradedToReesSpecialization_symbol, symbol_def, LinearMap.comp_apply,
      DirectSum.lof_eq_of]
    by_cases hik : i = k
    · subst hik; simp; rfl
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik)]

/-- `associatedGradedToReesSpecialization F μ` is unconditionally surjective. -/
theorem associatedGradedToReesSpecialization_surjective (μ : R) :
    Function.Surjective (associatedGradedToReesSpecialization F μ) := fun y ↦ by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hu hv =>
    rcases hu with ⟨x₁, rfl⟩; rcases hv with ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩
  | of d w =>
    obtain ⟨x, rfl⟩ := principalSymbol_surjective (reesSpecializationFiltration F μ) d w
    obtain ⟨a, ha, hax⟩ := (mem_sum_smul_pow_iff F μ d (x.1 : A)).mp x.2
    refine ⟨symbol F d ⟨a d, ha d le_rfl⟩, ?_⟩
    rw [associatedGradedToReesSpecialization_symbol]
    change symbol (reesSpecializationFiltration F μ) d _ =
      symbol (reesSpecializationFiltration F μ) d x
    rw [← sub_eq_zero, ← map_sub, symbol_eq_zero_iff]
    cases d with
    | zero =>
      rw [prev_zero, Submodule.mem_bot]; apply Subtype.ext
      change μ ^ 0 • a 0 - (x.1 : A) = 0; simp [hax]
    | succ k =>
      rw [prev_succ, mem_reesSpecializationFiltration_iff]
      change μ ^ (k + 1) • a (k + 1) - (x.1 : A) ∈
        ∑ i ∈ Finset.range (k + 1), (μ ^ i) • F i
      rw [hax, Finset.sum_range_succ (n := k + 1), add_comm _ (μ ^ (k + 1) • a (k + 1)),
        sub_add_cancel_left]
      exact (∑ i ∈ Finset.range (k + 1), (μ ^ i) • F i).neg_mem
        ((mem_sum_smul_pow_iff F μ k _).mpr ⟨a, fun i hi ↦ ha i (Nat.le_succ_of_le hi), rfl⟩)

/-- Under `IsSMulRegular (AssociatedGraded F) μ`, `associatedGradedToReesSpecialization F μ` is
injective. -/
theorem associatedGradedToReesSpecialization_injective {μ : R}
    (hμ : IsSMulRegular (AssociatedGraded F) μ) :
    Function.Injective (associatedGradedToReesSpecialization F μ) := fun x y hxy ↦ by
  rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy; set z := x - y; ext d
  obtain ⟨a, ha⟩ := principalSymbol_surjective F d (z d)
  have hzero : gradedPieceToReesSpecialization F μ d (principalSymbol F d a) = 0 := by
    rw [ha, ← associatedGradedToReesSpecialization_apply_deg F μ z d, hxy, DirectSum.zero_apply]
  change principalSymbol (reesSpecializationFiltration F μ) d _ = 0 at hzero
  rw [principalSymbol_eq_zero_iff] at hzero
  rw [← ha, DirectSum.zero_apply, principalSymbol_eq_zero_iff]
  cases d with
  | zero => rw [prev_zero, Submodule.mem_bot] at hzero ⊢; simpa using congrArg Subtype.val hzero
  | succ k =>
    rw [prev_succ, mem_reesSpecializationFiltration_iff] at hzero
    rw [prev_succ]
    exact mem_of_pow_smul_mem_of_le F hμ (k + 1) (Nat.le_succ k) a.2
      (sum_smul_pow_le_step F μ k hzero)

/-- **Associated graded isomorphism for Rees specialization**: when
`IsSMulRegular (AssociatedGraded F) μ`, sending `σ_d(a) ↦ σ_d(μ ^ d • a)` defines
`AssociatedGraded F ≃ₐ[R] AssociatedGraded (reesSpecializationFiltration F μ)`. -/
noncomputable def associatedGradedReesSpecializationEquiv (μ : R)
    (hμ : IsSMulRegular (AssociatedGraded F) μ) :
    AssociatedGraded F ≃ₐ[R] AssociatedGraded (reesSpecializationFiltration F μ) :=
  AlgEquiv.ofBijective (associatedGradedToReesSpecialization F μ)
    ⟨associatedGradedToReesSpecialization_injective F hμ,
      associatedGradedToReesSpecialization_surjective F μ⟩

@[simp, grind =]
theorem associatedGradedReesSpecializationEquiv_symbol (μ : R)
    (hμ : IsSMulRegular (AssociatedGraded F) μ) {d : ℕ} (a : F d) :
    associatedGradedReesSpecializationEquiv F μ hμ (symbol F d a) =
      symbol (reesSpecializationFiltration F μ) d
        ⟨⟨μ ^ d • a.1, smul_pow_mem_reesSpecialization F μ a.2⟩,
          smul_pow_mem_reesSpecializationFiltration F μ le_rfl a.2⟩ :=
  associatedGradedToReesSpecialization_symbol F μ a

/-- **Left Noetherian transfer to Rees specialization**: if `AssociatedGraded F` is left Noetherian
and `IsSMulRegular (AssociatedGraded F) μ`, then `reesSpecialization F μ` is left Noetherian. -/
theorem isNoetherianRing_reesSpecialization {μ : R} (hμ : IsSMulRegular (AssociatedGraded F) μ)
    [IsNoetherianRing (AssociatedGraded F)] :
    IsNoetherianRing (reesSpecialization F μ) := by
  have : IsNoetherianRing (AssociatedGraded (reesSpecializationFiltration F μ)) :=
    isNoetherianRing_of_ringEquiv (AssociatedGraded F)
      (associatedGradedReesSpecializationEquiv F μ hμ).toRingEquiv
  exact isNoetherianRing_of_associatedGraded (reesSpecializationFiltration F μ)

end ReesSpecialization

section ReesSpecializationFunctoriality

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [Ring C] [Algebra R C]
  {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B} {FC : ℕ → Submodule R C}
  [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] [IsRingFiltration FC (prev FC)]

/-- Functorial restriction `reesSpecialization FA μ →ₐ[R] reesSpecialization FB μ`. -/
noncomputable def reesSpecializationMap {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ)
    (μ : R) : reesSpecialization FA μ →ₐ[R] reesSpecialization FB μ :=
  (φ.comp (reesSpecialization FA μ).val).codRestrict (reesSpecialization FB μ) fun x ↦ by
    rcases x.2 with ⟨p, hp⟩
    exact ⟨reesMap hφ p,
      (DFunLike.congr_fun (reesEvalHom_comp_reesMap hφ μ) p).trans (congrArg φ hp)⟩

@[simp, grind =]
theorem coe_reesSpecializationMap {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) (μ : R)
    (x : reesSpecialization FA μ) : (reesSpecializationMap hφ μ x : B) = φ x.1 := by rfl

@[simp]
theorem reesSpecializationMap_id (μ : R) :
    reesSpecializationMap (isFilteredAlgHom_id FA) μ = AlgHom.id R (reesSpecialization FA μ) := by
  ext x; rfl

/-- Functoriality of `reesSpecializationMap` under composition of filtered homomorphisms. -/
theorem reesSpecializationMap_comp {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom FB FC ψ) (hφ : IsFilteredAlgHom FA FB φ) (μ : R) :
    reesSpecializationMap (hψ.comp hφ) μ =
      (reesSpecializationMap hψ μ).comp (reesSpecializationMap hφ μ) := by ext x; rfl

/-- `reesSpecializationMap hφ μ` is filtered for the congruence-level filtrations. -/
theorem isFilteredAlgHom_reesSpecializationMap {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) (μ : R) :
    IsFilteredAlgHom (reesSpecializationFiltration FA μ) (reesSpecializationFiltration FB μ)
      (reesSpecializationMap hφ μ) := by
  rw [isFilteredAlgHom_iff]; intro d x hx
  obtain ⟨a, ha, hax⟩ := (mem_sum_smul_pow_iff FA μ d (x : A)).mp hx
  rw [mem_reesSpecializationFiltration_iff, coe_reesSpecializationMap, hax, map_sum,
    mem_sum_smul_pow_iff]
  exact ⟨fun i ↦ φ (a i), fun i hi ↦ (isFilteredAlgHom_iff FA FB φ).mp hφ i (ha i hi),
    Finset.sum_congr rfl fun i _ ↦ map_smul φ (μ ^ i) (a i)⟩

/-- Rees specialization equivalence induced by a filtered `R`-algebra equivalence. -/
noncomputable def reesSpecializationEquiv (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom FA FB e.toAlgHom)
    (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) (μ : R) :
    reesSpecialization FA μ ≃ₐ[R] reesSpecialization FB μ :=
  AlgEquiv.ofAlgHom (reesSpecializationMap he μ) (reesSpecializationMap hesym μ)
    (by ext x; exact e.apply_symm_apply x.1) (by ext x; exact e.symm_apply_apply x.1)

@[simp, grind =]
theorem coe_reesSpecializationEquiv (e : A ≃ₐ[R] B) (he : IsFilteredAlgHom FA FB e.toAlgHom)
    (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) (μ : R) (x : reesSpecialization FA μ) :
    (reesSpecializationEquiv e he hesym μ x : B) = e x.1 := by rfl

@[simp]
theorem reesSpecializationEquiv_symm (e : A ≃ₐ[R] B) (he : IsFilteredAlgHom FA FB e.toAlgHom)
    (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) (μ : R) :
    (reesSpecializationEquiv e he hesym μ).symm = reesSpecializationEquiv e.symm hesym he μ := by
  ext x; rfl

end ReesSpecializationFunctoriality

section ReesSpecializationImageEquiv

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}

/-- An `R`-algebra equivalence mapping `FA n` onto `FB n` in every degree is filtered in both
directions. -/
theorem isFilteredAlgHom_of_image_eq (e : A ≃ₐ[R] B)
    (he : ∀ n : ℕ, e '' (FA n : Set A) = (FB n : Set B)) :
    IsFilteredAlgHom FA FB e.toAlgHom ∧ IsFilteredAlgHom FB FA e.symm.toAlgHom := by
  rw [isFilteredAlgHom_iff, isFilteredAlgHom_iff]
  refine ⟨fun n a ha ↦ (he n).subset ⟨a, ha, rfl⟩, fun n b hb ↦ ?_⟩
  rcases ((he n).symm ▸ hb : b ∈ e '' (FA n : Set A)) with ⟨a, ha, rfl⟩; simpa using ha

/-- Rees specialization equivalence induced by an equivalence mapping `FA n` onto `FB n`. -/
noncomputable def reesSpecializationEquivOfImageEq
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : ∀ n : ℕ, e '' (FA n : Set A) = (FB n : Set B)) (μ : R) :
    reesSpecialization FA μ ≃ₐ[R] reesSpecialization FB μ :=
  reesSpecializationEquiv e (isFilteredAlgHom_of_image_eq e he).1
    (isFilteredAlgHom_of_image_eq e he).2 μ

@[simp, grind =]
theorem coe_reesSpecializationEquivOfImageEq
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : ∀ n : ℕ, e '' (FA n : Set A) = (FB n : Set B)) (μ : R)
    (x : reesSpecialization FA μ) :
    (reesSpecializationEquivOfImageEq e he μ x : B) = e x.1 := by rfl

@[simp]
theorem coe_reesSpecializationEquivOfImageEq_symm
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : ∀ n : ℕ, e '' (FA n : Set A) = (FB n : Set B)) (μ : R)
    (y : reesSpecialization FB μ) :
    ((reesSpecializationEquivOfImageEq e he μ).symm y : A) = e.symm y.1 := by rfl

end ReesSpecializationImageEquiv

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Over a Noetherian commutative ring `R`, `AssociatedGraded (polyDegreeFiltration R)` is
Noetherian. -/
theorem isNoetherianRing_associatedGraded_polyDegreeFiltration (R : Type*) [CommRing R]
    [IsNoetherianRing R] :
    IsNoetherianRing (AssociatedGraded (polyDegreeFiltration R)) := by
  have hX : (Polynomial.X : R[X]) ∈ polyDegreeFiltration R 1 :=
    (mem_polyDegreeFiltration_iff R).mpr Polynomial.degree_X_le
  let φ : R[X] →ₐ[R] AssociatedGraded (polyDegreeFiltration R) :=
    Polynomial.aeval (symbol (polyDegreeFiltration R) 1 ⟨Polynomial.X, hX⟩)
  have hpow : ∀ n : ℕ, (symbol (polyDegreeFiltration R) 1 ⟨Polynomial.X, hX⟩) ^ n =
      symbol (polyDegreeFiltration R) n ⟨Polynomial.X ^ n,
        (mem_polyDegreeFiltration_iff R).mpr (Polynomial.degree_X_pow_le n)⟩ := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, ← symbol_one (polyDegreeFiltration R)]
      exact congrArg (symbol _ 0) (Subtype.ext (pow_zero Polynomial.X).symm)
    | succ n ih =>
      rw [pow_succ, ih, symbol_mul_symbol]
      exact congrArg (symbol _ (n + 1)) (Subtype.ext (pow_succ Polynomial.X n).symm)
  refine isNoetherianRing_of_surjective R[X] _ φ.toRingHom fun u ↦ ?_
  induction u using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hx hy =>
    rcases hx with ⟨p, rfl⟩; rcases hy with ⟨q, rfl⟩; exact ⟨p + q, map_add _ p q⟩
  | of n w =>
    obtain ⟨p, rfl⟩ := principalSymbol_surjective (polyDegreeFiltration R) n w
    refine ⟨Polynomial.monomial n (p.1.coeff n), ?_⟩
    change Polynomial.aeval _ (Polynomial.monomial n (p.1.coeff n)) =
      symbol (polyDegreeFiltration R) n p
    rw [Polynomial.aeval_monomial, hpow, ← Algebra.smul_def, ← map_smul, ← sub_eq_zero,
      ← map_sub, symbol_eq_zero_iff]
    cases n with
    | zero =>
      rw [prev_zero, Submodule.mem_bot]
      have hpeq := Polynomial.eq_C_of_degree_le_zero ((mem_polyDegreeFiltration_iff R).mp p.2)
      change p.1.coeff 0 • (Polynomial.X : R[X]) ^ 0 - p.1 = 0
      rw [pow_zero, Polynomial.smul_eq_C_mul, mul_one, ← hpeq, sub_self]
    | succ k =>
      rw [prev_succ, mem_polyDegreeFiltration_iff]
      change (p.1.coeff (k + 1) • (Polynomial.X : R[X]) ^ (k + 1) - p.1).degree ≤ k
      rw [Polynomial.degree_le_iff_coeff_zero]; intro m hm
      rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow]
      by_cases hmk : m = k + 1
      · subst hmk; simp
      · have hgt : (k + 1 : WithBot ℕ) < m := by
          have hlt : k < m := Nat.cast_lt.mp hm; exact_mod_cast (by omega : k + 1 < m)
        simp [hmk, Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_le_of_lt ((mem_polyDegreeFiltration_iff R).mp p.2) hgt)]

/-- Positive regularity witness: `2 : ℤ` is scalar-regular on
`AssociatedGraded (polyDegreeFiltration ℤ)`. -/
theorem isSMulRegular_associatedGraded_polyDegreeFiltration_int_two :
    IsSMulRegular (AssociatedGraded (polyDegreeFiltration ℤ)) (2 : ℤ) := by
  rw [isSMulRegular_associatedGraded_iff]; intro d p _ h2p
  cases d with
  | zero =>
    rw [prev_zero, Submodule.mem_bot] at h2p ⊢; ext k
    have hc := congrArg (fun q : ℤ[X] ↦ q.coeff k) h2p
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero] at hc ⊢; omega
  | succ k =>
    rw [prev_succ, mem_polyDegreeFiltration_iff, Polynomial.degree_le_iff_coeff_zero] at h2p ⊢
    intro m hm; have hc := h2p m hm
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc; omega

/-- Positive example on `(ℤ[X], polyDegreeFiltration ℤ)` at `μ = 2`: regularity, graded
isomorphism, and left Noetherianity of `reesSpecialization`. -/
theorem isNoetherianRing_reesSpecialization_polyDegreeFiltration_int_two :
    IsSMulRegular (AssociatedGraded (polyDegreeFiltration ℤ)) (2 : ℤ) ∧
      Nonempty (AssociatedGraded (polyDegreeFiltration ℤ) ≃ₐ[ℤ]
        AssociatedGraded (reesSpecializationFiltration (polyDegreeFiltration ℤ) 2)) ∧
      IsNoetherianRing (reesSpecialization (polyDegreeFiltration ℤ) 2) := by
  have hreg := isSMulRegular_associatedGraded_polyDegreeFiltration_int_two
  have : IsNoetherianRing (AssociatedGraded (polyDegreeFiltration ℤ)) :=
    isNoetherianRing_associatedGraded_polyDegreeFiltration ℤ
  exact ⟨hreg, ⟨associatedGradedReesSpecializationEquiv (polyDegreeFiltration ℤ) 2 hreg⟩,
    isNoetherianRing_reesSpecialization (polyDegreeFiltration ℤ) hreg⟩

/-- Negative example on `(ℤ[X], polyDegreeFiltration ℤ)` at `μ = 0`: `0` fails regularity on
`AssociatedGraded`, whose degree-`1` piece is nontrivial while the specialization's collapses. -/
theorem not_isSMulRegular_polyDegreeFiltration_int_zero :
    ¬ IsSMulRegular (AssociatedGraded (polyDegreeFiltration ℤ)) (0 : ℤ) ∧
      Nontrivial (GradedPiece (polyDegreeFiltration ℤ) 1) ∧
      Subsingleton (GradedPiece (reesSpecializationFiltration (polyDegreeFiltration ℤ) 0) 1) := by
  have hX1 : (Polynomial.X : ℤ[X]) ∈ polyDegreeFiltration ℤ 1 :=
    (mem_polyDegreeFiltration_iff ℤ).mpr Polynomial.degree_X_le
  have hX_not_prev : (Polynomial.X : ℤ[X]) ∉ prev (polyDegreeFiltration ℤ) 1 := by
    rw [prev_succ, mem_polyDegreeFiltration_iff, Polynomial.degree_X]; simp
  refine ⟨fun hreg ↦ hX_not_prev ((isSMulRegular_associatedGraded_iff _ 0).mp hreg 1 hX1
      (by rw [zero_smul]; exact (prev _ 1).zero_mem)),
    ⟨⟨principalSymbol (polyDegreeFiltration ℤ) 1 ⟨Polynomial.X, hX1⟩, 0,
      mt (principalSymbol_eq_zero_iff (polyDegreeFiltration ℤ) _).mp hX_not_prev⟩⟩,
    ⟨fun u v ↦ ?_⟩⟩
  have hzero : ∀ w : GradedPiece (reesSpecializationFiltration (polyDegreeFiltration ℤ) 0) 1,
      w = 0 := fun w ↦ by
    obtain ⟨x, rfl⟩ := principalSymbol_surjective
      (reesSpecializationFiltration (polyDegreeFiltration ℤ) 0) 1 w
    rw [principalSymbol_eq_zero_iff, prev_succ, mem_reesSpecializationFiltration_iff]
    obtain ⟨a, ha, hax⟩ :=
      (mem_sum_smul_pow_iff (polyDegreeFiltration ℤ) 0 1 (x.1 : ℤ[X])).mp x.2
    rw [hax, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul]
    change ∑ i ∈ Finset.range (1 + 1), (0 : ℤ) ^ i • a i ∈ polyDegreeFiltration ℤ 0
    simpa [Finset.sum_range_succ] using ha 0 (Nat.zero_le 1)
  rw [hzero u, hzero v]

end Witnesses

end PaperLib.RingTheory.FilteredAlgebra
