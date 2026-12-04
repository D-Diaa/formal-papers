module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.FiniteFieldIncidence.IsoscelesPillar
import PaperLib.Combinatorics.PlanarDistance.BisectorEnergy
import PaperLib.Combinatorics.PlanarDistance.Circle
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Pinned Distance Sets, the Iosevich–Rudnev Conjecture, and Planar Incidence Pillars

This module develops quadratic distance sets, pinned distance sets, and pinned distance
multiplicities on `Fin d → F`, proves the `(d + 1) / 2` distance and pinned distance theorems of
Iosevich–Rudnev and Chapman–Erdoğan–Hart–Iosevich–Koh under standard Lean axioms, formulates
the open Iosevich–Rudnev distance conjecture as a `Prop` predicate, proves the
Hanson–Lund–Roche-Newton `4 / 3` planar pinned distance theorem under standard Lean axioms via
perpendicular bisector energy, and derives the prime-field `5 / 4` planar pinned distance theorem
of Murphy–Petridis–Pham–Rudnev–Stevens as a `@[megatheorem_corollary]` from
`FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`.
Characteristic-`2` sharpness counterexamples live in
`PaperLib.Combinatorics.Additive.FiniteFieldDistance.CharTwoSharpness`.

## Main declarations

- **Quadratic distance sets, pinned distance sets, and Cauchy–Schwarz bounds**:
  - `PaperLib.FiniteFieldDistance.quadDistSet`, `PaperLib.FiniteFieldDistance.pinnedDistSet`,
    `PaperLib.FiniteFieldDistance.pinnedDistCount`: quadratic distance set `Δ(E)`, `y`-pinned
    distance set `Δ_y(E)`, and pinned multiplicity `ν_y(t) = N_t(E, {y})`, with membership,
    subset, ring isomorphism invariance, fiber-sum (`sum_pinnedDistCount_eq_card`), and
    Cauchy–Schwarz lower bounds (`card_sq_le_card_pinnedDistSet_mul_sum_sq`,
    `card_pow_four_le_card_quadDistSet_mul_sum_sq`).
- **`(d + 1) / 2` distance and pinned distance theorems** (under standard Lean axioms):
  - `PaperLib.FiniteFieldDistance.sum_distCount_sq_le`,
    `PaperLib.FiniteFieldDistance.iosevich_rudnev_card_quadDistSet_ge`,
    `PaperLib.FiniteFieldDistance.iosevich_rudnev_card_quadDistSet_ge_half`: Iosevich–Rudnev
    `(d + 1) / 2` distance set lower bounds.
  - `PaperLib.FiniteFieldDistance.sum_univ_pinnedDistCount_sub_sq_eq`,
    `PaperLib.FiniteFieldDistance.sum_univ_pinnedDistCount_sq_eq`,
    `PaperLib.FiniteFieldDistance.sum_pinnedDistCount_sub_sq_le`,
    `PaperLib.FiniteFieldDistance.sum_pinnedDistCount_sq_le`,
    `PaperLib.FiniteFieldDistance.cehik_exists_subset_pinnedDistSet_ge`,
    `PaperLib.FiniteFieldDistance.cehik_exists_subset_pinnedDistSet_ge_quarter`: exact space-wide
    pinned second-moment identity, restricted variance bounds, and the
    Chapman–Erdoğan–Hart–Iosevich–Koh `(d + 1) / 2` pinned distance theorem.
- **Canonical open conjecture**:
  - `PaperLib.FiniteFieldDistance.IosevichRudnevConjecture`,
    `PaperLib.FiniteFieldDistance.iosevichRudnevConjecture_def`,
    `PaperLib.FiniteFieldDistance.iosevichRudnevConjecture_iff`,
    `PaperLib.FiniteFieldDistance.IosevichRudnevConjecture.card_quadDistSet_ge`: open `d / 2`
    distance conjecture of Iosevich–Rudnev and Hart–Iosevich–Koh–Rudnev and its
    universe-polymorphic specialization.
- **Planar `4 / 3` and prime-field `5 / 4` pinned distance theorems**:
  - `PaperLib.FiniteFieldDistance.hanson_lund_rocheNewton_planar_pinned`,
    `PaperLib.FiniteFieldDistance.hanson_lund_rocheNewton_exists_pin`: Hanson–Lund–Roche-Newton
    `4 / 3` planar pinned distance theorem over odd-characteristic finite fields and its
    single-pin / full distance set corollary (proved under standard Lean axioms via bisector
    energy).
  - `PaperLib.FiniteFieldDistance.murphy_petridis_pham_rudnev_stevenson_prime_pinned`,
    `PaperLib.FiniteFieldDistance.murphy_petridis_pham_rudnev_stevenson_of_card_eq_prime`,
    `PaperLib.FiniteFieldDistance.murphy_petridis_pham_rudnev_stevenson_sup_ge`:
    Murphy–Petridis–Pham–Rudnev–Stevens (`J. Lond. Math. Soc.` (2) **105** (2022), no. 1, 469–499;
    cited as Stevenson in some later surveys) `5 / 4` prime-field planar pinned distance theorem
    (`@[megatheorem_corollary]` derived from
    `FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`) and its
    transfers to arbitrary finite fields of prime cardinality.
-/

public section

namespace PaperLib.FiniteFieldDistance

/-! ### Quadratic distance sets, pinned distance sets, and Cauchy–Schwarz bounds -/

section PinnedDefs

variable {F : Type*} [CommRing F] {d : ℕ}

/-- The quadratic distance set `Δ(E) = {‖x - y‖² : x, y ∈ E}` of a finite point set
`E : Finset (Fin d → F)`. -/
@[expose]
def quadDistSet [DecidableEq F] (E : Finset (Fin d → F)) : Finset F :=
  (E ×ˢ E).image (fun p ↦ quadNormSq (p.1 - p.2))

/-- The `y`-pinned quadratic distance set `Δ_y(E) = {‖x - y‖² : x ∈ E}` of a finite point set
`E : Finset (Fin d → F)` from a pin `y : Fin d → F`. -/
@[expose]
def pinnedDistSet [DecidableEq F] (y : Fin d → F) (E : Finset (Fin d → F)) : Finset F :=
  E.image (fun x ↦ quadNormSq (x - y))

/-- The `y`-pinned distance multiplicity `ν_y(t) = |{x ∈ E : ‖x - y‖² = t}|` at quadratic
radius `t : F`. -/
@[expose]
def pinnedDistCount [DecidableEq F] (y : Fin d → F) (t : F) (E : Finset (Fin d → F)) : ℕ :=
  (E.filter (fun x ↦ quadNormSq (x - y) = t)).card

theorem quadDistSet_def [DecidableEq F] (E : Finset (Fin d → F)) :
    quadDistSet E = (E ×ˢ E).image (fun p ↦ quadNormSq (p.1 - p.2)) := rfl

theorem pinnedDistSet_def [DecidableEq F] (y : Fin d → F) (E : Finset (Fin d → F)) :
    pinnedDistSet y E = E.image (fun x ↦ quadNormSq (x - y)) := rfl

theorem pinnedDistCount_def [DecidableEq F] (y : Fin d → F) (t : F)
    (E : Finset (Fin d → F)) :
    pinnedDistCount y t E = (E.filter (fun x ↦ quadNormSq (x - y) = t)).card := rfl

@[grind =]
theorem mem_quadDistSet_iff [DecidableEq F] {E : Finset (Fin d → F)} {t : F} :
    t ∈ quadDistSet E ↔ ∃ x ∈ E, ∃ y ∈ E, quadNormSq (x - y) = t := by
  simp only [quadDistSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩⟩

@[grind =]
theorem mem_pinnedDistSet_iff [DecidableEq F] {y : Fin d → F} {E : Finset (Fin d → F)} {t : F} :
    t ∈ pinnedDistSet y E ↔ ∃ x ∈ E, quadNormSq (x - y) = t := by
  simp [pinnedDistSet_def]

@[simp]
theorem quadDistSet_empty [DecidableEq F] :
    quadDistSet (∅ : Finset (Fin d → F)) = ∅ := by
  simp [quadDistSet_def]

@[simp]
theorem pinnedDistSet_empty [DecidableEq F] (y : Fin d → F) :
    pinnedDistSet y (∅ : Finset (Fin d → F)) = ∅ := by
  simp [pinnedDistSet_def]

@[simp]
theorem pinnedDistCount_empty [DecidableEq F] (y : Fin d → F) (t : F) :
    pinnedDistCount y t (∅ : Finset (Fin d → F)) = 0 := by
  simp [pinnedDistCount_def]

/-- Any nonempty finite point set `E` realizes `0` in `quadDistSet E`. -/
theorem zero_mem_quadDistSet_of_nonempty [DecidableEq F] {E : Finset (Fin d → F)}
    (hE : E.Nonempty) : (0 : F) ∈ quadDistSet E := by
  obtain ⟨x, hx⟩ := hE
  exact mem_quadDistSet_iff.mpr ⟨x, hx, x, hx, by simp⟩

/-- Monotonicity of `quadDistSet` with respect to set inclusion. -/
theorem quadDistSet_mono [DecidableEq F] {E₁ E₂ : Finset (Fin d → F)} (h : E₁ ⊆ E₂) :
    quadDistSet E₁ ⊆ quadDistSet E₂ :=
  Finset.image_subset_image (Finset.product_subset_product h h)

/-- Monotonicity of `pinnedDistSet` with respect to set inclusion. -/
theorem pinnedDistSet_mono [DecidableEq F] (y : Fin d → F) {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) : pinnedDistSet y E₁ ⊆ pinnedDistSet y E₂ :=
  Finset.image_subset_image h

/-- When `y ∈ E`, the `y`-pinned distance set is contained in `quadDistSet E`. -/
theorem pinnedDistSet_subset_quadDistSet [DecidableEq F] {y : Fin d → F}
    {E : Finset (Fin d → F)} (hy : y ∈ E) :
    pinnedDistSet y E ⊆ quadDistSet E := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_pinnedDistSet_iff.mp ht
  exact mem_quadDistSet_iff.mpr ⟨x, hx, y, hy, rfl⟩

/-- For any point `y : Fin d → F` (not necessarily in `E`), `pinnedDistSet y E` is contained in
`quadDistSet (insert y E)`. -/
theorem pinnedDistSet_subset_quadDistSet_insert [DecidableEq F] (y : Fin d → F)
    (E : Finset (Fin d → F)) :
    pinnedDistSet y E ⊆ quadDistSet (insert y E) := by
  classical
  exact (pinnedDistSet_mono y (Finset.subset_insert y E)).trans
    (pinnedDistSet_subset_quadDistSet (Finset.mem_insert_self y E))

/-- When `y ∈ E`, `|pinnedDistSet y E| ≤ |quadDistSet E|`. -/
theorem card_pinnedDistSet_le_card_quadDistSet [DecidableEq F] {y : Fin d → F}
    {E : Finset (Fin d → F)} (hy : y ∈ E) :
    (pinnedDistSet y E).card ≤ (quadDistSet E).card :=
  Finset.card_le_card (pinnedDistSet_subset_quadDistSet hy)

/-- For any point `y : Fin d → F`, `|pinnedDistSet y E| ≤ |quadDistSet (insert y E)|`. -/
theorem card_pinnedDistSet_le_card_quadDistSet_insert [DecidableEq F] (y : Fin d → F)
    (E : Finset (Fin d → F)) :
    (pinnedDistSet y E).card ≤ (quadDistSet (insert y E)).card :=
  Finset.card_le_card (pinnedDistSet_subset_quadDistSet_insert y E)

/-- `pinnedDistCount y t E` agrees with the bipartite distance count `distCount t E {y}`. -/
theorem pinnedDistCount_eq_distCount_singleton [DecidableEq F] (y : Fin d → F) (t : F)
    (E : Finset (Fin d → F)) :
    pinnedDistCount y t E = distCount t E {y} := by
  classical
  rw [distCount_comm, distCount_eq_sum_card_filter, Finset.sum_singleton, pinnedDistCount_def]
  congr 1
  ext x
  simp [quadNormSq_sub_comm]

/-- `pinnedDistCount y t E` is positive if and only if `t ∈ pinnedDistSet y E`. -/
theorem pinnedDistCount_pos_iff [DecidableEq F] {y : Fin d → F} {t : F}
    {E : Finset (Fin d → F)} :
    0 < pinnedDistCount y t E ↔ t ∈ pinnedDistSet y E := by
  rw [pinnedDistCount_def, Finset.card_pos, Finset.filter_nonempty_iff, mem_pinnedDistSet_iff]

/-- If `t ∉ pinnedDistSet y E`, then `pinnedDistCount y t E = 0`. -/
theorem pinnedDistCount_eq_zero_of_notMem [DecidableEq F] {y : Fin d → F} {t : F}
    {E : Finset (Fin d → F)} (ht : t ∉ pinnedDistSet y E) :
    pinnedDistCount y t E = 0 :=
  Nat.eq_zero_of_not_pos fun hpos ↦ ht (pinnedDistCount_pos_iff.mp hpos)

/-- If `t ∉ quadDistSet E`, then `distCount t E E = 0`. -/
theorem distCount_eq_zero_of_notMem_quadDistSet [DecidableEq F] {t : F}
    {E : Finset (Fin d → F)} (ht : t ∉ quadDistSet E) :
    distCount t E E = 0 := by
  rw [distCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_distPairs_iff] at hp
  exact ht (mem_quadDistSet_iff.mpr ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2⟩)

/-- Summing `pinnedDistCount y t E` over `t ∈ pinnedDistSet y E` recovers `E.card`. -/
theorem sum_pinnedDistCount_pinnedDistSet [DecidableEq F] (y : Fin d → F)
    (E : Finset (Fin d → F)) :
    ∑ t ∈ pinnedDistSet y E, pinnedDistCount y t E = E.card := by
  simp only [pinnedDistCount_def, pinnedDistSet_def]
  exact (Finset.card_eq_sum_card_image (fun x ↦ quadNormSq (x - y)) E).symm

/-- Over a finite commutative ring `F`, summing `pinnedDistCount y t E` over all `t : F` equals
`E.card`. -/
theorem sum_pinnedDistCount_eq_card [Fintype F] [DecidableEq F] (y : Fin d → F)
    (E : Finset (Fin d → F)) :
    ∑ t : F, pinnedDistCount y t E = E.card := by
  classical
  simp [pinnedDistCount_eq_distCount_singleton, sum_distCount_eq_mul]

/-- **Cauchy–Schwarz lower bound for `pinnedDistSet`**:
`|E|² ≤ |pinnedDistSet y E| * ∑ t : F, (pinnedDistCount y t E)²`. -/
theorem card_sq_le_card_pinnedDistSet_mul_sum_sq [Fintype F] [DecidableEq F] (y : Fin d → F)
    (E : Finset (Fin d → F)) :
    (E.card : ℝ) ^ 2 ≤
      ((pinnedDistSet y E).card : ℝ) * ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2 := by
  have hsum : (E.card : ℝ) = ∑ t ∈ pinnedDistSet y E, (1 : ℝ) * (pinnedDistCount y t E : ℝ) := by
    simp [← Nat.cast_sum, sum_pinnedDistCount_pinnedDistSet]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (pinnedDistSet y E)
    (fun _ ↦ (1 : ℝ)) (fun t ↦ (pinnedDistCount y t E : ℝ))
  have hsub : ∑ t ∈ pinnedDistSet y E, (pinnedDistCount y t E : ℝ) ^ 2 ≤
      ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  rw [hsum]
  refine hcs.trans ?_
  have h1 : ∑ _ ∈ pinnedDistSet y E, (1 : ℝ) ^ 2 = ((pinnedDistSet y E).card : ℝ) := by simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)

/-- **Cauchy–Schwarz lower bound for `quadDistSet`**:
`|E|⁴ ≤ |quadDistSet E| * ∑ t : F, (distCount t E E)²`. -/
theorem card_pow_four_le_card_quadDistSet_mul_sum_sq [Fintype F] [DecidableEq F]
    (E : Finset (Fin d → F)) :
    (E.card : ℝ) ^ 4 ≤
      ((quadDistSet E).card : ℝ) * ∑ t : F, (distCount t E E : ℝ) ^ 2 := by
  have hsum_all : ∑ t : F, (distCount t E E : ℝ) = (E.card : ℝ) ^ 2 := by
    have h := sum_distCount_eq_mul E E
    exact_mod_cast h.trans (sq E.card).symm
  have hsum_supp : ∑ t ∈ quadDistSet E, (1 : ℝ) * (distCount t E E : ℝ) = (E.card : ℝ) ^ 2 := by
    rw [← hsum_all]
    simp only [one_mul]
    exact Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
      rw [distCount_eq_zero_of_notMem_quadDistSet ht, Nat.cast_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (quadDistSet E)
    (fun _ ↦ (1 : ℝ)) (fun t ↦ (distCount t E E : ℝ))
  have hsub : ∑ t ∈ quadDistSet E, (distCount t E E : ℝ) ^ 2 ≤
      ∑ t : F, (distCount t E E : ℝ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hpow : (E.card : ℝ) ^ 4 = ((E.card : ℝ) ^ 2) ^ 2 := by ring
  rw [hpow, ← hsum_supp]
  refine hcs.trans ?_
  have h1 : ∑ _ ∈ quadDistSet E, (1 : ℝ) ^ 2 = ((quadDistSet E).card : ℝ) := by simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)

/-- Coordinatewise image induced by a ring equivalence `φ : F ≃+* K` preserves the cardinality
of `quadDistSet`. -/
theorem card_quadDistSet_image_ringEquiv {K : Type*} [CommRing K] [DecidableEq F] [DecidableEq K]
    (φ : F ≃+* K) (E : Finset (Fin d → F)) :
    (quadDistSet (E.image (fun x i ↦ φ (x i)))).card = (quadDistSet E).card := by
  let f : (Fin d → F) → (Fin d → K) := fun x i ↦ φ (x i)
  have hnorm (x y : Fin d → F) : quadNormSq (f x - f y) = φ (quadNormSq (x - y)) := by
    simp [f, quadNormSq_def, map_sum, map_pow, map_sub]
  have himg : quadDistSet (E.image f) = (quadDistSet E).image φ := by
    ext u
    simp only [mem_quadDistSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨quadNormSq (x - y), ⟨x, hx, y, hy, rfl⟩, (hnorm x y).symm⟩
    · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hnorm x y⟩
  rw [himg, Finset.card_image_of_injective _ φ.injective]

/-- Coordinatewise image induced by a ring equivalence `φ : F ≃+* K` preserves the cardinality
of `pinnedDistSet`. -/
theorem card_pinnedDistSet_image_ringEquiv {K : Type*} [CommRing K] [DecidableEq F] [DecidableEq K]
    (φ : F ≃+* K) (y : Fin d → F) (E : Finset (Fin d → F)) :
    (pinnedDistSet (fun i ↦ φ (y i)) (E.image (fun x i ↦ φ (x i)))).card =
      (pinnedDistSet y E).card := by
  let f : (Fin d → F) → (Fin d → K) := fun x i ↦ φ (x i)
  have hnorm (x : Fin d → F) : quadNormSq (f x - f y) = φ (quadNormSq (x - y)) := by
    simp [f, quadNormSq_def, map_sum, map_pow, map_sub]
  have himg : pinnedDistSet (f y) (E.image f) = (pinnedDistSet y E).image φ := by
    ext u
    simp only [mem_pinnedDistSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨quadNormSq (x - y), ⟨x, hx, rfl⟩, (hnorm x).symm⟩
    · rintro ⟨t, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, hnorm x⟩
  change (pinnedDistSet (f y) (E.image f)).card = (pinnedDistSet y E).card
  rw [himg, Finset.card_image_of_injective _ φ.injective]

end PinnedDefs

/-! ### `(d + 1) / 2` distance and pinned distance theorems (under standard Lean axioms) -/

section IosevichRudnevAndCEHIK

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [DecidableEq F] in
private lemma sum_sub_mean_sq_eq (f : F → ℝ) {S : ℝ} (hS : ∑ t : F, f t = S) :
    ∑ t : F, (f t - S / (Fintype.card F : ℝ)) ^ 2 =
      (∑ t : F, f t ^ 2) - S ^ 2 / (Fintype.card F : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp (t : F) : (f t - S / q) ^ 2 = f t ^ 2 - 2 * (S / q) * f t + (S / q) ^ 2 := by ring
  calc ∑ t : F, (f t - S / q) ^ 2
      = ∑ t : F, (f t ^ 2 - 2 * (S / q) * f t + (S / q) ^ 2) :=
        Finset.sum_congr rfl fun t _ ↦ hexp t
    _ = (∑ t : F, f t ^ 2) - 2 * (S / q) * (∑ t : F, f t) +
          ∑ _ : F, (S / q) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ t : F, f t ^ 2) - 2 * (S / q) * S + q * (S / q) ^ 2 := by
        rw [hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (∑ t : F, f t ^ 2) - S ^ 2 / q := by
        field_simp [hq]
        ring

/-- Second-moment upper bound for `distCount t E E` over a finite field of odd characteristic:
`∑ t : F, N_t(E, E)² ≤ |E|⁴ / |F| + ((|F| - 1) / |F|) * |F| ^ d * |E|²`. -/
theorem sum_distCount_sq_le (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) :
    ∑ t : F, (distCount t E E : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ d *
          (E.card : ℝ) ^ 2 := by
  have hS : ∑ t : F, (distCount t E E : ℝ) = (E.card : ℝ) ^ 2 := by
    have h := sum_distCount_eq_mul E E
    exact_mod_cast h.trans (sq E.card).symm
  have hvar := sum_distCount_sub_sq_le hF d E E
  rw [← sq (E.card : ℝ)] at hvar
  have hid := sum_sub_mean_sq_eq (fun t : F ↦ (distCount t E E : ℝ)) hS
  rw [show ((E.card : ℝ) ^ 2) ^ 2 = (E.card : ℝ) ^ 4 by ring] at hid
  linarith

omit [Field F] [Fintype F] [DecidableEq F] in
private lemma pow_d_le_div_of_rpow_le {q : ℝ} (hq : 0 < q) {C : ℝ} (hC : 0 < C) {m : ℝ}
    (hm : C * q ^ (((d : ℝ) + 1) / 2) ≤ m) :
    0 < m ∧ q ^ d ≤ m ^ 2 / (C ^ 2 * q) := by
  have hrpow_pos : 0 < q ^ (((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hq _
  have hm_pos : 0 < m := lt_of_lt_of_le (mul_pos hC hrpow_pos) hm
  refine ⟨hm_pos, ?_⟩
  have hsq : (C * q ^ (((d : ℝ) + 1) / 2)) ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm 2
  have hrpow_sq : (q ^ (((d : ℝ) + 1) / 2)) ^ 2 = q ^ d * q := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq.le]
    have hexp : ((d : ℝ) + 1) / 2 * (2 : ℕ) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_succ]
  rw [mul_pow, hrpow_sq] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Iosevich–Rudnev `(d + 1) / 2` distance theorem** (Iosevich and Rudnev, *Trans. Amer. Math.
Soc.* **359** (2007), 6127–6142): over a finite field `F` of odd characteristic, if `C > 0` and
`C * |F| ^ ((d + 1) / 2) ≤ |E|`, then `(C² / (C² + 1)) * |F| ≤ |quadDistSet E|`. -/
theorem iosevich_rudnev_card_quadDistSet_ge (hF : ringChar F ≠ 2) {C : ℝ} (hC : 0 < C)
    (E : Finset (Fin d → F))
    (hE : C * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (C ^ 2 / (C ^ 2 + 1)) * (Fintype.card F : ℝ) ≤ ((quadDistSet E).card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hEm_pos, hqd⟩ := pow_d_le_div_of_rpow_le (d := d) hq hC hE
  have hfrac : (q - 1) / q ≤ 1 := by
    rw [div_le_one hq]
    linarith
  have hsum_le : ∑ t : F, (distCount t E E : ℝ) ^ 2 ≤
      ((C ^ 2 + 1) / C ^ 2) * ((E.card : ℝ) ^ 4 / q) := by
    calc ∑ t : F, (distCount t E E : ℝ) ^ 2
        ≤ (E.card : ℝ) ^ 4 / q + (q - 1) / q * q ^ d * (E.card : ℝ) ^ 2 :=
          sum_distCount_sq_le hF E
      _ ≤ (E.card : ℝ) ^ 4 / q + 1 * q ^ d * (E.card : ℝ) ^ 2 := by gcongr
      _ = (E.card : ℝ) ^ 4 / q + q ^ d * (E.card : ℝ) ^ 2 := by ring
      _ ≤ (E.card : ℝ) ^ 4 / q + ((E.card : ℝ) ^ 2 / (C ^ 2 * q)) * (E.card : ℝ) ^ 2 := by gcongr
      _ = ((C ^ 2 + 1) / C ^ 2) * ((E.card : ℝ) ^ 4 / q) := by
          field_simp [hC.ne', hq.ne']
  have hcs := card_pow_four_le_card_quadDistSet_mul_sum_sq E
  have hcomb : (E.card : ℝ) ^ 4 ≤
      ((quadDistSet E).card : ℝ) * (((C ^ 2 + 1) / C ^ 2) * ((E.card : ℝ) ^ 4 / q)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
  have hE4_pos : 0 < (E.card : ℝ) ^ 4 := pow_pos hEm_pos 4
  have hC1_pos : 0 < C ^ 2 + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hC1_pos]
  have hmul : (C ^ 2 * q) * (E.card : ℝ) ^ 4 ≤
      (((quadDistSet E).card : ℝ) * (C ^ 2 + 1)) * (E.card : ℝ) ^ 4 := by
    have hqC : 0 < C ^ 2 * q := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcomb hqC.le
    have h2 : (C ^ 2 * q) *
        (((quadDistSet E).card : ℝ) * (((C ^ 2 + 1) / C ^ 2) * ((E.card : ℝ) ^ 4 / q))) =
        (((quadDistSet E).card : ℝ) * (C ^ 2 + 1)) * (E.card : ℝ) ^ 4 := by
      field_simp [hC.ne', hq.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hE4_pos

/-- Special case `C = 1` of the Iosevich–Rudnev `(d + 1) / 2` distance theorem: if
`|F| ^ ((d + 1) / 2) ≤ |E|`, then `|F| / 2 ≤ |quadDistSet E|`. -/
theorem iosevich_rudnev_card_quadDistSet_ge_half (hF : ringChar F ≠ 2)
    (E : Finset (Fin d → F))
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (Fintype.card F : ℝ) / 2 ≤ ((quadDistSet E).card : ℝ) := by
  have h := iosevich_rudnev_card_quadDistSet_ge hF zero_lt_one E (by simpa using hE)
  linarith

omit [DecidableEq F] in
private lemma vecFourier_sum_mul_addChar {e : AddChar F ℂ} (he : e.IsPrimitive)
    (h : (Fin d → F) → ℂ) (k : Fin d → F) :
    vecFourier e (fun y ↦ ∑ m : Fin d → F, e (m ⬝ᵥ y) * h m) k = h k := by
  classical
  have hqd : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [vecFourier_def]
  have hsw : ∑ y : Fin d → F, (∑ m : Fin d → F, e (m ⬝ᵥ y) * h m) * e (-(y ⬝ᵥ k)) =
      ∑ m : Fin d → F, h m * ∑ y : Fin d → F, e (y ⬝ᵥ (m - k)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dotProduct_sub, sub_eq_add_neg, e.map_add_eq_mul, dotProduct_comm m y]
    ring
  rw [hsw]
  simp_rw [sum_addChar_dotProduct_eq_ite he]
  have hsum : ∑ m : Fin d → F, h m * (if m - k = 0 then (Fintype.card F : ℂ) ^ d else 0) =
      h k * (Fintype.card F : ℂ) ^ d := by
    simp [sub_eq_zero]
  rw [hsum, mul_comm (h k), ← mul_assoc, inv_mul_cancel₀ hqd, one_mul]

/-- **Exact space-wide pinned distance variance identity**: over a finite field `F` of odd
characteristic, summing `(pinnedDistCount y t E - |E| / |F|)²` over all pins `y : Fin d → F` and
all radii `t : F` equals `((|F| - 1) / |F|) * |F| ^ d * |E|`. -/
theorem sum_univ_pinnedDistCount_sub_sq_eq (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) :
    ∑ y : Fin d → F, ∑ t : F,
        ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 =
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ d *
        (E.card : ℝ) := by
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsingle (y m : Fin d → F) :
      vecFourier e (finsetIndicator ({y} : Finset (Fin d → F))) m =
        ((Fintype.card F : ℂ) ^ d)⁻¹ * e (-(y ⬝ᵥ m)) := by
    simp [vecFourier_def, finsetIndicator_apply]
  have ht_id (t : F) :
      ∑ y : Fin d → F, ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q) ^ 2 =
        q ^ (3 * d) * ∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ‖sphereFourierDeviation d e t (-m)‖ ^ 2 := by
    let g : (Fin d → F) → ℂ := fun y ↦
      ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q : ℝ)
    let h : (Fin d → F) → ℂ := fun m ↦
      (Fintype.card F : ℂ) ^ d * vecFourier e (finsetIndicator E) m *
        sphereFourierDeviation d e t (-m)
    have hg_eq (y : Fin d → F) : g y = ∑ m : Fin d → F, e (m ⬝ᵥ y) * h m := by
      have hd_eq := distCount_sub_eq_fourier_sum hF he d t E {y}
      rw [← pinnedDistCount_eq_distCount_singleton, Finset.card_singleton, Nat.cast_one,
        mul_one] at hd_eq
      have hd_cast : g y = (Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m : Fin d → F,
            vecFourier e (finsetIndicator E) (-m) *
              vecFourier e (finsetIndicator ({y} : Finset (Fin d → F))) m *
              sphereFourierDeviation d e t m := by
        simpa [g, q] using hd_eq
      rw [hd_cast]
      have hre : ∑ m : Fin d → F,
            vecFourier e (finsetIndicator E) (-m) *
              vecFourier e (finsetIndicator ({y} : Finset (Fin d → F))) m *
              sphereFourierDeviation d e t m =
          ∑ m : Fin d → F,
            vecFourier e (finsetIndicator E) m *
              (((Fintype.card F : ℂ) ^ d)⁻¹ * e (m ⬝ᵥ y)) *
              sphereFourierDeviation d e t (-m) := by
        refine (Fintype.sum_equiv (Equiv.neg (Fin d → F)) _ _ fun m ↦ ?_).symm
        simp only [Equiv.neg_apply, neg_neg, hsingle y (-m), dotProduct_neg, dotProduct_comm y m]
      rw [hre, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [h, two_mul, pow_add]
      field_simp [hqC]
    have hgh : vecFourier e g = h := by
      ext k
      rw [show g = fun y ↦ ∑ m : Fin d → F, e (m ⬝ᵥ y) * h m from funext hg_eq,
        vecFourier_sum_mul_addChar he h k]
    have hparseval := sum_norm_vecFourier_sq he g
    rw [hgh] at hparseval
    have hnorm_g (y : Fin d → F) :
        ‖g y‖ ^ 2 = ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q) ^ 2 := by
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm_h (m : Fin d → F) :
        ‖h m‖ ^ 2 = q ^ (2 * d) *
          (‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ‖sphereFourierDeviation d e t (-m)‖ ^ 2) := by
      simp only [h, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul, q]
      ring
    simp_rw [hnorm_g, hnorm_h] at hparseval
    have hqd_ne : q ^ d ≠ 0 := pow_ne_zero d hq_pos.ne'
    change ∑ m : Fin d → F, q ^ (2 * d) *
        (‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ‖sphereFourierDeviation d e t (-m)‖ ^ 2) =
      (q ^ d)⁻¹ * ∑ x : Fin d → F, ((pinnedDistCount x t E : ℝ) - (E.card : ℝ) / q) ^ 2 at hparseval
    rw [← Finset.mul_sum] at hparseval
    calc ∑ y : Fin d → F, ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q) ^ 2
        = q ^ d * ((q ^ d)⁻¹ *
            ∑ x : Fin d → F, ((pinnedDistCount x t E : ℝ) - (E.card : ℝ) / q) ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hqd_ne, one_mul]
      _ = q ^ d * (q ^ (2 * d) * ∑ m : Fin d → F,
            ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
              ‖sphereFourierDeviation d e t (-m)‖ ^ 2) := by
          rw [← hparseval]
      _ = q ^ (3 * d) * ∑ m : Fin d → F,
            ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
              ‖sphereFourierDeviation d e t (-m)‖ ^ 2 := by
          rw [← mul_assoc, ← pow_add, show d + 2 * d = 3 * d by omega]
  rw [Finset.sum_comm]
  change ∑ t : F, ∑ y : Fin d → F, ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q) ^ 2 =
    (q - 1) / q * q ^ d * (E.card : ℝ)
  simp_rw [ht_id]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (m : Fin d → F) :
      ∑ t : F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
          ‖sphereFourierDeviation d e t (-m)‖ ^ 2 =
        ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ((q - 1) / q ^ (d + 1)) := by
    rw [← Finset.mul_sum, sum_norm_sphereFourierDeviation_sq_eq hF he d (-m)]
  simp_rw [hinner, ← Finset.sum_mul, sum_norm_vecFourier_finsetIndicator_sq he E]
  have hpow3 : q ^ (3 * d) = q ^ d * q ^ d * q ^ d := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow3, pow_succ]
  field_simp [hq_pos.ne']
  dsimp only [q]
  ring

/-- **Exact space-wide pinned second-moment identity**: over a finite field `F` of odd
characteristic, averaging `∑ t : F, (pinnedDistCount y t E)²` over all `y : Fin d → F` yields
`|E|² / |F| + ((|F| - 1) / |F|) * |E|`. -/
theorem sum_univ_pinnedDistCount_sq_eq (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) :
    ((Fintype.card F : ℝ) ^ d)⁻¹ *
        ∑ y : Fin d → F, ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2 =
      (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (E.card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqd : q ^ d ≠ 0 := pow_ne_zero d hq
  have hy (y : Fin d → F) :
      ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2 =
        (∑ t : F, ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q) ^ 2) +
          (E.card : ℝ) ^ 2 / q := by
    have hS : ∑ t : F, (pinnedDistCount y t E : ℝ) = (E.card : ℝ) := by
      exact_mod_cast sum_pinnedDistCount_eq_card y E
    linarith [sum_sub_mean_sq_eq (fun t : F ↦ (pinnedDistCount y t E : ℝ)) hS]
  simp_rw [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [sum_univ_pinnedDistCount_sub_sq_eq hF E]
  change (q ^ d)⁻¹ * ((q - 1) / q * q ^ d * (E.card : ℝ) + q ^ d * ((E.card : ℝ) ^ 2 / q)) = _
  field_simp [hq, hqd]
  ring

/-- Restricted pinned distance variance bound over `y ∈ E`:
`∑ y ∈ E, ∑ t : F, (pinnedDistCount y t E - |E| / |F|)² ≤ ((|F| - 1) / |F|) * |F| ^ d * |E|`. -/
theorem sum_pinnedDistCount_sub_sq_le (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) :
    ∑ y ∈ E, ∑ t : F,
        ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ d *
        (E.card : ℝ) := by
  rw [← sum_univ_pinnedDistCount_sub_sq_eq hF E]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Restricted pinned second-moment bound over `y ∈ E`:
`∑ y ∈ E, ∑ t : F, ν_y(t)² ≤ |E|³ / |F| + ((|F| - 1) / |F|) * |F| ^ d * |E|`. -/
theorem sum_pinnedDistCount_sq_le (hF : ringChar F ≠ 2) (E : Finset (Fin d → F)) :
    ∑ y ∈ E, ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ d *
          (E.card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hy (y : Fin d → F) :
      ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2 =
        (∑ t : F, ((pinnedDistCount y t E : ℝ) - (E.card : ℝ) / q) ^ 2) +
          (E.card : ℝ) ^ 2 / q := by
    have hS : ∑ t : F, (pinnedDistCount y t E : ℝ) = (E.card : ℝ) := by
      exact_mod_cast sum_pinnedDistCount_eq_card y E
    linarith [sum_sub_mean_sq_eq (fun t : F ↦ (pinnedDistCount y t E : ℝ)) hS]
  simp_rw [hy]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hvar := sum_pinnedDistCount_sub_sq_le hF E
  have hmain : (E.card : ℝ) * ((E.card : ℝ) ^ 2 / q) = (E.card : ℝ) ^ 3 / q := by ring
  linarith

/-- **Chapman–Erdoğan–Hart–Iosevich–Koh `(d + 1) / 2` pinned distance theorem** (*Math. Z.*
**271** (2012), 63–93): over a finite field `F` of odd characteristic, if `C > 0` and
`C * |F| ^ ((d + 1) / 2) ≤ |E|`, there exists a subset `E' ⊆ E` with `|E| / 2 ≤ |E'|` such that
`(C² / (2 * (C² + 1))) * |F| ≤ |pinnedDistSet y E|` for every `y ∈ E'`. -/
theorem cehik_exists_subset_pinnedDistSet_ge (hF : ringChar F ≠ 2) {C : ℝ} (hC : 0 < C)
    (E : Finset (Fin d → F))
    (hE : C * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E,
      (E.card : ℝ) / 2 ≤ (E'.card : ℝ) ∧
      ∀ y ∈ E',
        (C ^ 2 / (2 * (C ^ 2 + 1))) * (Fintype.card F : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hEm_pos, hqd⟩ := pow_d_le_div_of_rpow_le (d := d) hq hC hE
  have hfrac : (q - 1) / q ≤ 1 := by
    rw [div_le_one hq]
    linarith
  let f : (Fin d → F) → ℝ := fun y ↦ ∑ t : F, (pinnedDistCount y t E : ℝ) ^ 2
  have hf_nonneg (y : Fin d → F) : 0 ≤ f y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let B : ℝ := 2 * ((C ^ 2 + 1) / C ^ 2) * ((E.card : ℝ) ^ 2 / q)
  have hB_pos : 0 < B := by positivity
  have htot : ∑ y ∈ E, f y ≤ (E.card : ℝ) * (B / 2) := by
    calc ∑ y ∈ E, f y
        ≤ (E.card : ℝ) ^ 3 / q + (q - 1) / q * q ^ d * (E.card : ℝ) :=
          sum_pinnedDistCount_sq_le hF E
      _ ≤ (E.card : ℝ) ^ 3 / q + 1 * q ^ d * (E.card : ℝ) := by gcongr
      _ = (E.card : ℝ) ^ 3 / q + q ^ d * (E.card : ℝ) := by ring
      _ ≤ (E.card : ℝ) ^ 3 / q + ((E.card : ℝ) ^ 2 / (C ^ 2 * q)) * (E.card : ℝ) := by gcongr
      _ = (E.card : ℝ) * (B / 2) := by
          dsimp only [B]
          field_simp [hC.ne', hq.ne']
  let E' : Finset (Fin d → F) := E.filter (fun y ↦ f y ≤ B)
  let Ec : Finset (Fin d → F) := E \ E'
  have hpart : E'.card + Ec.card = E.card := by
    rw [add_comm, ← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ E)]
  have hEc_le : (Ec.card : ℝ) * B ≤ ∑ y ∈ E, f y := by
    calc (Ec.card : ℝ) * B
        = ∑ _ ∈ Ec, B := by simp [nsmul_eq_mul]
      _ ≤ ∑ y ∈ Ec, f y := Finset.sum_le_sum fun y hy ↦ by
          have hy' := Finset.mem_sdiff.mp hy
          exact le_of_not_ge fun hle ↦ hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, hle⟩)
      _ ≤ ∑ y ∈ E, f y := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun y _ _ ↦ hf_nonneg y
  have hEc_card : (Ec.card : ℝ) ≤ (E.card : ℝ) / 2 := by
    have h1 : (Ec.card : ℝ) * B ≤ ((E.card : ℝ) / 2) * B := by linarith
    exact le_of_mul_le_mul_right h1 hB_pos
  have hpartR : (E'.card : ℝ) + (Ec.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hpart
  refine ⟨E', Finset.filter_subset _ E, by linarith, fun y hy ↦ ?_⟩
  have hyB : f y ≤ B := (Finset.mem_filter.mp hy).2
  have hcs : (E.card : ℝ) ^ 2 ≤ ((pinnedDistSet y E).card : ℝ) * B :=
    (card_sq_le_card_pinnedDistSet_mul_sum_sq y E).trans
      (mul_le_mul_of_nonneg_left hyB (Nat.cast_nonneg _))
  have hE2_pos : 0 < (E.card : ℝ) ^ 2 := sq_pos_of_pos hEm_pos
  have h2C_pos : 0 < 2 * (C ^ 2 + 1) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2C_pos]
  have hmul : (C ^ 2 * q) * (E.card : ℝ) ^ 2 ≤
      (((pinnedDistSet y E).card : ℝ) * (2 * (C ^ 2 + 1))) * (E.card : ℝ) ^ 2 := by
    have hqC : 0 < C ^ 2 * q := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcs hqC.le
    have h2 : (C ^ 2 * q) * (((pinnedDistSet y E).card : ℝ) * B) =
        (((pinnedDistSet y E).card : ℝ) * (2 * (C ^ 2 + 1))) * (E.card : ℝ) ^ 2 := by
      dsimp only [B]
      field_simp [hC.ne', hq.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hE2_pos

/-- Special case `C = 1` of the Chapman–Erdoğan–Hart–Iosevich–Koh `(d + 1) / 2` pinned distance
theorem: if `|F| ^ ((d + 1) / 2) ≤ |E|`, there exists `E' ⊆ E` with `|E| / 2 ≤ |E'|` such that
`|F| / 4 ≤ |pinnedDistSet y E|` for every `y ∈ E'`. -/
theorem cehik_exists_subset_pinnedDistSet_ge_quarter (hF : ringChar F ≠ 2)
    (E : Finset (Fin d → F))
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E,
      (E.card : ℝ) / 2 ≤ (E'.card : ℝ) ∧
      ∀ y ∈ E', (Fintype.card F : ℝ) / 4 ≤ ((pinnedDistSet y E).card : ℝ) := by
  obtain ⟨E', hsub, hcard, hpins⟩ :=
    cehik_exists_subset_pinnedDistSet_ge hF zero_lt_one E (by simpa using hE)
  exact ⟨E', hsub, hcard, fun y hy ↦ by have h := hpins y hy; linarith⟩

end IosevichRudnevAndCEHIK

/-! ### Canonical open Iosevich–Rudnev distance conjecture -/

section IosevichRudnevConj

private lemma bijective_of_injective_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (hcard : Fintype.card α = Fintype.card β) :
    Function.Bijective f := by
  classical
  refine ⟨hf, fun b ↦ ?_⟩
  have himg : Finset.univ.image f = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcard])
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ b)
  exact ⟨a, ha⟩

/-- **Iosevich–Rudnev Distance Conjecture** (Iosevich and Rudnev, *Trans. Amer. Math. Soc.*
**359** (2007), 6127–6142; refined for odd dimensions in Hart, Iosevich, Koh, and Rudnev,
*Trans. Amer. Math. Soc.* **363** (2011), 3255–3275): for every dimension `d ≥ 2`, there exist
constants `C > 0` and `c ∈ (0, 1]` such that for every finite field `F` of odd characteristic
(`ringChar F ≠ 2`) satisfying `Even d ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 3)` and every subset
`E : Finset (Fin d → F)` with `C * |F| ^ (d / 2) ≤ |E|`, one has `c * |F| ≤ |quadDistSet E|`. -/
@[expose]
def IosevichRudnevConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 →
        (Even d ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 3)) →
        ∀ E : Finset (Fin d → F),
          C * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((quadDistSet E).card : ℝ)

theorem iosevichRudnevConjecture_def :
    IosevichRudnevConjecture =
      (∀ d : ℕ, 2 ≤ d →
        ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
          ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
            ringChar F ≠ 2 →
            (Even d ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 3)) →
            ∀ E : Finset (Fin d → F),
              C * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) ≤ (E.card : ℝ) →
              c * (Fintype.card F : ℝ) ≤ ((quadDistSet E).card : ℝ)) := rfl

theorem iosevichRudnevConjecture_iff :
    IosevichRudnevConjecture ↔
      ∀ d : ℕ, 2 ≤ d →
        ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
          ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
            ringChar F ≠ 2 →
            (Even d ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 3)) →
            ∀ E : Finset (Fin d → F),
              C * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) ≤ (E.card : ℝ) →
              c * (Fintype.card F : ℝ) ≤ ((quadDistSet E).card : ℝ) := Iff.rfl

private lemma exists_type_zero_ringEquiv (F : Type*) [Field F] [Finite F] :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (F ≃+* K) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p₀, hp₀_char⟩ := CharP.exists F
  have : CharP F p₀ := hp₀_char
  obtain ⟨n, hp₀_prime, hcardF⟩ := FiniteField.card F p₀
  have : Fact p₀.Prime := ⟨hp₀_prime⟩
  have : Algebra (ZMod p₀) F := ZMod.algebra F p₀
  let K : Type := GaloisField p₀ (n : ℕ)
  let _ : Fintype K := Fintype.ofFinite K
  have hn0 : (n : ℕ) ≠ 0 := n.ne_zero
  have hcardK : Fintype.card K = p₀ ^ (n : ℕ) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₀ (n : ℕ) hn0]
  have hfinF : Module.finrank (ZMod p₀) F = (n : ℕ) := by
    have hpow : p₀ ^ Module.finrank (ZMod p₀) F = p₀ ^ (n : ℕ) := by
      rw [FiniteField.pow_finrank_eq_card p₀ F, hcardF]
    exact Nat.pow_right_injective hp₀_prime.one_lt hpow
  have hdvd : Module.finrank (ZMod p₀) F ∣ Module.finrank (ZMod p₀) K := by
    rw [hfinF, GaloisField.finrank p₀ hn0]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p₀) (K := F) (L := K) hdvd
  have hbij : Function.Bijective φ.toRingHom :=
    bijective_of_injective_of_card_eq φ.toRingHom.injective (hcardF.trans hcardK.symm)
  exact ⟨K, inferInstance, inferInstance, ⟨RingEquiv.ofBijective φ.toRingHom hbij⟩⟩

/-- Universe-polymorphic elimination form of `IosevichRudnevConjecture`, valid for finite fields
`F : Type*` in any universe via canonical finite-field isomorphism to `Type 0`. -/
theorem IosevichRudnevConjecture.card_quadDistSet_ge (hconj : IosevichRudnevConjecture)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 →
        (Even d ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 3)) →
        ∀ E : Finset (Fin d → F),
          C * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((quadDistSet E).card : ℝ) := by
  obtain ⟨C, hC, c, hc0, hc1, h0⟩ := hconj d hd
  refine ⟨C, hC, c, hc0, hc1, fun {F} _ _ _ hF hpar E hE ↦ ?_⟩
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_type_zero_ringEquiv F
  have hcard : Fintype.card K = Fintype.card F := (Fintype.card_congr φ.toEquiv).symm
  have hcharK_eq : ringChar K = ringChar F := by
    let p := ringChar F
    have : CharP F p := ringChar.charP F
    have : CharP K p := ⟨fun n ↦ by
      rw [← map_natCast φ, map_eq_zero_iff φ φ.injective, CharP.cast_eq_zero_iff F p]⟩
    exact ringChar.eq K p
  have hcharK : ringChar K ≠ 2 := hcharK_eq.symm ▸ hF
  have hparK : Even d ∨ (d % 4 = 3 ∧ Fintype.card K % 4 = 3) := by rwa [hcard]
  have hinj : Function.Injective (fun x : Fin d → F ↦ fun i ↦ φ (x i)) := fun x y h ↦ by
    ext i
    exact φ.injective (congrFun h i)
  let EK : Finset (Fin d → K) := E.image (fun x i ↦ φ (x i))
  have hEK : C * (Fintype.card K : ℝ) ^ ((d : ℝ) / 2) ≤ (EK.card : ℝ) := by
    simpa [EK, hcard, Finset.card_image_of_injective E hinj] using hE
  have hres := h0 K hcharK hparK EK hEK
  rwa [hcard, card_quadDistSet_image_ringEquiv φ E] at hres

end IosevichRudnevConj

/-! ### Planar `4 / 3` and prime-field `5 / 4` pinned distance theorems -/

section PlanarPillars

private lemma card_pinnedDistCount_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (y : Fin 2 → F) (E : Finset (Fin 2 → F)) :
    pinnedDistCount y 0 E ≤ 2 * Fintype.card F := by
  classical
  let e : (Fin 2 → F) ≃ F × F := finTwoArrowEquiv F
  let E₂ : Finset (F × F) := E.map e.toEmbedding
  have hsub :
      (E.filter fun x ↦ quadNormSq (x - y) = 0).card ≤
        (E₂.filter fun z ↦ FiniteFieldIncidence.planarDistSq (e y) z = 0).card := by
    refine Finset.card_le_card_of_injOn e (fun x hx ↦ ?_) e.injective.injOn
    have hx0 : quadNormSq (x - y) = 0 := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_coe, Finset.mem_filter, E₂, Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, ?_⟩
    have hnorm : FiniteFieldIncidence.planarDistSq (e y) (e x) = quadNormSq (x - y) := by
      rw [FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub,
        PlanarDistance.planarNormSq_sub_comm, quadNormSq_fin_two_eq_planarNormSq (x - y)]
      rfl
    exact hnorm.trans hx0
  rw [pinnedDistCount_def]
  refine hsub.trans ?_
  convert FiniteFieldIncidence.card_filter_planarDistSq_eq_zero_le (e y) E₂

private lemma sum_erase_zero_pinnedDistCount_sq_eq_nonzeroIsoscelesTriples
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (E : Finset (Fin 2 → F)) :
    ∑ y ∈ E, ∑ t ∈ Finset.univ.erase (0 : F), pinnedDistCount y t E ^ 2 =
      (FiniteFieldIncidence.nonzeroIsoscelesTriples
        (E.map (finTwoArrowEquiv F).toEmbedding)).card := by
  classical
  let e : (Fin 2 → F) ≃ F × F := finTwoArrowEquiv F
  let U : Finset F := Finset.univ.erase (0 : F)
  let S : (Fin 2 → F) → F → Finset (Fin 2 → F) := fun y t ↦
    E.filter fun b ↦ quadNormSq (b - y) = t
  let P := E.sigma fun y ↦ U.sigma fun t ↦ S y t ×ˢ S y t
  have hP_card : P.card = ∑ y ∈ E, ∑ t ∈ U, pinnedDistCount y t E ^ 2 := by
    simp only [P, Finset.card_sigma, Finset.card_product, ← sq]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [S, pinnedDistCount_def]
  have hnorm (u v : Fin 2 → F) :
      FiniteFieldIncidence.planarDistSq (e u) (e v) = quadNormSq (v - u) := by
    rw [FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub,
      PlanarDistance.planarNormSq_sub_comm, quadNormSq_fin_two_eq_planarNormSq (v - u)]
    rfl
  rw [← hP_card]
  refine Finset.card_bij (fun ⟨y, ⟨_t, (b₁, b₂)⟩⟩ _ ↦ (e y, (e b₁, e b₂))) ?_ ?_ ?_
  · rintro ⟨y, ⟨t, ⟨b₁, b₂⟩⟩⟩ hm
    simp only [P, Finset.mem_sigma, Finset.mem_product, U, Finset.mem_erase, Finset.mem_univ,
      and_true, S, Finset.mem_filter] at hm
    rcases hm with ⟨hy, ht0, ⟨⟨hb₁, h₁⟩, ⟨hb₂, h₂⟩⟩⟩
    rw [FiniteFieldIncidence.mem_nonzeroIsoscelesTriples_iff]
    refine ⟨Finset.mem_map.mpr ⟨_, hy, rfl⟩, Finset.mem_map.mpr ⟨_, hb₁, rfl⟩,
      Finset.mem_map.mpr ⟨_, hb₂, rfl⟩, ?_, ?_⟩
    · rw [hnorm, hnorm, h₁, h₂]
    · rw [hnorm, h₁]; exact ht0
  · rintro ⟨y₁, ⟨t₁, ⟨b₁, b₂⟩⟩⟩ hm₁ ⟨y₂, ⟨t₂, ⟨c₁, c₂⟩⟩⟩ hm₂ heq
    obtain ⟨hy, hbc⟩ := Prod.mk.inj heq
    obtain ⟨hb₁, hb₂⟩ := Prod.mk.inj hbc
    rcases e.injective hy with rfl
    rcases e.injective hb₁ with rfl
    rcases e.injective hb₂ with rfl
    simp only [P, Finset.mem_sigma, Finset.mem_product, S, Finset.mem_filter] at hm₁ hm₂
    have ht : t₁ = t₂ := by rw [← hm₁.2.2.1.2, ← hm₂.2.2.1.2]
    subst ht; rfl
  · rintro ⟨a, ⟨u, v⟩⟩ hm
    rw [FiniteFieldIncidence.mem_nonzeroIsoscelesTriples_iff] at hm
    dsimp only at hm
    rcases hm with ⟨ha, hu, hv, heq, hnz⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_map.mp hv
    change FiniteFieldIncidence.planarDistSq (e y) (e b₁) ≠ 0 at hnz
    change FiniteFieldIncidence.planarDistSq (e y) (e b₁) =
      FiniteFieldIncidence.planarDistSq (e y) (e b₂) at heq
    rw [hnorm] at hnz
    rw [hnorm, hnorm] at heq
    refine ⟨⟨y, ⟨quadNormSq (b₁ - y), (b₁, b₂)⟩⟩, ?_, rfl⟩
    simp only [P, Finset.mem_sigma, Finset.mem_product, U, Finset.mem_erase, Finset.mem_univ,
      and_true, S, Finset.mem_filter]
    exact ⟨hy, hnz, hb₁, hb₂, heq.symm⟩

private lemma sum_erase_zero_pinnedDistCount_sq_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F)) :
    ∑ y ∈ E, ∑ t ∈ Finset.univ.erase (0 : F), pinnedDistCount y t E ^ 2 ≤
      E.card ^ 2 +
        PlanarDistance.isoscelesTriples
          (E.map (finTwoArrowEquiv F).toEmbedding)
          (E.map (finTwoArrowEquiv F).toEmbedding) := by
  classical
  let E₂ : Finset (F × F) := E.map (finTwoArrowEquiv F).toEmbedding
  let T := FiniteFieldIncidence.nonzeroIsoscelesTriples E₂
  let Tdiag := T.filter fun τ ↦ τ.2.1 = τ.2.2
  let Toff := T.filter fun τ ↦ ¬ τ.2.1 = τ.2.2
  have hsplit : T.card = Tdiag.card + Toff.card :=
    (Finset.card_filter_add_card_filter_not (s := T)
      (fun τ : (F × F) × (F × F) × (F × F) ↦ τ.2.1 = τ.2.2)).symm
  have hdiag : Tdiag.card ≤ E.card ^ 2 := by
    have hle : Tdiag.card ≤ (E₂ ×ˢ E₂).card := by
      refine Finset.card_le_card_of_injOn (fun τ ↦ (τ.1, τ.2.1)) (fun τ hτ ↦ ?_) ?_
      · have hτ' := FiniteFieldIncidence.mem_nonzeroIsoscelesTriples_iff.mp
          (Finset.mem_filter.mp hτ).1
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hτ'.1, hτ'.2.1⟩)
      · rintro ⟨y₁, ⟨b₁, b₂⟩⟩ h₁ ⟨y₂, ⟨c₁, c₂⟩⟩ h₂ heq
        have heq₁ : b₁ = b₂ := (Finset.mem_filter.mp h₁).2
        have heq₂ : c₁ = c₂ := (Finset.mem_filter.mp h₂).2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [← heq₁, ← heq₂]
    simpa [E₂, Finset.card_product, sq] using hle
  have hoff : Toff.card ≤ PlanarDistance.isoscelesTriples E₂ E₂ := by
    rw [PlanarDistance.isoscelesTriples_def]
    refine Finset.card_le_card_of_injOn id (fun τ hτ ↦ ?_) (fun _ _ _ _ h ↦ h)
    rcases Finset.mem_filter.mp hτ with ⟨hT, hne⟩
    rcases FiniteFieldIncidence.mem_nonzeroIsoscelesTriples_iff.mp hT with
      ⟨hy, hb₁, hb₂, heq, hnz⟩
    simp only [FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub] at heq hnz
    have hbase : PlanarDistance.planarNormSq (τ.2.1 - τ.2.2) ≠ 0 := by
      rw [PlanarDistance.planarNormSq_sub_comm]
      exact PlanarDistance.planarNormSq_sub_ne_zero_of_common_circle hF hnz hne rfl heq.symm
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_product.mpr ⟨hb₁, hb₂⟩⟩, heq, hbase⟩)
  rw [sum_erase_zero_pinnedDistCount_sq_eq_nonzeroIsoscelesTriples]
  exact hsplit.symm ▸ Nat.add_le_add hdiag hoff

private lemma pinnedDistSet_card_mul_ge_of_sum_erase_zero_sq_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {y : Fin 2 → F} {E : Finset (Fin 2 → F)} {B : ℝ}
    (h4q : 4 * (Fintype.card F : ℝ) ≤ (E.card : ℝ))
    (hS₂ : ∑ t ∈ Finset.univ.erase (0 : F), (pinnedDistCount y t E : ℝ) ^ 2 ≤ B) :
    ((E.card : ℝ) / 2) ^ 2 ≤ ((pinnedDistSet y E).card : ℝ) * B := by
  let U : Finset F := Finset.univ.erase (0 : F)
  have hzero_le : (pinnedDistCount y 0 E : ℝ) ≤ (E.card : ℝ) / 2 := by
    have h1 : (pinnedDistCount y 0 E : ℝ) ≤ 2 * (Fintype.card F : ℝ) := by
      exact_mod_cast card_pinnedDistCount_zero_le y E
    linarith
  have hsum_all :
      (pinnedDistCount y 0 E : ℝ) + ∑ t ∈ U, (pinnedDistCount y t E : ℝ) = (E.card : ℝ) := by
    have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun t ↦ (pinnedDistCount y t E : ℝ)) (Finset.mem_univ (0 : F))
    have htot : ∑ t : F, (pinnedDistCount y t E : ℝ) = (E.card : ℝ) := by
      exact_mod_cast sum_pinnedDistCount_eq_card y E
    simpa [U] using hsplit0.trans htot
  let P : Finset F := (pinnedDistSet y E).erase (0 : F)
  have hPU : P ⊆ U := Finset.erase_subset_erase (0 : F) (Finset.subset_univ _)
  have hsum_P :
      ∑ t ∈ P, (1 : ℝ) * (pinnedDistCount y t E : ℝ) =
        ∑ t ∈ U, (pinnedDistCount y t E : ℝ) := by
    simp only [one_mul]
    refine Finset.sum_subset hPU fun t htU htP ↦ ?_
    have htnot : t ∉ pinnedDistSet y E := fun hmem ↦
      htP (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp htU).1, hmem⟩)
    rw [pinnedDistCount_eq_zero_of_notMem htnot, Nat.cast_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun _ ↦ (1 : ℝ)) (fun t ↦ (pinnedDistCount y t E : ℝ))
  have hS₂_P : ∑ t ∈ P, (pinnedDistCount y t E : ℝ) ^ 2 ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPU fun _ _ _ ↦ sq_nonneg _).trans hS₂
  have hP_card : (P.card : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_erase_le
  rw [show ∑ _ ∈ P, (1 : ℝ) ^ 2 = (P.card : ℝ) by simp] at hcs
  have hpow : ((E.card : ℝ) / 2) ^ 2 ≤
      (∑ t ∈ P, (1 : ℝ) * (pinnedDistCount y t E : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) E.card]) (by linarith) 2
  have hrhs :
      (P.card : ℝ) * ∑ t ∈ P, (pinnedDistCount y t E : ℝ) ^ 2 ≤
        ((pinnedDistSet y E).card : ℝ) * B :=
    mul_le_mul hP_card hS₂_P (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  exact hpow.trans (hcs.trans hrhs)

/-- **Hanson–Lund–Roche-Newton planar pinned distance theorem** (B. Hanson, B. Lund, and
O. Roche-Newton, *Finite Fields Appl.* **37** (2016), 240–264): there exist absolute constants
`c₁, c₂ ∈ (0, 1]` such that for every finite field `F` of odd characteristic and every subset
`E ⊆ F²` with `|F| ^ (4 / 3) ≤ |E|`, there exists a subset `E' ⊆ E` with `c₁ * |E| ≤ |E'|` such
that `c₂ * |F| ≤ |pinnedDistSet y E|` for every `y ∈ E'`. -/
theorem hanson_lund_rocheNewton_planar_pinned :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 →
        ∀ E : Finset (Fin 2 → F),
          (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) →
          ∃ E' ⊆ E,
            c₁ * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
            ∀ y ∈ E', c₂ * (Fintype.card F : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) := by
  refine ⟨1 / 2, by norm_num, by norm_num, 1 / 64, by norm_num, by norm_num, ?_⟩
  intro F _ _ _ hF E hE
  let q : ℝ := (Fintype.card F : ℝ)
  let n : ℝ := (E.card : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : 0 < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  by_cases hq_small : Fintype.card F < 64
  · refine ⟨E, Finset.Subset.rfl, by linarith, fun y hy ↦ ?_⟩
    have h0mem : (0 : F) ∈ pinnedDistSet y E := mem_pinnedDistSet_iff.mpr ⟨y, hy, by simp⟩
    have h1 : (1 : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩)
    have hq_le : q ≤ 64 := by dsimp only [q]; exact_mod_cast hq_small.le
    linarith
  · have hq64 : (64 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (not_lt.mp hq_small)
    have hq4_le_n3 : q ^ 4 ≤ n ^ 3 := by
      have hpow3 : (q ^ ((4 : ℝ) / 3)) ^ 3 ≤ n ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hE 3
      have hrpow4 : (q ^ ((4 : ℝ) / 3)) ^ 3 = q ^ 4 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq_pos.le,
          show ((4 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [hrpow4] at hpow3
    have h4q_le_n : 4 * q ≤ n := by
      have h4q3 : (4 * q) ^ 3 ≤ n ^ 3 := by
        calc (4 * q) ^ 3 = 64 * q ^ 3 := by ring
          _ ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right hq64 (pow_nonneg hq_pos.le 3)
          _ = q ^ 4 := by ring
          _ ≤ n ^ 3 := hq4_le_n3
      exact le_of_pow_le_pow_left₀ (by norm_num) hn_pos.le h4q3
    let U : Finset F := Finset.univ.erase (0 : F)
    let S₂ : (Fin 2 → F) → ℝ := fun y ↦ ∑ t ∈ U, (pinnedDistCount y t E : ℝ) ^ 2
    have hS₂_nonneg (y : Fin 2 → F) : 0 ≤ S₂ y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let E₂ : Finset (F × F) := E.map (finTwoArrowEquiv F).toEmbedding
    have hE₂_card : (E₂.card : ℝ) = n := by simp [E₂, n]
    have hsum_nat :
        (∑ y ∈ E, S₂ y) ≤ n ^ 2 + (PlanarDistance.isoscelesTriples E₂ E₂ : ℝ) := by
      have hle : ((∑ y ∈ E, ∑ t ∈ U, pinnedDistCount y t E ^ 2 : ℕ) : ℝ) ≤
          ((E.card ^ 2 + PlanarDistance.isoscelesTriples E₂ E₂ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (sum_erase_zero_pinnedDistCount_sq_le hF E)
      simpa [S₂, U, E₂, n] using hle
    have hiso := PlanarDistance.isoscelesTriples_le_of_bisectorEnergy hF E₂ E₂
    rw [hE₂_card] at hiso
    have hqn : q ≤ n := by linarith
    have hrad : q * n * (n ^ 4 / q ^ 2 + 5 * q * n ^ 2) ≤ (3 * (n ^ 3 / q)) ^ 2 := by
      have h1 : q * n * (n ^ 4 / q ^ 2) ≤ (n ^ 3 / q) ^ 2 := by
        rw [show q * n * (n ^ 4 / q ^ 2) = (n ^ 5 * q) / q ^ 2 by field_simp [hq_pos.ne'],
          show (n ^ 3 / q) ^ 2 = n ^ 6 / q ^ 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg q)
        calc n ^ 5 * q ≤ n ^ 5 * n := by gcongr
          _ = n ^ 6 := by ring
      have h2 : q * n * (5 * q * n ^ 2) ≤ 5 * (n ^ 3 / q) ^ 2 := by
        rw [show q * n * (5 * q * n ^ 2) = (5 * q ^ 4 * n ^ 3) / q ^ 2 by field_simp [hq_pos.ne'],
          show 5 * (n ^ 3 / q) ^ 2 = (5 * n ^ 6) / q ^ 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg q)
        have hpow : q ^ 4 * n ^ 3 ≤ n ^ 3 * n ^ 3 :=
          mul_le_mul_of_nonneg_right hq4_le_n3 (pow_nonneg hn_pos.le 3)
        linarith [show n ^ 3 * n ^ 3 = n ^ 6 by ring]
      nlinarith [sq_nonneg (n ^ 3 / q), show q * n * (n ^ 4 / q ^ 2 + 5 * q * n ^ 2) =
        q * n * (n ^ 4 / q ^ 2) + q * n * (5 * q * n ^ 2) by ring]
    have hsqrt_le :
        Real.sqrt q * Real.sqrt n * Real.sqrt (n ^ 4 / q ^ 2 + 5 * q * n ^ 2) ≤
          3 * (n ^ 3 / q) := by
      rw [← Real.sqrt_mul hq_pos.le n, ← Real.sqrt_mul (mul_nonneg hq_pos.le hn_pos.le)]
      exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
    have hn2_le : n ^ 2 ≤ n ^ 3 / q := by
      rw [le_div_iff₀ hq_pos]
      calc n ^ 2 * q ≤ n ^ 2 * n := mul_le_mul_of_nonneg_left hqn (sq_nonneg n)
        _ = n ^ 3 := by ring
    let B : ℝ := 10 * n ^ 2 / q
    have hB_pos : 0 < B := by positivity
    have htot : ∑ y ∈ E, S₂ y ≤ n * (B / 2) := by
      have hid : 5 * (n ^ 3 / q) = n * (B / 2) := by dsimp [B]; ring
      have hmain : n * n ^ 2 / q = n ^ 3 / q := by ring
      linarith
    let E' : Finset (Fin 2 → F) := E.filter fun y ↦ S₂ y ≤ B
    let Ec : Finset (Fin 2 → F) := E \ E'
    have hpart : E'.card + Ec.card = E.card := by
      rw [add_comm, ← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ E)]
    have hEc_le : (Ec.card : ℝ) * B ≤ ∑ y ∈ E, S₂ y := by
      calc (Ec.card : ℝ) * B
          = ∑ _ ∈ Ec, B := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ Ec, S₂ y := Finset.sum_le_sum fun y hy ↦ by
            have hy' := Finset.mem_sdiff.mp hy
            exact le_of_not_ge fun hle ↦ hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, hle⟩)
        _ ≤ ∑ y ∈ E, S₂ y := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun y _ _ ↦ hS₂_nonneg y
    have hEc_card : (Ec.card : ℝ) ≤ n / 2 :=
      le_of_mul_le_mul_right (hEc_le.trans (by linarith)) hB_pos
    have hpartR : (E'.card : ℝ) + (Ec.card : ℝ) = n := by dsimp only [n]; exact_mod_cast hpart
    refine ⟨E', Finset.filter_subset _ E, by linarith, fun y hy ↦ ?_⟩
    have hyB : S₂ y ≤ B := (Finset.mem_filter.mp hy).2
    have hsq_le := pinnedDistSet_card_mul_ge_of_sum_erase_zero_sq_le h4q_le_n hyB
    have hmul_q : (q / 4) * n ^ 2 ≤ (((pinnedDistSet y E).card : ℝ) * 10) * n ^ 2 := by
      have hq_mul := mul_le_mul_of_nonneg_left hsq_le hq_pos.le
      have hL : q * (n / 2) ^ 2 = (q / 4) * n ^ 2 := by ring
      have hR : q * (((pinnedDistSet y E).card : ℝ) * B) =
          (((pinnedDistSet y E).card : ℝ) * 10) * n ^ 2 := by
        dsimp [B]; field_simp [hq_pos.ne']
      linarith
    have hq_div4 : q / 4 ≤ ((pinnedDistSet y E).card : ℝ) * 10 :=
      le_of_mul_le_mul_right hmul_q (sq_pos_of_pos hn_pos)
    linarith

/-- Single-pin and full distance set corollary of `hanson_lund_rocheNewton_planar_pinned`: there
exists `c ∈ (0, 1]` such that whenever `ringChar F ≠ 2` and `|F| ^ (4 / 3) ≤ |E|` in `F²`, some
pin `y ∈ E` satisfies `c * |F| ≤ |pinnedDistSet y E|` and hence `c * |F| ≤ |quadDistSet E|`. -/
theorem hanson_lund_rocheNewton_exists_pin :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 →
        ∀ E : Finset (Fin 2 → F),
          (Fintype.card F : ℝ) ^ ((4 : ℝ) / 3) ≤ (E.card : ℝ) →
          ∃ y ∈ E,
            c * (Fintype.card F : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) ∧
            c * (Fintype.card F : ℝ) ≤ ((quadDistSet E).card : ℝ) := by
  obtain ⟨c₁, hc₁_pos, _, c₂, hc₂_pos, hc₂_le, hHLR⟩ := hanson_lund_rocheNewton_planar_pinned
  refine ⟨c₂, hc₂_pos, hc₂_le, fun {F} _ _ _ hF E hE ↦ ?_⟩
  obtain ⟨E', hsub, hE'card, hpins⟩ := hHLR hF E hE
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : 0 < (E.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  have hE'_pos : 0 < E'.card := by
    exact_mod_cast lt_of_lt_of_le (mul_pos hc₁_pos hE_pos) hE'card
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp hE'_pos
  have hy : y ∈ E := hsub hy'
  have hpin := hpins y hy'
  have hquad : ((pinnedDistSet y E).card : ℝ) ≤ ((quadDistSet E).card : ℝ) :=
    Nat.cast_le.mpr (card_pinnedDistSet_le_card_quadDistSet hy)
  exact ⟨y, hy, hpin, hpin.trans hquad⟩

/-- **Murphy–Petridis–Pham–Rudnev–Stevenson prime-field planar pinned distance theorem**
(B. Murphy, G. Petridis, T. Pham, M. Rudnev, and S. Stevens, *J. Lond. Math. Soc.* (2) **105**
(2022), no. 1, 469–499, Theorem 1.4; cited with the author spelling Stevenson in later surveys):
there exists an absolute constant `c ∈ (0, 1]` such that for every prime `p` and every subset
`E ⊆ (ZMod p)²` with `p ^ (5 / 4) ≤ |E|`, there exists a pin `y ∈ E` with
`c * p ≤ |pinnedDistSet y E|`. Derived from
`FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`. -/
@[megatheorem_corollary]
theorem murphy_petridis_pham_rudnev_stevenson_prime_pinned :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset (Fin 2 → ZMod p)),
        (p : ℝ) ^ ((5 : ℝ) / 4) ≤ (E.card : ℝ) →
        ∃ y ∈ E, c * (p : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) := by
  obtain ⟨K, hK_pos, hK_bound⟩ :=
    FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_le_cubic_div_prime
      (C₀ := 1) one_pos
  refine ⟨min (1 / 256) (1 / (4 * K)), by positivity,
    (min_le_left _ _).trans (by norm_num), fun p _ E hE ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hn_pos : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hE
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hn_pos)
  by_cases hp_small : p < 256
  · obtain ⟨y, hy⟩ := hE_ne
    have h0mem : (0 : ZMod p) ∈ pinnedDistSet y E :=
      mem_pinnedDistSet_iff.mpr ⟨y, hy, by simp⟩
    have h1 : (1 : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩)
    have hp_le : (p : ℝ) ≤ 256 := by exact_mod_cast hp_small.le
    refine ⟨y, hy, (mul_le_mul_of_nonneg_right (min_le_left _ _) hp_pos.le).trans (by linarith)⟩
  · have hp256 : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hp_small)
    have hp_rpow : (4 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
      have hrpow : ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (p : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le,
          show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hpow4 : (4 : ℝ) ^ 4 ≤ ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [hrpow]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
    have h4p_le_n : 4 * (p : ℝ) ≤ (E.card : ℝ) := by
      calc 4 * (p : ℝ) = (p : ℝ) * 4 := by ring
        _ ≤ (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hp_rpow hp_pos.le
        _ = (p : ℝ) ^ ((5 : ℝ) / 4) := by
            rw [← Real.rpow_one_add' hp_pos.le (by norm_num)]; norm_num
        _ ≤ (E.card : ℝ) := hE
    let Z : Finset (ZMod p × ZMod p) := E.map (finTwoArrowEquiv (ZMod p)).toEmbedding
    have hZ_card : 1 * (p : ℝ) ^ ((5 : ℝ) / 4) ≤ (Z.card : ℝ) := by simpa [Z] using hE
    have hZ_bound := hK_bound p Z hZ_card
    simp only [Z, Finset.card_map] at hZ_bound
    let S₂ : (Fin 2 → ZMod p) → ℝ := fun y ↦
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), (pinnedDistCount y t E : ℝ) ^ 2
    have hsum : ∑ y ∈ E, S₂ y ≤ K * ((E.card : ℝ) ^ 3 / (p : ℝ)) := by
      have hnat : (∑ y ∈ E, S₂ y) =
          ((FiniteFieldIncidence.nonzeroIsoscelesTriples Z).card : ℝ) := by
        have heq := sum_erase_zero_pinnedDistCount_sq_eq_nonzeroIsoscelesTriples E
        simpa [S₂, Z] using congrArg (Nat.cast : ℕ → ℝ) heq
      exact hnat ▸ hZ_bound
    have hex : ∃ y ∈ E, S₂ y ≤ K * (E.card : ℝ) ^ 2 / (p : ℝ) := by
      by_contra! hgt
      have hsum_gt : ∑ _y ∈ E, (K * (E.card : ℝ) ^ 2 / (p : ℝ)) < ∑ y ∈ E, S₂ y :=
        Finset.sum_lt_sum_of_nonempty hE_ne hgt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_gt
      linarith [show (E.card : ℝ) * (K * (E.card : ℝ) ^ 2 / (p : ℝ)) =
          K * ((E.card : ℝ) ^ 3 / (p : ℝ)) by ring]
    obtain ⟨y, hy, hyS₂⟩ := hex
    have h4q : 4 * (Fintype.card (ZMod p) : ℝ) ≤ (E.card : ℝ) := by
      simpa [ZMod.card p] using h4p_le_n
    have hcs := pinnedDistSet_card_mul_ge_of_sum_erase_zero_sq_le h4q hyS₂
    have hmul_p : (1 / (4 * K)) * (p : ℝ) * (E.card : ℝ) ^ 2 ≤
        ((pinnedDistSet y E).card : ℝ) * (E.card : ℝ) ^ 2 := by
      have hL : (1 / (4 * K)) * (p : ℝ) * (E.card : ℝ) ^ 2 =
          (((E.card : ℝ) / 2) ^ 2 * (p : ℝ)) / K := by
        field_simp [hK_pos.ne', hp_pos.ne']; ring
      have hR : ((pinnedDistSet y E).card : ℝ) * (E.card : ℝ) ^ 2 =
          (((pinnedDistSet y E).card : ℝ) * (K * (E.card : ℝ) ^ 2 / (p : ℝ)) * (p : ℝ)) /
            K := by
        field_simp [hK_pos.ne', hp_pos.ne']
      rw [hL, hR]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcs hp_pos.le) hK_pos.le
    have hpin_ge : (1 / (4 * K)) * (p : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) :=
      le_of_mul_le_mul_right hmul_p (sq_pos_of_pos hn_pos)
    exact ⟨y, hy, (mul_le_mul_of_nonneg_right (min_le_right _ _) hp_pos.le).trans hpin_ge⟩

private lemma zmod_ringEquiv_of_card_prime {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) :
    Nonempty (ZMod (Fintype.card F) ≃+* F) := by
  let p := Fintype.card F
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨p₀, hp₀_char⟩ := CharP.exists F
  have : CharP F p₀ := hp₀_char
  obtain ⟨n, hp₀_prime, hcard⟩ := FiniteField.card F p₀
  have hdvd : p₀ ∣ p := by
    change p₀ ∣ Fintype.card F
    rw [hcard]
    exact dvd_pow_self p₀ n.ne_zero
  have hp₀_eq : p₀ = p := (hp.eq_one_or_self_of_dvd p₀ hdvd).resolve_left hp₀_prime.ne_one
  subst hp₀_eq
  let φ : ZMod (Fintype.card F) →+* F := ZMod.castHom dvd_rfl F
  have hbij : Function.Bijective φ :=
    bijective_of_injective_of_card_eq φ.injective (ZMod.card (Fintype.card F))
  exact ⟨RingEquiv.ofBijective φ hbij⟩

/-- Prime-cardinality finite-field form of `murphy_petridis_pham_rudnev_stevenson_prime_pinned`:
there exists `c ∈ (0, 1]` such that for every finite field `F` whose cardinality `|F|` is prime
and every subset `E ⊆ F²` with `|F| ^ (5 / 4) ≤ |E|`, some pin `y ∈ E` satisfies
`c * |F| ≤ |pinnedDistSet y E|`. -/
@[megatheorem_corollary]
theorem murphy_petridis_pham_rudnev_stevenson_of_card_eq_prime :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        (Fintype.card F).Prime →
        ∀ E : Finset (Fin 2 → F),
          (Fintype.card F : ℝ) ^ ((5 : ℝ) / 4) ≤ (E.card : ℝ) →
          ∃ y ∈ E, c * (Fintype.card F : ℝ) ≤ ((pinnedDistSet y E).card : ℝ) := by
  obtain ⟨c, hc0, hc1, hMPPRS⟩ := murphy_petridis_pham_rudnev_stevenson_prime_pinned
  refine ⟨c, hc0, hc1, fun {F} _ _ _ hp E hE ↦ ?_⟩
  let p := Fintype.card F
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := zmod_ringEquiv_of_card_prime hp
  have hinj : Function.Injective (fun x : Fin 2 → F ↦ fun i ↦ e.symm (x i)) := fun x z h ↦ by
    ext i
    exact e.symm.injective (congrFun h i)
  let Ep : Finset (Fin 2 → ZMod p) := E.image (fun x i ↦ e.symm (x i))
  have hEp : (p : ℝ) ^ ((5 : ℝ) / 4) ≤ (Ep.card : ℝ) := by
    simpa [Ep, p, Finset.card_image_of_injective E hinj] using hE
  obtain ⟨y₀, hy₀, hpin⟩ := hMPPRS p Ep hEp
  obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.mp hy₀
  refine ⟨y, hyE, ?_⟩
  rwa [card_pinnedDistSet_image_ringEquiv e.symm y E] at hpin

/-- Maximum-pin formulation of `murphy_petridis_pham_rudnev_stevenson_of_card_eq_prime`: whenever
`(Fintype.card F).Prime` and `|F| ^ (5 / 4) ≤ |E|` in `F²`, one has
`c * |F| ≤ max_{y ∈ E} |pinnedDistSet y E|`. -/
@[megatheorem_corollary]
theorem murphy_petridis_pham_rudnev_stevenson_sup_ge :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        (Fintype.card F).Prime →
        ∀ E : Finset (Fin 2 → F),
          (Fintype.card F : ℝ) ^ ((5 : ℝ) / 4) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((E.sup (fun y ↦ (pinnedDistSet y E).card) : ℕ) : ℝ) := by
  obtain ⟨c, hc0, hc1, hF_pin⟩ := murphy_petridis_pham_rudnev_stevenson_of_card_eq_prime
  refine ⟨c, hc0, hc1, fun {F} _ _ _ hp E hE ↦ ?_⟩
  obtain ⟨y, hy, hpin⟩ := hF_pin hp E hE
  have hle : (pinnedDistSet y E).card ≤ E.sup (fun z ↦ (pinnedDistSet z E).card) :=
    Finset.le_sup (f := fun z ↦ (pinnedDistSet z E).card) hy
  exact hpin.trans (Nat.cast_le.mpr hle)

end PlanarPillars

end PaperLib.FiniteFieldDistance
