module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

import Mathlib.Data.Nat.Multiplicity

/-!
# Divided Power Filtrations, Divided Power Nilpotence, and Prime-Characteristic Criteria

For a commutative semiring `A` equipped with a divided power ideal `(I, hI)`, collecting ideals
spanned by finite products of divided powers of total degree at least `m` defines the decreasing
divided power filtration `PaperLib.DividedPowers.filtration hI : ℕ → Ideal A` (`I^{[m]}`).
Unlike ordinary powers `I ^ m`, `PaperLib.DividedPowers.filtration hI m` can remain non-zero for
all `m ≥ 1` even when `I ^ p = 0` in positive characteristic; crystalline thickenings are governed
by divided power nilpotence (`∃ m ≠ 0, PaperLib.DividedPowers.filtration hI m = ⊥`).

1. **Divided power filtration**: `PaperLib.DividedPowers.filtration`, low-degree identifications
   (`= ⊤`, `= I`), antitonicity, multiplicativity, higher composition
   `PaperLib.DividedPowers.dpow_mem_filtration_mul`, sub-DP-ideal stability
   (`PaperLib.DividedPowers.isSubDPIdeal_filtration`,
   `PaperLib.DividedPowers.SubDPIdeal.filtration`), functoriality along `IsDPMorphism`, and
   rational / truncated invertible-factorial comparison with `I ^ m`.
2. **Divided power nilpotence and nilradical**: `PaperLib.DividedPowers.IsNilpotent`,
   `PaperLib.DividedPowers.IsDPNilpotentElem`, `PaperLib.DividedPowers.nilradical`,
   `PaperLib.DividedPowers.SubDPIdeal.nilradical`, and the finite-generation criterion
   `PaperLib.DividedPowers.isNilpotent_of_span_finite_iff`.
3. **`p`-coprimality and prime-nilpotent iterate criteria**:
   `PaperLib.Nat.Prime.not_dvd_uniformBell_pow`, `PaperLib.Nat.basePMultinomial` with
   `PaperLib.Nat.Prime.not_dvd_basePMultinomial` and base-`p` divided power product formulas, the
   three-way equivalence `PaperLib.DividedPowers.isDPNilpotentElem_tfae_of_isNilpotent_prime` when
   `(p : A)` is nilpotent, finite-span corollary
   `PaperLib.DividedPowers.isNilpotent_iff_exists_iterate_dpow_eq_zero`, and `[Nontrivial]`
   witnesses on `TrivSqZeroExt ℚ ℚ` and `ℚ`.

## Main definitions

- `PaperLib.DividedPowers.filtration`, `PaperLib.DividedPowers.SubDPIdeal.filtration`:
  decreasing divided power filtration ideals `I^{[m]}` and bundled positive-stage sub-DP-ideals.
- `PaperLib.DividedPowers.IsNilpotent`, `PaperLib.DividedPowers.IsDPNilpotentElem`,
  `PaperLib.DividedPowers.nilradical`, `PaperLib.DividedPowers.SubDPIdeal.nilradical`:
  divided power nilpotence predicate, elementwise DP-nilpotence, and the DP-nilradical.
- `PaperLib.Nat.basePMultinomial`: base-`p` multinomial coefficients governing prime-power
  divided power products.

## Main results

- `PaperLib.DividedPowers.filtration_def`, `PaperLib.DividedPowers.prod_dpow_mem_filtration`,
  `PaperLib.DividedPowers.dpow_mem_filtration`, `PaperLib.DividedPowers.filtration_zero`,
  `PaperLib.DividedPowers.filtration_one`, `PaperLib.DividedPowers.filtration_antitone`,
  `PaperLib.DividedPowers.filtration_le_of_le`, `PaperLib.DividedPowers.filtration_le_self`,
  `PaperLib.DividedPowers.filtration_mul_le`, `PaperLib.DividedPowers.pow_le_filtration`,
  `PaperLib.DividedPowers.pow_filtration_le`, `PaperLib.DividedPowers.dpow_mem_filtration_mul`,
  `PaperLib.DividedPowers.isSubDPIdeal_filtration`,
  `PaperLib.DividedPowers.SubDPIdeal.filtration_carrier`,
  `PaperLib.DividedPowers.SubDPIdeal.mem_filtration_iff`,
  `PaperLib.DividedPowers.IsDPMorphism.map_filtration_le`,
  `PaperLib.DividedPowers.IsDPMorphism.map_filtration_eq`,
  `PaperLib.DividedPowers.filtration_eq_pow_of_isUnit_factorial`,
  `PaperLib.DividedPowers.filtration_eq_pow_of_ratAlgebra`,
  `PaperLib.DividedPowers.OfInvertibleFactorial.filtration_eq_pow`,
  `PaperLib.DividedPowers.OfInvertibleFactorial.filtration_eq_bot`.
- `PaperLib.DividedPowers.isNilpotent_iff`,
  `PaperLib.DividedPowers.isNilpotent_iff_exists_eq_bot`,
  `PaperLib.DividedPowers.IsNilpotent.of_pow_eq_zero`,
  `PaperLib.DividedPowers.isDPNilpotentElem_iff`,
  `PaperLib.DividedPowers.IsDPNilpotentElem.isNilpotent`,
  `PaperLib.DividedPowers.nilradical_def`, `PaperLib.DividedPowers.mem_nilradical_iff`,
  `PaperLib.DividedPowers.isSubDPIdeal_nilradical`,
  `PaperLib.DividedPowers.SubDPIdeal.nilradical_carrier`,
  `PaperLib.DividedPowers.SubDPIdeal.mem_nilradical_iff`,
  `PaperLib.DividedPowers.isNilpotent_of_span_finite_iff`.
- `PaperLib.Nat.Prime.not_dvd_uniformBell_pow`, `PaperLib.Nat.Prime.coprime_uniformBell_pow`,
  `PaperLib.Nat.basePMultinomial_def`, `PaperLib.Nat.prod_factorial_pow_dvd_factorial_sum`,
  `PaperLib.Nat.basePMultinomial_mul_eq`, `PaperLib.Nat.basePMultinomial_zero_digits`,
  `PaperLib.Nat.Prime.not_dvd_basePMultinomial`, `PaperLib.Nat.Prime.coprime_basePMultinomial`,
  `PaperLib.DividedPowers.prod_dpow_pow_eq_basePMultinomial`,
  `PaperLib.DividedPowers.prod_dpow_digits_eq`,
  `PaperLib.DividedPowers.isDPNilpotentElem_tfae_of_isNilpotent_prime`,
  `PaperLib.DividedPowers.isDPNilpotentElem_iff_exists_iterate_dpow_eq_zero`,
  `PaperLib.DividedPowers.isDPNilpotentElem_iff_exists_dpow_pow_eq_zero`,
  `PaperLib.DividedPowers.exists_iterate_dpow_eq_zero_iff_exists_dpow_pow_eq_zero`,
  `PaperLib.DividedPowers.isNilpotent_iff_exists_iterate_dpow_eq_zero`,
  `PaperLib.DividedPowers.isNilpotent_kerIdeal_trivSqZeroExt_rat`,
  `PaperLib.DividedPowers.not_isNilpotent_ratAlgebra_top`.

## References

* Pierre Berthelot and Arthur Ogus, *Notes on Crystalline Cohomology*,
  Princeton University Press (1978), Sections 3.1–3.2.
* Norbert Roby, *Les Algèbres à Puissances Divisées*,
  Bulletin des Sciences Mathématiques (1965).
* The Stacks Project, Tag 07H0.
-/

public section

namespace PaperLib

open Finset

namespace DividedPowers

open _root_.DividedPowers

/-! ### 1. The Divided Power Filtration -/

section Filtration

variable {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)

/-- The `m`-th divided power filtration ideal `I^{[m]}` of `(I, hI)`, spanned by all finite products
`∏ (n, x) ∈ l, hI.dpow n x` with `x ∈ I` and total degree `∑ n ≥ m`. -/
def filtration (m : ℕ) : Ideal A :=
  Ideal.span {y : A | ∃ l : List (ℕ × A),
    (∀ nx ∈ l, nx.2 ∈ I) ∧ m ≤ (l.map Prod.fst).sum ∧
    (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod = y}

/-- Explicit span description of `PaperLib.DividedPowers.filtration`. -/
theorem filtration_def (m : ℕ) :
    filtration hI m = Ideal.span {y : A | ∃ l : List (ℕ × A),
      (∀ nx ∈ l, nx.2 ∈ I) ∧ m ≤ (l.map Prod.fst).sum ∧
      (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod = y} := by
  rfl

/-- Any finite product of divided powers of elements of `I` whose degrees sum to at least `m`
belongs to `filtration hI m`. -/
theorem prod_dpow_mem_filtration {m : ℕ} {l : List (ℕ × A)}
    (hl : ∀ nx ∈ l, nx.2 ∈ I) (hm : m ≤ (l.map Prod.fst).sum) :
    (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod ∈ filtration hI m :=
  Ideal.subset_span ⟨l, hl, hm, rfl⟩

/-- For every `x ∈ I` and `n ≥ m`, `hI.dpow n x` belongs to `filtration hI m`. -/
theorem dpow_mem_filtration {m n : ℕ} (hmn : m ≤ n) {x : A} (hx : x ∈ I) :
    hI.dpow n x ∈ filtration hI m := by
  simpa using prod_dpow_mem_filtration hI (l := [(n, x)]) (by simp [hx]) (by simpa using hmn)

/-- The zeroth divided power filtration stage `filtration hI 0` is the unit ideal `⊤`. -/
@[simp, grind =]
theorem filtration_zero : filtration hI 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa using prod_dpow_mem_filtration hI (m := 0) (l := []) (by simp) (by simp)

/-- The divided power filtration is antitone. -/
theorem filtration_antitone : Antitone (filtration hI) := by
  intro _ _ hm
  refine Ideal.span_mono ?_
  rintro _ ⟨l, hl, hm₂, rfl⟩
  exact ⟨l, hl, hm.trans hm₂, rfl⟩

/-- Monotonicity helper for `PaperLib.DividedPowers.filtration`: `m₁ ≤ m₂` implies
`filtration hI m₂ ≤ filtration hI m₁`. -/
theorem filtration_le_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    filtration hI m₂ ≤ filtration hI m₁ :=
  filtration_antitone hI hm

/-- The first divided power filtration stage `filtration hI 1` coincides with `I`. -/
@[simp, grind =]
theorem filtration_one : filtration hI 1 = I := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [filtration_def, Ideal.span_le]
    rintro y ⟨l, hl, hm, rfl⟩
    have hex : ∃ nx ∈ l, nx.1 ≠ 0 := by
      by_contra! h0
      have hsum : (l.map Prod.fst).sum = 0 :=
        List.sum_eq_zero_iff.mpr (by simpa using fun nx hnx ↦ h0 nx hnx)
      omega
    obtain ⟨nx, hnx, hne⟩ := hex
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hnx
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    exact I.mul_mem_left _ (I.mul_mem_right _ (hI.dpow_mem hne (hl nx hnx)))
  · have hmem : hI.dpow 1 x ∈ filtration hI 1 := dpow_mem_filtration hI le_rfl hx
    rwa [hI.dpow_one hx] at hmem

/-- Every positive filtration stage `filtration hI m` (`m ≠ 0`) is contained in `I`. -/
theorem filtration_le_self {m : ℕ} (hm : m ≠ 0) : filtration hI m ≤ I :=
  (filtration_antitone hI (Nat.one_le_iff_ne_zero.mpr hm)).trans (filtration_one hI).le

/-- Multiplicativity of the divided power filtration:
`filtration hI m₁ * filtration hI m₂ ≤ filtration hI (m₁ + m₂)`. -/
theorem filtration_mul_le (m₁ m₂ : ℕ) :
    filtration hI m₁ * filtration hI m₂ ≤ filtration hI (m₁ + m₂) := by
  rw [filtration_def, filtration_def, Ideal.span_mul_span, Ideal.span_le]
  rintro z ⟨x, ⟨l₁, hl₁, hm₁, rfl⟩, y, ⟨l₂, hl₂, hm₂, rfl⟩, rfl⟩
  dsimp only
  rw [← List.prod_append, ← List.map_append]
  refine prod_dpow_mem_filtration hI (fun nx hnx ↦ ?_) ?_
  · rcases List.mem_append.mp hnx with h | h
    exacts [hl₁ nx h, hl₂ nx h]
  · rw [List.map_append, List.sum_append]
    exact Nat.add_le_add hm₁ hm₂

/-- Every ordinary power `I ^ m` is contained in `filtration hI m`. -/
theorem pow_le_filtration (m : ℕ) : I ^ m ≤ filtration hI m := by
  induction m with
  | zero => simp
  | succ m ih =>
    exact (pow_succ I m).le.trans <|
      (Ideal.mul_mono ih (filtration_one hI).symm.le).trans (filtration_mul_le hI m 1)

/-- Powers of a divided power filtration stage satisfy
`filtration hI m ^ k ≤ filtration hI (k * m)`. -/
theorem pow_filtration_le (m k : ℕ) : filtration hI m ^ k ≤ filtration hI (k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [pow_succ, Nat.succ_mul] using
      (Ideal.mul_mono_left ih).trans (filtration_mul_le hI (k * m) m)

private lemma dpow_prod_list_mem_filtration (l : List (ℕ × A)) (hl : ∀ nx ∈ l, nx.2 ∈ I)
    {m : ℕ} (hm : m ≠ 0) (hsum : m ≤ (l.map Prod.fst).sum) (k : ℕ) :
    hI.dpow k (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod ∈ filtration hI (k * m) := by
  induction l generalizing m with
  | nil =>
    simp only [List.map_nil, List.sum_nil, nonpos_iff_eq_zero] at hsum
    exact absurd hsum hm
  | cons nx l ih =>
    obtain ⟨n, x⟩ := nx
    have hx : x ∈ I := hl (n, x) List.mem_cons_self
    have hl' : ∀ ny ∈ l, ny.2 ∈ I := fun ny hny ↦ hl ny (List.mem_cons_of_mem _ hny)
    rcases n with _ | n
    · simp only [List.map_cons, List.prod_cons, hI.dpow_zero hx, one_mul]
      simp only [List.map_cons, List.sum_cons, zero_add] at hsum
      exact ih hl' hm hsum
    · simp only [List.map_cons, List.sum_cons] at hsum
      have hmul_le : k * m ≤ k * (n + 1) + k * (l.map Prod.fst).sum := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left k hsum
      refine filtration_le_of_le hI hmul_le ?_
      simp only [List.map_cons, List.prod_cons]
      rw [hI.dpow_mul_right (hI.dpow_mem (Nat.succ_ne_zero n) hx),
        hI.dpow_comp (Nat.succ_ne_zero n) hx]
      have hdp_kn : (Nat.uniformBell k (n + 1) : A) * hI.dpow (k * (n + 1)) x ∈
          filtration hI (k * (n + 1)) :=
        (filtration hI (k * (n + 1))).mul_mem_left _ (dpow_mem_filtration hI le_rfl hx)
      have hw_pow : (l.map fun ny ↦ hI.dpow ny.1 ny.2).prod ^ k ∈
          filtration hI (k * (l.map Prod.fst).sum) :=
        pow_filtration_le hI _ k (Ideal.pow_mem_pow (prod_dpow_mem_filtration hI hl' le_rfl) k)
      exact filtration_mul_le hI _ _ (Ideal.mul_mem_mul hdp_kn hw_pow)

/-- Higher composition stability of the divided power filtration: for `m ≠ 0`, `k ≠ 0`, and
`x ∈ filtration hI m`, the `k`-th divided power `hI.dpow k x` lies in `filtration hI (k * m)`. -/
theorem dpow_mem_filtration_mul {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) {x : A}
    (hx : x ∈ filtration hI m) : hI.dpow k x ∈ filtration hI (k * m) := by
  have hsub : filtration hI m ≤ I := filtration_le_self hI hm
  have hall : ∀ {j : ℕ}, j ≠ 0 → hI.dpow j x ∈ filtration hI (j * m) := by
    induction hx using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨l, hl, hsum, rfl⟩ := hz
      exact fun _ ↦ dpow_prod_list_mem_filtration hI l hl hm hsum _
    | zero =>
      intro j hj
      rw [hI.dpow_eval_zero hj]
      exact (filtration hI (j * m)).zero_mem
    | add y z hy hz ihy ihz =>
      intro j hj
      rw [hI.dpow_add (hsub hy) (hsub hz)]
      refine (filtration hI (j * m)).sum_mem fun uv huv ↦ ?_
      have hsum_uv : uv.1 + uv.2 = j := Finset.mem_antidiagonal.mp huv
      rcases eq_or_ne uv.1 0 with hu0 | hu0
      · rw [hu0, show uv.2 = j by omega]
        exact (filtration hI (j * m)).mul_mem_left _ (ihz hj)
      · rcases eq_or_ne uv.2 0 with hv0 | hv0
        · rw [show uv.1 = j by omega, hv0]
          exact (filtration hI (j * m)).mul_mem_right _ (ihy hj)
        · have hle := filtration_mul_le hI _ _ (Submodule.mul_mem_mul (ihy hu0) (ihz hv0))
          rwa [← Nat.add_mul, hsum_uv] at hle
    | smul a y hy ihy =>
      intro j hj
      rw [smul_eq_mul, hI.dpow_mul (hsub hy)]
      exact (filtration hI (j * m)).mul_mem_left _ (ihy hj)
  exact hall hk

/-- Every positive divided power filtration stage `filtration hI m` (`m ≠ 0`) is a sub-DP-ideal of
`(I, hI)`. -/
theorem isSubDPIdeal_filtration {m : ℕ} (hm : m ≠ 0) :
    hI.IsSubDPIdeal (filtration hI m) where
  isSubideal := filtration_le_self hI hm
  dpow_mem _ hk _ hx :=
    filtration_le_of_le hI (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk))
      (dpow_mem_filtration_mul hI hm hk hx)

/-- The `m`-th divided power filtration stage (`m ≠ 0`) bundled as a `DividedPowers.SubDPIdeal`. -/
def SubDPIdeal.filtration {m : ℕ} (hm : m ≠ 0) : hI.SubDPIdeal :=
  SubDPIdeal.mk' (isSubDPIdeal_filtration hI hm)

@[simp, grind =]
theorem SubDPIdeal.filtration_carrier {m : ℕ} (hm : m ≠ 0) :
    (SubDPIdeal.filtration hI hm).carrier = DividedPowers.filtration hI m := by
  rfl

@[simp, grind =]
theorem SubDPIdeal.mem_filtration_iff {m : ℕ} (hm : m ≠ 0) {x : A} :
    x ∈ SubDPIdeal.filtration hI hm ↔ x ∈ DividedPowers.filtration hI m := by
  rfl

end Filtration

section Functoriality

variable {A B : Type*} [CommSemiring A] [CommSemiring B]
  {I : Ideal A} {J : Ideal B} {hI : DividedPowers I} {hJ : DividedPowers J}

private lemma map_prod_dpow_eq {f : A →+* B} (hf : IsDPMorphism hI hJ f) :
    ∀ (l : List (ℕ × A)), (∀ nx ∈ l, nx.2 ∈ I) →
      f (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod =
        ((l.map fun nx ↦ (nx.1, f nx.2)).map fun ny ↦ hJ.dpow ny.1 ny.2).prod
  | [], _ => by simp
  | nx :: l, hl => by
    simp only [List.map_cons, List.prod_cons, map_mul, hf.map_dpow (hl nx List.mem_cons_self)]
    rw [map_prod_dpow_eq hf l fun ny hny ↦ hl ny (List.mem_cons_of_mem _ hny)]

/-- A divided power morphism `f : (A, I, hI) → (B, J, hJ)` maps `filtration hI m` into
`filtration hJ m` for every `m : ℕ`. -/
theorem IsDPMorphism.map_filtration_le {f : A →+* B} (hf : IsDPMorphism hI hJ f) (m : ℕ) :
    Ideal.map f (filtration hI m) ≤ filtration hJ m := by
  rw [filtration_def, Ideal.map_span, Ideal.span_le]
  rintro z ⟨y, ⟨l, hl, hm, rfl⟩, rfl⟩
  rw [map_prod_dpow_eq hf l hl]
  refine prod_dpow_mem_filtration hJ ?_ ?_
  · intro ny hny
    obtain ⟨nx, hnx, rfl⟩ := List.mem_map.mp hny
    exact hf.ideal_comp (Ideal.mem_map_of_mem f (hl nx hnx))
  · have hfst : (l.map fun nx ↦ (nx.1, f nx.2)).map Prod.fst = l.map Prod.fst := by
      rw [List.map_map]; rfl
    rwa [hfst]

private lemma exists_lift_list {f : A →+* B} :
    ∀ (l : List (ℕ × B)), (∀ ny ∈ l, ∃ x ∈ I, f x = ny.2) →
      ∃ l₀ : List (ℕ × A),
        (∀ nx ∈ l₀, nx.2 ∈ I) ∧ l₀.map Prod.fst = l.map Prod.fst ∧
          l₀.map (fun nx ↦ (nx.1, f nx.2)) = l
  | [], _ => ⟨[], by simp, rfl, rfl⟩
  | ny :: l, hlift => by
    obtain ⟨x, hxI, hfx⟩ := hlift ny List.mem_cons_self
    obtain ⟨l₀, hl₀, hfst, hmap⟩ :=
      exists_lift_list l fun nz hnz ↦ hlift nz (List.mem_cons_of_mem _ hnz)
    refine ⟨(ny.1, x) :: l₀, fun nx hnx ↦ ?_, by simp [hfst], by simp [hfx, hmap]⟩
    rcases List.mem_cons.mp hnx with rfl | hmem
    exacts [hxI, hl₀ nx hmem]

/-- Along a surjective divided power morphism `f : (A, I, hI) → (B, J, hJ)` with
`J = Ideal.map f I`, `Ideal.map f (filtration hI m) = filtration hJ m`. -/
theorem IsDPMorphism.map_filtration_eq {f : A →+* B} (hf : IsDPMorphism hI hJ f)
    (hsurj : Function.Surjective f) (hJ_eq : J = Ideal.map f I) (m : ℕ) :
    Ideal.map f (filtration hI m) = filtration hJ m := by
  refine le_antisymm (IsDPMorphism.map_filtration_le hf m) ?_
  rw [filtration_def, Ideal.span_le]
  rintro z ⟨l, hl, hm, rfl⟩
  obtain ⟨l₀, hl₀, hfst, hmap⟩ := exists_lift_list l fun ny hny ↦
    (Ideal.mem_map_iff_of_surjective f hsurj).mp (hJ_eq ▸ hl ny hny)
  rw [← hmap, List.map_map, ← List.map_map, ← map_prod_dpow_eq hf l₀ hl₀]
  exact Ideal.mem_map_of_mem f (prod_dpow_mem_filtration hI hl₀ (hfst ▸ hm))

end Functoriality

section InvertibleFactorialComparison

variable {A : Type*} [CommSemiring A] {I : Ideal A}

private lemma prod_dpow_mem_pow_of_dpow_mem_pow (hI : DividedPowers I)
    (hpow : ∀ (n : ℕ), ∀ x ∈ I, hI.dpow n x ∈ I ^ n) :
    ∀ (l : List (ℕ × A)), (∀ nx ∈ l, nx.2 ∈ I) →
      (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod ∈ I ^ (l.map Prod.fst).sum
  | [], _ => by simp
  | nx :: l, hl => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Submodule.mul_mem_mul (hpow nx.1 nx.2 (hl nx List.mem_cons_self))
      (prod_dpow_mem_pow_of_dpow_mem_pow hI hpow l fun ny hny ↦ hl ny (List.mem_cons_of_mem _ hny))

/-- Whenever every factorial `n!` (`n : ℕ`) is a unit in `A`, `filtration hI m = I ^ m` for every
`m : ℕ`. -/
theorem filtration_eq_pow_of_isUnit_factorial (hI : DividedPowers I)
    (hfac : ∀ n : ℕ, IsUnit (Nat.factorial n : A)) (m : ℕ) :
    filtration hI m = I ^ m := by
  refine le_antisymm ?_ (pow_le_filtration hI m)
  rw [filtration_def, Ideal.span_le]
  rintro y ⟨l, hl, hm, rfl⟩
  refine Ideal.pow_le_pow_right hm (prod_dpow_mem_pow_of_dpow_mem_pow hI (fun n x hx ↦ ?_) l hl)
  obtain ⟨u, hu⟩ := hfac n
  have hdp : hI.dpow n x = ↑u⁻¹ * x ^ n := by
    rw [← hI.factorial_mul_dpow_eq_pow hx, ← hu, Units.inv_mul_cancel_left]
  rw [hdp]
  exact (I ^ n).mul_mem_left _ (Ideal.pow_mem_pow hx n)

/-- Over any `ℚ`-algebra `A`, `filtration hI m = I ^ m` for every divided power structure `hI` on
`I` and every `m : ℕ`. -/
theorem filtration_eq_pow_of_ratAlgebra [Algebra ℚ A] (hI : DividedPowers I) (m : ℕ) :
    filtration hI m = I ^ m :=
  filtration_eq_pow_of_isUnit_factorial hI (IsUnit.natCast_factorial_of_algebra ℚ) m

/-- For `OfInvertibleFactorial.dividedPowers` on an ideal `I` satisfying `I ^ n = 0` with
`(n - 1)!` invertible in `A`, the divided power filtration coincides with `I ^ m` for all `m`. -/
theorem OfInvertibleFactorial.filtration_eq_pow [DecidablePred fun x ↦ x ∈ I] {n : ℕ}
    (hn_fac : IsUnit ((n - 1).factorial : A)) (hnI : I ^ n = 0) (m : ℕ) :
    filtration (OfInvertibleFactorial.dividedPowers hn_fac hnI) m = I ^ m := by
  set hI := OfInvertibleFactorial.dividedPowers hn_fac hnI
  refine le_antisymm ?_ (pow_le_filtration hI m)
  rw [filtration_def, Ideal.span_le]
  rintro y ⟨l, hl, hm, rfl⟩
  refine Ideal.pow_le_pow_right hm (prod_dpow_mem_pow_of_dpow_mem_pow hI (fun k x hx ↦ ?_) l hl)
  rw [OfInvertibleFactorial.dpow_apply, ite_eq_left hx]
  exact (I ^ k).mul_mem_left _ (Ideal.pow_mem_pow hx k)

/-- Under the hypotheses of `OfInvertibleFactorial.dividedPowers`, the `n`-th filtration stage
vanishes (`= ⊥`). -/
theorem OfInvertibleFactorial.filtration_eq_bot [DecidablePred fun x ↦ x ∈ I] {n : ℕ}
    (hn_fac : IsUnit ((n - 1).factorial : A)) (hnI : I ^ n = 0) :
    filtration (OfInvertibleFactorial.dividedPowers hn_fac hnI) n = ⊥ := by
  rw [OfInvertibleFactorial.filtration_eq_pow hn_fac hnI n, hnI, Ideal.zero_eq_bot]

end InvertibleFactorialComparison

/-! ### 2. Divided Power Nilpotence and the Sub-DP-Ideal of Nilpotent Elements -/

section Nilpotence

variable {A : Type*} [CommSemiring A] {I : Ideal A}

/-- A divided power ideal `(I, hI)` is divided-power nilpotent if some positive filtration stage
`filtration hI m` (`m ≠ 0`) vanishes. -/
class IsNilpotent (hI : DividedPowers I) : Prop where
  /-- Existence of a non-zero filtration index `m ≠ 0` with `filtration hI m = ⊥`. -/
  exists_filtration_eq_bot : ∃ m ≠ 0, filtration hI m = ⊥

@[grind =]
theorem isNilpotent_iff (hI : DividedPowers I) :
    IsNilpotent hI ↔ ∃ m ≠ 0, filtration hI m = ⊥ :=
  ⟨fun h ↦ h.exists_filtration_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Over a `[Nontrivial A]` commutative semiring, `IsNilpotent hI` is equivalent to the unguarded
existence of `m : ℕ` with `filtration hI m = ⊥`. -/
theorem isNilpotent_iff_exists_eq_bot [Nontrivial A] (hI : DividedPowers I) :
    IsNilpotent hI ↔ ∃ m : ℕ, filtration hI m = ⊥ := by
  rw [isNilpotent_iff]
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_, hm⟩⟩
  rintro rfl
  exact top_ne_bot (filtration_zero hI ▸ hm)

/-- Whenever `I ^ n = 0` (`n ≠ 0`) and `(n - 1)!` is a unit in `A`,
`OfInvertibleFactorial.dividedPowers hn_fac hnI` is divided-power nilpotent. -/
theorem IsNilpotent.of_pow_eq_zero [DecidablePred fun x ↦ x ∈ I] {n : ℕ} (hn : n ≠ 0)
    (hn_fac : IsUnit ((n - 1).factorial : A)) (hnI : I ^ n = 0) :
    IsNilpotent (OfInvertibleFactorial.dividedPowers hn_fac hnI) :=
  ⟨⟨n, hn, OfInvertibleFactorial.filtration_eq_bot hn_fac hnI⟩⟩

/-- An element `x : A` is divided-power nilpotent with respect to `(I, hI)` if `x ∈ I` and there
exists `N ≠ 0` such that `hI.dpow n x = 0` for all `n ≥ N`. -/
def IsDPNilpotentElem (hI : DividedPowers I) (x : A) : Prop :=
  x ∈ I ∧ ∃ N ≠ 0, ∀ n ≥ N, hI.dpow n x = 0

@[grind =]
theorem isDPNilpotentElem_iff (hI : DividedPowers I) {x : A} :
    IsDPNilpotentElem hI x ↔ x ∈ I ∧ ∃ N ≠ 0, ∀ n ≥ N, hI.dpow n x = 0 := by
  rfl

/-- Every divided-power nilpotent element `x` of `(I, hI)` is nilpotent (`_root_.IsNilpotent x`). -/
theorem IsDPNilpotentElem.isNilpotent {hI : DividedPowers I} {x : A}
    (hx : IsDPNilpotentElem hI x) : _root_.IsNilpotent x := by
  obtain ⟨hxI, N, _, hN⟩ := hx
  exact ⟨N, by rw [← hI.factorial_mul_dpow_eq_pow hxI, hN N le_rfl, mul_zero]⟩

/-- The ideal `Nil_DP(I, hI)` of divided-power nilpotent elements of `(I, hI)`. -/
def nilradical (hI : DividedPowers I) : Ideal A where
  carrier := {x : A | IsDPNilpotentElem hI x}
  zero_mem' := ⟨I.zero_mem, 1, one_ne_zero, fun _ hn ↦ hI.dpow_eval_zero (by omega)⟩
  add_mem' := by
    rintro x y ⟨hxI, N₁, hN₁0, hN₁⟩ ⟨hyI, N₂, _, hN₂⟩
    refine ⟨I.add_mem hxI hyI, N₁ + N₂, fun h ↦ hN₁0 (add_eq_zero.mp h).1, fun n hn ↦ ?_⟩
    rw [hI.dpow_add hxI hyI]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hsum : uv.1 + uv.2 = n := Finset.mem_antidiagonal.mp huv
    rcases le_or_gt N₁ uv.1 with h1 | h1
    · rw [hN₁ uv.1 h1, zero_mul]
    · rw [hN₂ uv.2 (by omega), mul_zero]
  smul_mem' := by
    rintro a x ⟨hxI, N, hN0, hN⟩
    refine ⟨I.smul_mem a hxI, N, hN0, fun n hn ↦ ?_⟩
    rw [smul_eq_mul, hI.dpow_mul hxI, hN n hn, mul_zero]

/-- Definitional carrier of `PaperLib.DividedPowers.nilradical`. -/
theorem nilradical_def (hI : DividedPowers I) :
    (nilradical hI : Set A) = {x : A | IsDPNilpotentElem hI x} := by
  rfl

@[simp, grind =]
theorem mem_nilradical_iff (hI : DividedPowers I) {x : A} :
    x ∈ nilradical hI ↔ IsDPNilpotentElem hI x := by
  rfl

/-- The ideal `nilradical hI` is a sub-DP-ideal of `(I, hI)`. -/
theorem isSubDPIdeal_nilradical (hI : DividedPowers I) :
    hI.IsSubDPIdeal (nilradical hI) where
  isSubideal _ hx := hx.1
  dpow_mem k hk _ hx := by
    obtain ⟨hxI, N, hN0, hN⟩ := hx
    refine ⟨hI.dpow_mem hk hxI, N, hN0, fun m hm ↦ ?_⟩
    rw [hI.dpow_comp hk hxI,
      hN (m * k) (hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk))), mul_zero]

/-- The divided-power nilradical bundled as a `DividedPowers.SubDPIdeal`. -/
def SubDPIdeal.nilradical (hI : DividedPowers I) : hI.SubDPIdeal :=
  SubDPIdeal.mk' (isSubDPIdeal_nilradical hI)

@[simp, grind =]
theorem SubDPIdeal.nilradical_carrier (hI : DividedPowers I) :
    (SubDPIdeal.nilradical hI).carrier = DividedPowers.nilradical hI := by
  rfl

@[simp, grind =]
theorem SubDPIdeal.mem_nilradical_iff (hI : DividedPowers I) {x : A} :
    x ∈ SubDPIdeal.nilradical hI ↔ IsDPNilpotentElem hI x := by
  rfl

private lemma prod_dpow_eq_zero_of_finset_threshold (hI : DividedPowers I)
    {F : Finset A} (hFI : (F : Set A) ⊆ I) {N : A → ℕ}
    (hN_zero : ∀ s ∈ F, ∀ n ≥ N s, hI.dpow n s = 0) :
    ∀ (l : List (ℕ × A)), (∀ nx ∈ l, nx.2 ∈ Ideal.span (F : Set A)) →
      ∀ (k : A → ℕ),
        1 + ∑ s ∈ F, (N s - 1) ≤ (l.map Prod.fst).sum + ∑ s ∈ F, k s →
        (l.map fun nx ↦ hI.dpow nx.1 nx.2).prod * (∏ s ∈ F, hI.dpow (k s) s) = 0 := by
  classical
  intro l hl
  induction l with
  | nil =>
    intro k hsum
    simp only [List.map_nil, List.sum_nil, zero_add, List.prod_nil, one_mul] at hsum ⊢
    have hex : ∃ s ∈ F, N s ≤ k s := by
      by_contra! hlt
      have hle : ∑ s ∈ F, k s ≤ ∑ s ∈ F, (N s - 1) :=
        Finset.sum_le_sum fun s hs ↦ Nat.le_sub_one_of_lt (hlt s hs)
      omega
    obtain ⟨s, hs, hsk⟩ := hex
    exact Finset.prod_eq_zero hs (hN_zero s hs (k s) hsk)
  | cons nx l ih =>
    obtain ⟨n, x⟩ := nx
    obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.mp (hl (n, x) List.mem_cons_self)
    have hl' : ∀ ny ∈ l, ny.2 ∈ Ideal.span (F : Set A) :=
      fun ny hny ↦ hl ny (List.mem_cons_of_mem _ hny)
    intro k hsum
    simp only [List.map_cons, List.sum_cons, List.prod_cons, smul_eq_mul] at hsum ⊢
    rw [hI.dpow_sum fun s hs ↦ I.mul_mem_left (a s) (hFI hs), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hprod_mul :
        (∏ s ∈ F, hI.dpow (Multiset.count s ↑m) (a s * s)) =
          (∏ s ∈ F, a s ^ Multiset.count s ↑m) * ∏ s ∈ F, hI.dpow (Multiset.count s ↑m) s := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s hs ↦ hI.dpow_mul (hFI hs)
    have hmerge :
        (∏ s ∈ F, hI.dpow (Multiset.count s ↑m) s) * (∏ s ∈ F, hI.dpow (k s) s) =
          (∏ s ∈ F, ((Multiset.count s ↑m + k s).choose (Multiset.count s ↑m) : A)) *
            ∏ s ∈ F, hI.dpow (Multiset.count s ↑m + k s) s := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s hs ↦ hI.mul_dpow (hFI hs)
    have hcount_sum : ∑ s ∈ F, Multiset.count s (m : Multiset A) = n := by
      calc
        ∑ s ∈ F, Multiset.count s (m : Multiset A)
            = ∑ s ∈ (m : Multiset A).toFinset, Multiset.count s (m : Multiset A) := by
              refine (Finset.sum_subset
                (fun z hz ↦ (Finset.mem_sym_iff.mp hm) z (Multiset.mem_toFinset.mp hz)) ?_).symm
              exact fun z _ hz ↦ Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)
        _ = (m : Multiset A).card := Multiset.toFinset_sum_count_eq (m : Multiset A)
        _ = n := m.prop
    have hzero := ih hl' (fun s ↦ Multiset.count s ↑m + k s) (by
      rw [Finset.sum_add_distrib, hcount_sum]; omega)
    set P_l := (l.map fun ny ↦ hI.dpow ny.1 ny.2).prod
    calc
      (∏ s ∈ F, hI.dpow (Multiset.count s ↑m) (a s * s)) * P_l * (∏ s ∈ F, hI.dpow (k s) s)
          = (∏ s ∈ F, a s ^ Multiset.count s ↑m) *
              (P_l * ((∏ s ∈ F, hI.dpow (Multiset.count s ↑m) s) *
                (∏ s ∈ F, hI.dpow (k s) s))) := by rw [hprod_mul]; ring
      _ = (∏ s ∈ F, a s ^ Multiset.count s ↑m) *
            ((∏ s ∈ F, ((Multiset.count s ↑m + k s).choose (Multiset.count s ↑m) : A)) *
              (P_l * ∏ s ∈ F, hI.dpow (Multiset.count s ↑m + k s) s)) := by rw [hmerge]; ring
      _ = 0 := by rw [hzero, mul_zero, mul_zero]

/-- If `I = Ideal.span S` for a finite set `S : Set A`, then `(I, hI)` is divided-power nilpotent if
and only if every generator `s ∈ S` is divided-power nilpotent. -/
theorem isNilpotent_of_span_finite_iff (hI : DividedPowers I) {S : Set A}
    (hfin : S.Finite) (hspan : I = Ideal.span S) :
    IsNilpotent hI ↔ ∀ s ∈ S, IsDPNilpotentElem hI s := by
  refine ⟨fun ⟨m, hm0, hm_bot⟩ s hs ↦ ?_, fun hS ↦ ?_⟩
  · have hsI : s ∈ I := hspan ▸ Ideal.subset_span hs
    refine ⟨hsI, m, hm0, fun n hn ↦ ?_⟩
    have hmem : hI.dpow n s ∈ filtration hI m := dpow_mem_filtration hI hn hsI
    rwa [hm_bot, Ideal.mem_bot] at hmem
  · classical
    let F : Finset A := hfin.toFinset
    have hFI : (F : Set A) ⊆ I := by rw [hfin.coe_toFinset, hspan]; exact Ideal.subset_span
    have hspanF : I = Ideal.span (F : Set A) := by rwa [hfin.coe_toFinset]
    let N : A → ℕ := fun s ↦ if hs : s ∈ S then (hS s hs).2.choose else 1
    have hN_zero : ∀ s ∈ F, ∀ n ≥ N s, hI.dpow n s = 0 := fun s hs n hn ↦ by
      have hsS : s ∈ S := hfin.mem_toFinset.mp hs
      simp only [N, dite_eq_left hsS] at hn
      exact (hS s hsS).2.choose_spec.2 n hn
    refine ⟨⟨1 + ∑ s ∈ F, (N s - 1), by omega, ?_⟩⟩
    rw [filtration_def, Ideal.span_eq_bot]
    rintro y ⟨l, hl, hm, rfl⟩
    have hprod_one : ∏ s ∈ F, hI.dpow 0 s = 1 :=
      Finset.prod_eq_one fun s hs ↦ hI.dpow_zero (hFI hs)
    have hzero := prod_dpow_eq_zero_of_finset_threshold hI hFI hN_zero l
      (fun nx hnx ↦ hspanF ▸ hl nx hnx) (fun _ ↦ 0) (by simpa)
    rwa [hprod_one, mul_one] at hzero

end Nilpotence

end DividedPowers

/-! ### 3. `p`-Coprimality of Prime-Power Uniform Bell Numbers and Base-`p` Multinomials -/

namespace Nat

open _root_.Nat
open scoped _root_.Nat

/-- For every prime `p` and natural number `k`, `p` does not divide
`_root_.Nat.uniformBell p (p ^ k)`. -/
theorem Prime.not_dvd_uniformBell_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ p ∣ _root_.Nat.uniformBell p (p ^ k) := by
  have hbell := _root_.Nat.uniformBell_mul_eq p (pow_ne_zero k hp.ne_zero)
  have hbell_pos : 0 < _root_.Nat.uniformBell p (p ^ k) :=
    _root_.Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_mul, zero_mul] at hbell
      exact _root_.Nat.factorial_ne_zero _ hbell.symm
  have hfin_bell : FiniteMultiplicity p (_root_.Nat.uniformBell p (p ^ k)) :=
    _root_.Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, hbell_pos⟩
  have hfin_fac (m : ℕ) : FiniteMultiplicity p (m !) :=
    _root_.Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, _root_.Nat.factorial_pos m⟩
  have heq := congrArg (emultiplicity p) hbell
  rw [hp.emultiplicity_mul, hp.emultiplicity_mul, hp.emultiplicity_pow, ← _root_.pow_succ',
    hfin_bell.emultiplicity_eq_multiplicity,
    (hfin_fac (p ^ k)).emultiplicity_eq_multiplicity,
    (hfin_fac p).emultiplicity_eq_multiplicity,
    (hfin_fac (p ^ (k + 1))).emultiplicity_eq_multiplicity,
    hp.multiplicity_factorial_pow, hp.multiplicity_factorial_pow] at heq
  rw [show multiplicity p (p !) = 1 by simpa using hp.multiplicity_factorial_pow (n := 1)] at heq
  have hnat : multiplicity p (_root_.Nat.uniformBell p (p ^ k)) + p * ∑ i ∈ range k, p ^ i + 1 =
      ∑ i ∈ range (k + 1), p ^ i := by exact_mod_cast heq
  have hsum : ∑ i ∈ range (k + 1), p ^ i = p * ∑ i ∈ range k, p ^ i + 1 := by
    rw [sum_range_succ', pow_zero, mul_sum]
    exact congrArg (· + 1) (sum_congr rfl fun _ _ ↦ _root_.pow_succ' _ _)
  intro hdvd
  have h1 : 1 ≤ multiplicity p (_root_.Nat.uniformBell p (p ^ k)) :=
    (hfin_bell.pow_dvd_iff_le_multiplicity (k := 1)).mp (by simpa only [pow_one] using hdvd)
  omega

/-- Every prime `p` is coprime to `_root_.Nat.uniformBell p (p ^ k)` for every `k : ℕ`. -/
theorem Prime.coprime_uniformBell_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p.Coprime (_root_.Nat.uniformBell p (p ^ k)) :=
  hp.coprime_iff_not_dvd.mpr (Prime.not_dvd_uniformBell_pow hp k)

/-- The multinomial coefficient `(∑ k ∈ range (t + 1), d k * p ^ k)! / ∏ k ∈ range (t + 1),
((p ^ k)!) ^ (d k)` associated to a base-`p` weighted sum of prime powers. -/
def basePMultinomial (p t : ℕ) (d : ℕ → ℕ) : ℕ :=
  (∑ k ∈ range (t + 1), d k * p ^ k)! / ∏ k ∈ range (t + 1), (p ^ k)! ^ d k

/-- Definitional formula for `PaperLib.Nat.basePMultinomial`. -/
theorem basePMultinomial_def (p t : ℕ) (d : ℕ → ℕ) :
    basePMultinomial p t d =
      (∑ k ∈ range (t + 1), d k * p ^ k)! / ∏ k ∈ range (t + 1), (p ^ k)! ^ d k := by
  rfl

/-- Exact divisibility `∏ k ∈ range (t + 1), (p ^ k)! ^ d k ∣ (∑ k ∈ range (t + 1), d k * p ^ k)!`.
-/
theorem prod_factorial_pow_dvd_factorial_sum (p t : ℕ) (d : ℕ → ℕ) :
    (∏ k ∈ range (t + 1), (p ^ k)! ^ d k) ∣ (∑ k ∈ range (t + 1), d k * p ^ k)! := by
  let S : Finset (Σ k : ℕ, Fin (d k)) := (range (t + 1)).sigma fun _ ↦ Finset.univ
  let f : (Σ k : ℕ, Fin (d k)) → ℕ := fun x ↦ p ^ x.1
  have hprod : ∏ x ∈ S, (f x)! = ∏ k ∈ range (t + 1), (p ^ k)! ^ d k := by
    simp [S, f, Finset.prod_sigma]
  have hsum : ∑ x ∈ S, f x = ∑ k ∈ range (t + 1), d k * p ^ k := by
    simp [S, f, Finset.sum_sigma]
  rw [← hprod, ← hsum]
  exact _root_.Nat.prod_factorial_dvd_factorial_sum S f

/-- Exact factorial identity `basePMultinomial p t d * ∏ k ≤ t, (p ^ k)! ^ d k = n!`. -/
theorem basePMultinomial_mul_eq (p t : ℕ) (d : ℕ → ℕ) :
    basePMultinomial p t d * ∏ k ∈ range (t + 1), (p ^ k)! ^ d k =
      (∑ k ∈ range (t + 1), d k * p ^ k)! :=
  _root_.Nat.div_mul_cancel (prod_factorial_pow_dvd_factorial_sum p t d)

@[simp, grind =]
theorem basePMultinomial_zero_digits (p t : ℕ) :
    basePMultinomial p t (fun _ ↦ 0) = 1 := by
  simp [basePMultinomial]

private lemma ofDigits_map_range (p : ℕ) (d : ℕ → ℕ) (m : ℕ) :
    _root_.Nat.ofDigits p ((List.range m).map d) = ∑ k ∈ range m, d k * p ^ k := by
  rw [_root_.Nat.ofDigits_eq_sum_mapIdx]
  change (((List.range m).map d).mapIdx fun i a ↦ a * p ^ i).sum =
    ((List.range m).map fun k ↦ d k * p ^ k).sum
  congr 1
  apply List.ext_getElem <;> simp

private lemma sum_digits_of_base_expansion {p t : ℕ} (hp : 1 < p) {d : ℕ → ℕ}
    (hd : ∀ k ≤ t, d k < p) :
    (_root_.Nat.digits p (∑ k ∈ range (t + 1), d k * p ^ k)).sum = ∑ k ∈ range (t + 1), d k := by
  let L : List ℕ := (List.range (t + 1)).map d
  have hlt : ∀ x ∈ L, x < p := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hd k (_root_.Nat.lt_succ_iff.mp (List.mem_range.mp hk))
  have hlen : L.length = t + 1 := by simp [L]
  rw [← ofDigits_map_range p d (t + 1)]
  exact _root_.Nat.sum_digits_ofDigits_eq_sum hp ⟨hlen, hlt⟩

/-- For any prime `p` and digit family `d : ℕ → ℕ` satisfying `d k < p` for all `k ≤ t`, `p` does
not divide `PaperLib.Nat.basePMultinomial p t d`. -/
theorem Prime.not_dvd_basePMultinomial {p t : ℕ} (hp : p.Prime) {d : ℕ → ℕ}
    (hd : ∀ k ≤ t, d k < p) :
    ¬ p ∣ basePMultinomial p t d := by
  set n := ∑ k ∈ range (t + 1), d k * p ^ k
  set P := ∏ k ∈ range (t + 1), (p ^ k)! ^ d k
  have hmul : basePMultinomial p t d * P = n ! := basePMultinomial_mul_eq p t d
  have hC_pos : 0 < basePMultinomial p t d :=
    _root_.Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_mul] at hmul
      exact _root_.Nat.factorial_ne_zero n hmul.symm
  have hfin_C : FiniteMultiplicity p (basePMultinomial p t d) :=
    _root_.Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, hC_pos⟩
  have hfin_P : FiniteMultiplicity p P :=
    _root_.Nat.finiteMultiplicity_iff.2
      ⟨hp.ne_one, prod_pos fun _ _ ↦ pow_pos (_root_.Nat.factorial_pos _) _⟩
  have hfin_fac (m : ℕ) : FiniteMultiplicity p (m !) :=
    _root_.Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, _root_.Nat.factorial_pos m⟩
  have heq := congrArg (emultiplicity p) hmul
  rw [hp.emultiplicity_mul, hfin_C.emultiplicity_eq_multiplicity,
    hfin_P.emultiplicity_eq_multiplicity, (hfin_fac n).emultiplicity_eq_multiplicity] at heq
  have hnat :
      multiplicity p (basePMultinomial p t d) + multiplicity p P = multiplicity p (n !) := by
    exact_mod_cast heq
  have hP_mul : multiplicity p P = ∑ k ∈ range (t + 1), d k * multiplicity p (p ^ k)! := by
    rw [← ENat.natCast_inj, ← hfin_P.emultiplicity_eq_multiplicity]
    simp only [P, Finset.emultiplicity_prod hp.prime, hp.emultiplicity_pow]
    push_cast
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(hfin_fac (p ^ k)).emultiplicity_eq_multiplicity]
  have hleg_P : (p - 1) * multiplicity p P = n - ∑ k ∈ range (t + 1), d k := by
    rw [hP_mul, mul_sum]
    have hterm : ∀ k ∈ range (t + 1),
        (p - 1) * (d k * multiplicity p (p ^ k)!) = d k * p ^ k - d k := fun k _ ↦ by
      have hk_leg := hp.sub_one_mul_multiplicity_factorial (n := p ^ k)
      have hdig_pk : (_root_.Nat.digits p (p ^ k)).sum = 1 := by
        conv_lhs =>
          rw [← mul_one (p ^ k), _root_.Nat.digits_base_pow_mul hp.one_lt zero_lt_one]
        simp [_root_.Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
      rw [hdig_pk] at hk_leg
      rw [← mul_assoc, mul_comm (p - 1), mul_assoc, hk_leg, _root_.Nat.mul_sub_one]
    rw [sum_congr rfl hterm]
    exact Finset.sum_tsub_distrib _ fun k _ ↦ _root_.Nat.le_mul_of_pos_right _ (pow_pos hp.pos k)
  have hleg_n : (p - 1) * multiplicity p (n !) = n - ∑ k ∈ range (t + 1), d k := by
    rw [hp.sub_one_mul_multiplicity_factorial, sum_digits_of_base_expansion hp.one_lt hd]
  have hmul_eq : multiplicity p P = multiplicity p (n !) :=
    _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.sub_pos_of_lt hp.one_lt)
      (hleg_P.trans hleg_n.symm)
  intro hdvd
  have h1 : 1 ≤ multiplicity p (basePMultinomial p t d) :=
    (hfin_C.pow_dvd_iff_le_multiplicity (k := 1)).mp (by simpa only [pow_one] using hdvd)
  omega

/-- For any prime `p` and digit family `d : ℕ → ℕ` with `d k < p` (`k ≤ t`), `p` is coprime to
`PaperLib.Nat.basePMultinomial p t d`. -/
theorem Prime.coprime_basePMultinomial {p t : ℕ} (hp : p.Prime) {d : ℕ → ℕ}
    (hd : ∀ k ≤ t, d k < p) :
    p.Coprime (basePMultinomial p t d) :=
  hp.coprime_iff_not_dvd.mpr (Prime.not_dvd_basePMultinomial hp hd)

end Nat

namespace DividedPowers

open _root_.DividedPowers

/-! ### 4. Base-`p` Divided Power Expansion and Prime-Nilpotent Iterate Criterion -/

section BasePProduct

variable {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)

/-- In any divided power ideal `(I, hI)` over a commutative semiring `A`, for any `x ∈ I`, base `p`,
bound `t`, and multiplicity family `d : ℕ → ℕ`, the product `∏ k ≤ t, (hI.dpow (p ^ k) x) ^ d k`
equals `PaperLib.Nat.basePMultinomial p t d` times `hI.dpow (∑ k ≤ t, d k * p ^ k) x`. -/
theorem prod_dpow_pow_eq_basePMultinomial {x : A} (hx : x ∈ I) (p t : ℕ) (d : ℕ → ℕ) :
    ∏ k ∈ range (t + 1), hI.dpow (p ^ k) x ^ d k =
      Nat.basePMultinomial p t d * hI.dpow (∑ k ∈ range (t + 1), d k * p ^ k) x := by
  let S : Finset (Σ k : ℕ, Fin (d k)) := (range (t + 1)).sigma fun _ ↦ Finset.univ
  let f : (Σ k : ℕ, Fin (d k)) → ℕ := fun y ↦ p ^ y.1
  have hprod_dpow : (∏ y ∈ S, hI.dpow (f y) x) =
      ∏ k ∈ range (t + 1), hI.dpow (p ^ k) x ^ d k := by simp [S, f, Finset.prod_sigma]
  have hsum : ∑ y ∈ S, f y = ∑ k ∈ range (t + 1), d k * p ^ k := by simp [S, f, Finset.sum_sigma]
  have hmult : _root_.Nat.multinomial S f = Nat.basePMultinomial p t d := by
    simp only [_root_.Nat.multinomial, Nat.basePMultinomial, hsum]
    congr 1
    simp [S, f, Finset.prod_sigma]
  rw [← hprod_dpow, hI.prod_dpow hx, hmult, hsum]

/-- Canonical base-`p` digit expansion of `hI.dpow n x` (`x ∈ I`, `p.Prime`): using
`d k = (_root_.Nat.digits p n).getD k 0` and `t = (_root_.Nat.digits p n).length`, the product of
prime-power divided powers equals `C_n * hI.dpow n x` with `¬ (p ∣ C_n)`. -/
theorem prod_dpow_digits_eq {p : ℕ} (hp : p.Prime) (n : ℕ) {x : A} (hx : x ∈ I) :
    ¬ p ∣ Nat.basePMultinomial p (_root_.Nat.digits p n).length
        (fun k ↦ (_root_.Nat.digits p n).getD k 0) ∧
      ∏ k ∈ range ((_root_.Nat.digits p n).length + 1),
          hI.dpow (p ^ k) x ^ (_root_.Nat.digits p n).getD k 0 =
        Nat.basePMultinomial p (_root_.Nat.digits p n).length
            (fun k ↦ (_root_.Nat.digits p n).getD k 0) *
          hI.dpow n x := by
  refine ⟨Nat.Prime.not_dvd_basePMultinomial hp fun k _ ↦ ?_, ?_⟩
  · rw [_root_.Nat.getD_digits n k hp.two_le]
    exact _root_.Nat.mod_lt _ hp.pos
  · have hsum : ∑ k ∈ range ((_root_.Nat.digits p n).length + 1),
        (_root_.Nat.digits p n).getD k 0 * p ^ k = n := by
      rw [Finset.sum_range_succ, List.getD_eq_default _ _ le_rfl, zero_mul, add_zero,
        ← Nat.ofDigits_map_range]
      have hlist : (List.range (_root_.Nat.digits p n).length).map
          (fun k ↦ (_root_.Nat.digits p n).getD k 0) = _root_.Nat.digits p n :=
        List.ext_getElem (by simp) fun i _ hi ↦ by simp [hi]
      rw [hlist, _root_.Nat.ofDigits_digits]
    simpa only [hsum] using
      prod_dpow_pow_eq_basePMultinomial hI hx p (_root_.Nat.digits p n).length
        (fun k ↦ (_root_.Nat.digits p n).getD k 0)

end BasePProduct

section PrimeNilpotentCriterion

variable {A : Type*} [CommRing A] {I : Ideal A} (hI : DividedPowers I)

private def iterateBellFactor (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => iterateBellFactor p e ^ p * _root_.Nat.uniformBell p (p ^ e)

private lemma coprime_iterateBellFactor {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, p.Coprime (iterateBellFactor p e)
  | 0 => _root_.Nat.coprime_one_right p
  | e + 1 =>
    ((coprime_iterateBellFactor hp e).pow_right p).mul_right
      (Nat.Prime.coprime_uniformBell_pow hp e)

private lemma iterate_dpow_eq_iterateBellFactor {p : ℕ} (hp : p ≠ 0) {x : A} (hx : x ∈ I) :
    ∀ e : ℕ, (hI.dpow p)^[e] x = iterateBellFactor p e * hI.dpow (p ^ e) x
  | 0 => by simp [iterateBellFactor, hI.dpow_one hx]
  | e + 1 => by
    rw [Function.iterate_succ_apply', iterate_dpow_eq_iterateBellFactor hp hx e]
    have hpe : p ^ e ≠ 0 := pow_ne_zero e hp
    rw [hI.dpow_mul (hI.dpow_mem hpe hx), hI.dpow_comp hpe hx, pow_succ']
    simp only [iterateBellFactor, _root_.Nat.cast_mul, _root_.Nat.cast_pow, mul_assoc]

/-- Over a commutative ring `A` in which a prime `p` is nilpotent, for every `x ∈ I` the following
are equivalent:
1. `IsDPNilpotentElem hI x`;
2. `∃ e : ℕ, (hI.dpow p)^[e] x = 0`;
3. `∃ e : ℕ, hI.dpow (p ^ e) x = 0`. -/
theorem isDPNilpotentElem_tfae_of_isNilpotent_prime {p : ℕ} (hp : p.Prime)
    (hp_nil : _root_.IsNilpotent (p : A)) {x : A} (hx : x ∈ I) :
    List.TFAE
      [IsDPNilpotentElem hI x,
       ∃ e : ℕ, (hI.dpow p)^[e] x = 0,
       ∃ e : ℕ, hI.dpow (p ^ e) x = 0] := by
  tfae_have 1 → 3 := fun ⟨_, N, _, hN⟩ ↦
    ⟨N, hN (p ^ N) (_root_.Nat.le_of_lt (_root_.Nat.lt_pow_self hp.one_lt))⟩
  tfae_have 2 ↔ 3 := exists_congr fun e ↦ by
    rw [iterate_dpow_eq_iterateBellFactor hI hp.ne_zero hx]
    exact (IsUnit.natCast_of_isNilpotent_of_coprime hp_nil
      (coprime_iterateBellFactor hp e)).mul_right_eq_zero
  tfae_have 3 → 1 := by
    rintro ⟨e, he⟩
    have hpow_zero : ∀ k ≥ e, hI.dpow (p ^ k) x = 0 := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := _root_.Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => simpa using he
      | succ d ih =>
        have hcomp := hI.dpow_comp (m := p) (pow_ne_zero (e + d) hp.ne_zero) hx
        rw [ih, hI.dpow_eval_zero hp.ne_zero, ← pow_succ',
          show e + d + 1 = e + (d + 1) by omega] at hcomp
        exact (IsUnit.natCast_of_isNilpotent_of_coprime hp_nil
          (Nat.Prime.coprime_uniformBell_pow hp (e + d))).mul_right_eq_zero.mp hcomp.symm
    refine ⟨hx, p ^ e, pow_ne_zero e hp.ne_zero, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by have := pow_pos hp.pos e; omega
    obtain ⟨hndvd, hprod⟩ := prod_dpow_digits_eq hI hp n hx
    have he_lt_t : e < (_root_.Nat.digits p n).length :=
      (_root_.Nat.lt_digits_length_iff hp.one_lt n).mpr hn
    have hdk0_ne : (_root_.Nat.digits p n).getD ((_root_.Nat.digits p n).length - 1) 0 ≠ 0 := by
      have hlast := _root_.Nat.getLast_digit_ne_zero p hn0
      rw [List.getLast_eq_getElem (_root_.Nat.digits_ne_nil_iff_ne_zero.mpr hn0)] at hlast
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hk0 : (_root_.Nat.digits p n).length - 1 ∈ range ((_root_.Nat.digits p n).length + 1) :=
      Finset.mem_range.mpr (by omega)
    have hprod_zero :
        ∏ k ∈ range ((_root_.Nat.digits p n).length + 1),
          hI.dpow (p ^ k) x ^ (_root_.Nat.digits p n).getD k 0 = 0 :=
      Finset.prod_eq_zero hk0
        (by rw [hpow_zero ((_root_.Nat.digits p n).length - 1) (by omega), zero_pow hdk0_ne])
    rw [hprod_zero] at hprod
    exact (IsUnit.natCast_of_isNilpotent_of_coprime hp_nil
      (hp.coprime_iff_not_dvd.mpr hndvd)).mul_right_eq_zero.mp hprod.symm
  tfae_finish

/-- Over a commutative ring `A` in which a prime `p` is nilpotent, `x ∈ I` is divided-power
nilpotent if and only if some iterate `(hI.dpow p)^[e] x` vanishes. -/
theorem isDPNilpotentElem_iff_exists_iterate_dpow_eq_zero {p : ℕ} (hp : p.Prime)
    (hp_nil : _root_.IsNilpotent (p : A)) {x : A} (hx : x ∈ I) :
    IsDPNilpotentElem hI x ↔ ∃ e : ℕ, (hI.dpow p)^[e] x = 0 :=
  (isDPNilpotentElem_tfae_of_isNilpotent_prime hI hp hp_nil hx).out 1 2

/-- Over a commutative ring `A` in which a prime `p` is nilpotent, `x ∈ I` is divided-power
nilpotent if and only if some prime-power divided power `hI.dpow (p ^ e) x` vanishes. -/
theorem isDPNilpotentElem_iff_exists_dpow_pow_eq_zero {p : ℕ} (hp : p.Prime)
    (hp_nil : _root_.IsNilpotent (p : A)) {x : A} (hx : x ∈ I) :
    IsDPNilpotentElem hI x ↔ ∃ e : ℕ, hI.dpow (p ^ e) x = 0 :=
  (isDPNilpotentElem_tfae_of_isNilpotent_prime hI hp hp_nil hx).out 1 3

/-- Over a commutative ring `A` in which a prime `p` is nilpotent, for `x ∈ I`, vanishing of an
iterate `(hI.dpow p)^[e] x` is equivalent to vanishing of a prime-power divided power
`hI.dpow (p ^ e) x`. -/
theorem exists_iterate_dpow_eq_zero_iff_exists_dpow_pow_eq_zero {p : ℕ} (hp : p.Prime)
    (hp_nil : _root_.IsNilpotent (p : A)) {x : A} (hx : x ∈ I) :
    (∃ e : ℕ, (hI.dpow p)^[e] x = 0) ↔ ∃ e : ℕ, hI.dpow (p ^ e) x = 0 :=
  (isDPNilpotentElem_tfae_of_isNilpotent_prime hI hp hp_nil hx).out 2 3

/-- Finite-span prime-nilpotent iterate criterion: if `p` is prime and nilpotent in `A` and
`I = Ideal.span S` for a finite subset `S`, then `(I, hI)` is divided-power nilpotent if and only
if for every `s ∈ S` some iterate `(hI.dpow p)^[e] s` vanishes. -/
theorem isNilpotent_iff_exists_iterate_dpow_eq_zero {p : ℕ} (hp : p.Prime)
    (hp_nil : _root_.IsNilpotent (p : A)) {S : Set A} (hfin : S.Finite) (hspan : I = Ideal.span S) :
    IsNilpotent hI ↔ ∀ s ∈ S, ∃ e : ℕ, (hI.dpow p)^[e] s = 0 := by
  rw [isNilpotent_of_span_finite_iff hI hfin hspan]
  refine forall₂_congr fun s hs ↦ ?_
  have hsI : s ∈ I := hspan ▸ Ideal.subset_span hs
  exact isDPNilpotentElem_iff_exists_iterate_dpow_eq_zero hI hp hp_nil hsI

end PrimeNilpotentCriterion

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: on `TrivSqZeroExt ℚ ℚ`, there exists a divided power structure
on the non-zero square-zero augmentation ideal `TrivSqZeroExt.kerIdeal ℚ ℚ` satisfying
`PaperLib.DividedPowers.IsNilpotent`. -/
theorem isNilpotent_kerIdeal_trivSqZeroExt_rat :
    Nontrivial (TrivSqZeroExt ℚ ℚ) ∧
      TrivSqZeroExt.kerIdeal ℚ ℚ ≠ ⊥ ∧
      ∃ hI : DividedPowers (TrivSqZeroExt.kerIdeal ℚ ℚ), IsNilpotent hI := by
  classical
  refine ⟨inferInstance, fun hbot ↦ ?_,
    OfSquareZero.dividedPowers
      (show TrivSqZeroExt.kerIdeal ℚ ℚ ^ 2 = 0 by
        rw [Ideal.zero_eq_bot]
        exact TrivSqZeroExt.kerIdeal_sq ℚ ℚ),
    IsNilpotent.of_pow_eq_zero two_ne_zero (by simp) _⟩
  have hmem : (TrivSqZeroExt.inr (1 : ℚ) : TrivSqZeroExt ℚ ℚ) ∈ TrivSqZeroExt.kerIdeal ℚ ℚ := by
    simp [TrivSqZeroExt.mem_kerIdeal_iff_inr]
  rw [hbot, Ideal.mem_bot] at hmem
  have h10 : (1 : ℚ) = 0 := by simpa using congrArg TrivSqZeroExt.snd hmem
  exact one_ne_zero h10

/-- Negative `[Nontrivial]` witness: on `ℚ`, the unique divided power structure on the unit ideal
`⊤ : Ideal ℚ` is not divided-power nilpotent. -/
theorem not_isNilpotent_ratAlgebra_top :
    Nontrivial ℚ ∧ ∃ hI : DividedPowers (⊤ : Ideal ℚ), ¬ IsNilpotent hI := by
  classical
  refine ⟨inferInstance, RatAlgebra.dividedPowers (⊤ : Ideal ℚ), ?_⟩
  rintro ⟨m, _, hm⟩
  rw [filtration_eq_pow_of_ratAlgebra] at hm
  have h1 : (1 : ℚ) ∈ (⊤ : Ideal ℚ) ^ m := by
    simpa using Ideal.pow_mem_pow (Submodule.mem_top : (1 : ℚ) ∈ (⊤ : Ideal ℚ)) m
  rw [hm, Ideal.mem_bot] at h1
  exact one_ne_zero h1

end Witnesses

end DividedPowers

end PaperLib
