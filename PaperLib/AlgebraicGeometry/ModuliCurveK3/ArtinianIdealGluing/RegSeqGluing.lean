module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianFlatLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.NullstellensatzCover
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.SmoothCover

import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.TruncLocalization

/-!
# Regular-Sequence Lifts and Zariski Ideal Gluing on `TruncPoly`

Develops regular-sequence flat lifts `IsRegSeqLift` of ideals to `TruncPoly A n` together with
Zariski gluing and global Artinian flatness exactness:

1. **Regular-sequence lifts**: `IsRegSeqLift` and its stability under localization, equivalences,
   and truncation (`isKoszulLift`, `map_truncToBase`, `trivial`, `of_locAway`,
   `of_locAwayLiftOfDvd`, `of_equiv`, `map_truncProj`).
2. **Koszul generating tuples & local lifting/shifting**: `truncC_truncToBase_zero`,
   `span_eq_of_isKoszulLift`, `exists_compat_gen_lift`, `exists_regSeqLift_succ`, and
   `exists_shift_regSeqLift`.
3. **Zariski ideal gluing & global flatness**: `eq_of_map_truncMap_away_eq`, `gluedIdeal_spec`,
   and `eps_pow_mul_mem_of_regSeqCover`.

## Main declarations

* `AlgebraicGeometry.IsRegSeqLift`, `AlgebraicGeometry.IsRegSeqLift.isKoszulLift`,
  `AlgebraicGeometry.IsRegSeqLift.map_truncToBase`, `AlgebraicGeometry.IsRegSeqLift.trivial`,
  `AlgebraicGeometry.IsRegSeqLift.of_locAway`,
  `AlgebraicGeometry.IsRegSeqLift.of_locAwayLiftOfDvd`,
  `AlgebraicGeometry.IsRegSeqLift.of_equiv`, `AlgebraicGeometry.IsRegSeqLift.map_truncProj`.
* `AlgebraicGeometry.truncC_truncToBase_zero`, `AlgebraicGeometry.span_eq_of_isKoszulLift`,
  `AlgebraicGeometry.exists_compat_gen_lift`, `AlgebraicGeometry.exists_regSeqLift_succ`,
  `AlgebraicGeometry.exists_shift_regSeqLift`.
* `AlgebraicGeometry.eq_of_map_truncMap_away_eq`, `AlgebraicGeometry.gluedIdeal_spec`,
  `AlgebraicGeometry.eps_pow_mul_mem_of_regSeqCover`.
-/

@[expose] public section

open scoped BigOperators

namespace AlgebraicGeometry

section RegSeqGluing

/-- A regular-sequence flat lift of an ideal `I₀ ⊆ A` to `TruncPoly A n`. -/
def IsRegSeqLift {A : Type*} [CommRing A] (I₀ : Ideal A) (n : ℕ) (I : Ideal (TruncPoly A n)) :
    Prop :=
  ∃ (m : ℕ) (h₀ : Fin m → A) (h : Fin m → TruncPoly A n),
    IsRegSeq h₀ ∧ Ideal.span (Set.range h₀) = I₀ ∧
      (∀ j, truncToBase A n (h j) = h₀ j) ∧ Ideal.span (Set.range h) = I

/-- Every regular-sequence lift is a Koszul lift. -/
theorem IsRegSeqLift.isKoszulLift {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A n)} (h : IsRegSeqLift I₀ n I) : IsKoszulLift I₀ n I := by
  rcases h with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  exact ⟨m, h₀, g, hreg.hasKoszulSyzygies, hspan0, hlift, hspan⟩

/-- A regular-sequence lift `I` of `I₀` reduces modulo `ε` to `I₀`. -/
theorem IsRegSeqLift.map_truncToBase {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A n)} (h : IsRegSeqLift I₀ n I) :
    Ideal.map (truncToBase A n) I = I₀ :=
  h.isKoszulLift.map_truncToBase

/-- The trivial constant extension `Ideal.map (truncC A n) I₀` of a regular-sequence ideal is a
regular-sequence lift at every order `n`. -/
theorem IsRegSeqLift.trivial {A : Type*} [CommRing A] {I₀ : Ideal A} {m : ℕ}
    (h₀ : Fin m → A) (hreg : IsRegSeq h₀) (hspan : Ideal.span (Set.range h₀) = I₀) (n : ℕ) :
    IsRegSeqLift I₀ n (Ideal.map (truncC A n) I₀) :=
  ⟨m, h₀, truncC A n ∘ h₀, hreg, hspan, fun j ↦ truncToBase_truncC n (h₀ j),
    by rw [← hspan, Ideal.map_span, Set.range_comp]⟩

/-- Regular-sequence lifts are preserved under localization away from an element `s`. -/
theorem IsRegSeqLift.of_locAway {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A n)} (h : IsRegSeqLift I₀ n I) (s : A) :
    IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away s)) I₀) n
      (Ideal.map (truncMap (algebraMap A (Localization.Away s)) n) I) := by
  rcases h with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  refine ⟨m, algebraMap A (Localization.Away s) ∘ h₀,
    truncMap (algebraMap A (Localization.Away s)) n ∘ g,
    hreg.localization (Submonoid.powers s), ?_, ?_, ?_⟩
  · rw [← hspan0, Ideal.map_span, Set.range_comp]
  · intro j; rw [Function.comp_apply, Function.comp_apply, truncToBase_truncMap, hlift j]
  · rw [← hspan, Ideal.map_span, Set.range_comp]

/-- Regular-sequence lifts are preserved under `locAwayLiftOfDvd` whenever `s ∣ t`. -/
theorem IsRegSeqLift.of_locAwayLiftOfDvd {A : Type*} [CommRing A] {s t : A} (hdvd : s ∣ t)
    {I₀ : Ideal (Localization.Away s)} {n : ℕ} {I : Ideal (TruncPoly (Localization.Away s) n)}
    (h : IsRegSeqLift I₀ n I) :
    IsRegSeqLift (Ideal.map (locAwayLiftOfDvd hdvd) I₀) n
      (Ideal.map (truncMap (locAwayLiftOfDvd hdvd) n) I) := by
  rcases h with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  refine ⟨m, locAwayLiftOfDvd hdvd ∘ h₀, truncMap (locAwayLiftOfDvd hdvd) n ∘ g,
    isRegSeq_locAwayLiftOfDvd hdvd hreg, ?_, ?_, ?_⟩
  · rw [← hspan0, Ideal.map_span, Set.range_comp]
  · intro j; rw [Function.comp_apply, Function.comp_apply, truncToBase_truncMap, hlift j]
  · rw [← hspan, Ideal.map_span, Set.range_comp]

/-- Regular-sequence lifts are preserved under ring isomorphisms `e : R₁ ≃+* R₂`. -/
theorem IsRegSeqLift.of_equiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂)
    {I₀ : Ideal R₁} {n : ℕ} {I : Ideal (TruncPoly R₁ n)} (h : IsRegSeqLift I₀ n I) :
    IsRegSeqLift (Ideal.map e.toRingHom I₀) n (Ideal.map (truncMap e.toRingHom n) I) := by
  rcases h with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  refine ⟨m, e.toRingHom ∘ h₀, truncMap e.toRingHom n ∘ g, hreg.of_equiv e, ?_, ?_, ?_⟩
  · rw [← hspan0, Ideal.map_span, Set.range_comp]
  · intro j; rw [Function.comp_apply, Function.comp_apply, truncToBase_truncMap, hlift j]
  · rw [← hspan, Ideal.map_span, Set.range_comp]

/-- Truncating a regular-sequence lift from order `n + 1` to order `n` yields a regular-sequence
lift. -/
theorem IsRegSeqLift.map_truncProj {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A (n + 1))} (h : IsRegSeqLift I₀ (n + 1) I) :
    IsRegSeqLift I₀ n (Ideal.map (truncProj A n) I) := by
  rcases h with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  refine ⟨m, h₀, truncProj A n ∘ g, hreg, hspan0, fun j ↦ ?_, ?_⟩
  · rw [Function.comp_apply, truncToBase_comp_truncProj, hlift j]
  · rw [← hspan, Ideal.map_span, Set.range_comp]

/-- At order `0`, `truncC A 0` is left-inverse to `truncToBase A 0`. -/
@[simp]
theorem truncC_truncToBase_zero {A : Type*} [CommRing A] (x : TruncPoly A 0) :
    truncC A 0 (truncToBase A 0 x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
    change Ideal.Quotient.mk _ (Polynomial.C (p.eval 0)) = Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_one, Polynomial.X_dvd_iff]
    simp [Polynomial.coeff_zero_eq_eval_zero]

private theorem truncToBase_eq_zero_iff {A : Type*} [CommRing A] (n : ℕ) (z : TruncPoly A n) :
    truncToBase A n z = 0 ↔ ∃ w : TruncPoly A n, z = truncEps A n * w := by
  induction z using Quotient.inductionOn with
  | h p =>
    constructor
    · intro hp
      have hp0 : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp
      rcases Polynomial.X_dvd_iff.mpr hp0 with ⟨q, rfl⟩
      exact ⟨Ideal.Quotient.mk _ q, rfl⟩
    · rintro ⟨w, hw⟩
      rw [hw, map_mul, truncToBase_truncEps, zero_mul]

/-- Any tuple of elements in a Koszul lift `I` lifting a Koszul-acyclic generating tuple `h₀`
of `I₀` generates `I`. -/
theorem span_eq_of_isKoszulLift {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A n)} (hI : IsKoszulLift I₀ n I) {m : ℕ} (h₀ : Fin m → A)
    (hkosz : HasKoszulSyzygies h₀) (hspan0 : Ideal.span (Set.range h₀) = I₀)
    (h : Fin m → TruncPoly A n) (hmem : ∀ j, h j ∈ I)
    (hlift : ∀ j, truncToBase A n (h j) = h₀ j) :
    Ideal.span (Set.range h) = I := by
  induction n with
  | zero =>
    apply le_antisymm
    · exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
    · intro x hx
      have hx0 : truncToBase A 0 x ∈ I₀ := hI.map_truncToBase ▸ Ideal.mem_map_of_mem _ hx
      rw [← hspan0, Ideal.mem_span_range_iff_exists_fun] at hx0
      obtain ⟨c, hc⟩ := hx0
      have hx_eq : x = ∑ j : Fin m, truncC A 0 (c j) * h j := by
        rw [← truncC_truncToBase_zero x, ← hc, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, ← hlift j, truncC_truncToBase_zero]
      rw [hx_eq]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  | succ n ih =>
    let I' : Ideal (TruncPoly A (n + 1)) := Ideal.span (Set.range h)
    have hI'le : I' ≤ I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
    have hI'kosz : IsKoszulLift I₀ (n + 1) I' := ⟨m, h₀, h, hkosz, hspan0, hlift, rfl⟩
    have hIbar : IsKoszulLift I₀ n (Ideal.map (truncProj A n) I) := by
      rcases hI with ⟨m', h₀', g', hkosz', hspan0', hlift', hspan'⟩
      exact ⟨m', h₀', truncProj A n ∘ g', hkosz', hspan0',
        fun j ↦ by rw [Function.comp_apply, truncToBase_comp_truncProj, hlift' j],
        by rw [← hspan', Ideal.map_span, Set.range_comp]⟩
    have hbar_eq : Ideal.map (truncProj A n) I' = Ideal.map (truncProj A n) I := by
      rw [Ideal.map_span, ← Set.range_comp]
      exact ih hIbar (truncProj A n ∘ h)
        (fun j ↦ Ideal.mem_map_of_mem _ (hmem j))
        (fun j ↦ by rw [Function.comp_apply, truncToBase_comp_truncProj, hlift j])
    refine le_antisymm hI'le fun x hx ↦ ?_
    have hpx : truncProj A n x ∈ Ideal.map (truncProj A n) I' :=
      hbar_eq ▸ Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hyI', hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (truncProj_surjective A n)).mp hpx
    obtain ⟨a, ha⟩ := (truncProj_eq_zero_iff n (x - y)).mp (by rw [map_sub, hyx, sub_self])
    have ha0 : a ∈ I₀ :=
      (hI.eps_pow_mul_mem_iff a).mp (ha ▸ Ideal.sub_mem I hx (hI'le hyI'))
    have hxy : x - y ∈ I' := ha ▸ (hI'kosz.eps_pow_mul_mem_iff a).mpr ha0
    simpa [sub_add_cancel] using Ideal.add_mem I' hxy hyI'

/-- Any compatible generating tuple at order `n` lifts to a generating tuple at order `n + 1` of
a Koszul lift `I`. -/
theorem exists_compat_gen_lift {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A (n + 1))} (hI : IsKoszulLift I₀ (n + 1) I) {m : ℕ}
    (h₀ : Fin m → A) (hkosz : HasKoszulSyzygies h₀) (hspan0 : Ideal.span (Set.range h₀) = I₀)
    (hbar : Fin m → TruncPoly A n) (hbar_mem : ∀ j, hbar j ∈ Ideal.map (truncProj A n) I)
    (hbar_base : ∀ j, truncToBase A n (hbar j) = h₀ j) :
    ∃ h : Fin m → TruncPoly A (n + 1),
      (∀ j, truncProj A n (h j) = hbar j) ∧ Ideal.span (Set.range h) = I := by
  have hex : ∀ j, ∃ x ∈ I, truncProj A n x = hbar j := fun j ↦
    (Ideal.mem_map_iff_of_surjective _ (truncProj_surjective A n)).mp (hbar_mem j)
  choose h hh_mem hh_proj using hex
  refine ⟨h, hh_proj, span_eq_of_isKoszulLift hI h₀ hkosz hspan0 h hh_mem fun j ↦ ?_⟩
  rw [← truncToBase_comp_truncProj, hh_proj j, hbar_base j]

/-- Any regular-sequence lift at order `n` admits a regular-sequence lift to order `n + 1`. -/
theorem exists_regSeqLift_succ {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A n)} (hI : IsRegSeqLift I₀ n I) :
    ∃ J : Ideal (TruncPoly A (n + 1)),
      IsRegSeqLift I₀ (n + 1) J ∧ Ideal.map (truncProj A n) J = I := by
  rcases hI with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  choose g' hg' using fun j : Fin m ↦ truncProj_surjective A n (g j)
  refine ⟨Ideal.span (Set.range g'), ⟨m, h₀, g', hreg, hspan0, fun j ↦ ?_, rfl⟩, ?_⟩
  · rw [← truncToBase_comp_truncProj, hg' j, hlift j]
  · rw [Ideal.map_span, ← hspan]
    congr 1; ext z; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hzj⟩ ↦ ⟨j, hzj ▸ (hg' j).symm⟩,
      fun ⟨j, hzj⟩ ↦ ⟨g' j, ⟨j, rfl⟩, hzj ▸ hg' j⟩⟩

/-- Any regular-sequence lift `I` at order `n + 1` can be shifted by any normal section
`τ : I₀ →ₗ[A] (A ⧸ I₀)` to a regular-sequence lift `I'` agreeing with `I` modulo `ε ^ (n + 1)`. -/
theorem exists_shift_regSeqLift {A : Type*} [CommRing A] {I₀ : Ideal A} {n : ℕ}
    {I : Ideal (TruncPoly A (n + 1))} (hI : IsRegSeqLift I₀ (n + 1) I)
    (τ : I₀ →ₗ[A] (A ⧸ I₀)) :
    ∃ (I' : Ideal (TruncPoly A (n + 1))) (hI' : IsRegSeqLift I₀ (n + 1) I')
      (hagree : Ideal.map (truncProj A n) I = Ideal.map (truncProj A n) I'),
      normalDiff hI.isKoszulLift hI'.isKoszulLift hagree = τ := by
  rcases hI with ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  have hI_orig : IsRegSeqLift I₀ (n + 1) I := ⟨m, h₀, g, hreg, hspan0, hlift, hspan⟩
  obtain ⟨I', hI'k, hagree, hnd⟩ := exists_shift_koszulLift hI_orig.isKoszulLift τ
  have hex : ∀ j : Fin m, ∃ x ∈ I', truncToBase A (n + 1) x = h₀ j := fun j ↦ by
    have hx : h₀ j ∈ Ideal.map (truncToBase A (n + 1)) I' :=
      hI'k.map_truncToBase.symm ▸ (hspan0 ▸ Ideal.subset_span ⟨j, rfl⟩)
    exact (Ideal.mem_map_iff_of_surjective _
      (fun a ↦ ⟨truncC A (n + 1) a, truncToBase_truncC (n + 1) a⟩)).mp hx
  choose g' hg'_mem hg'_base using hex
  have hI'r : IsRegSeqLift I₀ (n + 1) I' :=
    ⟨m, h₀, g', hreg, hspan0, hg'_base,
      span_eq_of_isKoszulLift hI'k h₀ hreg.hasKoszulSyzygies hspan0 g' hg'_mem hg'_base⟩
  exact ⟨I', hI'r, hagree, hnd⟩

private theorem truncC_pow_mem_of_le_map_truncToBase {A : Type*} [CommRing A] {I₀ : Ideal A}
    {n : ℕ} {I : Ideal (TruncPoly A n)} (h : I₀ ≤ Ideal.map (truncToBase A n) I)
    {e : A} (he : e ∈ I₀) : truncC A n e ^ (n + 1) ∈ I := by
  have hsurj : Function.Surjective (truncToBase A n) :=
    fun a ↦ ⟨truncC A n a, truncToBase_truncC n a⟩
  obtain ⟨g, hgI, hge⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp (h he)
  obtain ⟨w, hw⟩ := (truncToBase_eq_zero_iff n (truncC A n e - g)).mp
    (by rw [map_sub, truncToBase_truncC, hge, sub_self])
  have hpow0 : (truncC A n e - g) ^ (n + 1) = 0 := by
    rw [hw, mul_pow]
    have heps0 : truncEps A n ^ (n + 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [heps0, zero_mul]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  have hmk : Ideal.Quotient.mk I (truncC A n e) = Ideal.Quotient.mk I (truncC A n e - g) := by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hgI, sub_zero]
  rw [map_pow, hmk, ← map_pow, hpow0, map_zero]

private theorem ideal_sup_truncC_cover_eq_top {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤) (n : ℕ)
    (I : Ideal (TruncPoly A n)) (hpow : ∀ e ∈ I₀, ∃ N : ℕ, truncC A n e ^ N ∈ I) :
    I ⊔ Ideal.span (Set.range (truncC A n ∘ s)) = ⊤ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨e, r, he, hsum⟩ := exists_partition_of_unity I₀ s hcov (fun _ ↦ 1)
  obtain ⟨N, hN⟩ := hpow e he
  let K : Ideal (TruncPoly A n) := I ⊔ Ideal.span (Set.range (truncC A n ∘ s))
  have hS : truncC A n (∑ u : ι, r u * s u ^ 1) ∈ K := by
    rw [map_sum]
    refine Ideal.sum_mem K fun u _ ↦ ?_
    rw [pow_one, map_mul]
    exact Ideal.mul_mem_left K _ (Ideal.mem_sup_right (Ideal.subset_span ⟨u, rfl⟩))
  have h1e : 1 - truncC A n e ∈ K := by
    have heq : 1 - truncC A n e = truncC A n (∑ u : ι, r u * s u ^ 1) := by
      have h1 : ∑ u : ι, r u * s u ^ 1 = 1 - e := by
        rw [← hsum]; ring
      rw [h1, map_sub, map_one]
    rw [heq]; exact hS
  have hmk : Ideal.Quotient.mk K 1 = Ideal.Quotient.mk K (truncC A n e) :=
    Ideal.Quotient.eq.mpr h1e
  have h1K : (1 : TruncPoly A n) ∈ K := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    have hpow1 : Ideal.Quotient.mk K (1 : TruncPoly A n) ^ N = 0 := by
      rw [hmk, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left hN
    simpa [map_one, one_pow] using hpow1
  exact Ideal.eq_top_of_isUnit_mem K h1K isUnit_one

private theorem mem_of_map_truncMap_away_mem {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (s : ι → A) (n : ℕ) (I : Ideal (TruncPoly A n))
    (hcov : I ⊔ Ideal.span (Set.range (truncC A n ∘ s)) = ⊤) (x : TruncPoly A n)
    (hx : ∀ u : ι, truncMap (algebraMap A (Localization.Away (s u))) n x ∈
      Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I) :
    x ∈ I := by
  classical
  cases nonempty_fintype ι
  have hk : ∀ u : ι, ∃ k : ℕ, truncC A n (s u) ^ k * x ∈ I := fun u ↦
    (mem_map_truncMap_away_iff (s u) n I x).mp (hx u)
  choose k hk using hk
  obtain ⟨c, r, hc, hsum⟩ := exists_partition_of_unity I (truncC A n ∘ s) hcov k
  have hx_eq : x = c * x + ∑ u : ι, r u * (truncC A n (s u) ^ k u * x) := by
    have h1 := congrArg (· * x) hsum
    simp only [add_mul, Finset.sum_mul, one_mul, Function.comp_apply, mul_assoc] at h1
    exact h1.symm
  rw [hx_eq]
  exact Ideal.add_mem I (Ideal.mul_mem_right x I hc)
    (Ideal.sum_mem I fun u _ ↦ Ideal.mul_mem_left I _ (hk u))

/-- Two ideals of `TruncPoly A n` whose base reductions contain `I₀` and whose localizations
agree on an affine cover `s` of `Spec(A / I₀)` are equal. -/
theorem eq_of_map_truncMap_away_eq {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤) (n : ℕ)
    (I₁ I₂ : Ideal (TruncPoly A n))
    (h1 : I₀ ≤ Ideal.map (truncToBase A n) I₁)
    (h2 : I₀ ≤ Ideal.map (truncToBase A n) I₂)
    (heq : ∀ u : ι,
      Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I₁ =
        Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I₂) :
    I₁ = I₂ := by
  have hcov1 : I₁ ⊔ Ideal.span (Set.range (truncC A n ∘ s)) = ⊤ :=
    ideal_sup_truncC_cover_eq_top I₀ s hcov n I₁ fun e he ↦
      ⟨n + 1, truncC_pow_mem_of_le_map_truncToBase h1 he⟩
  have hcov2 : I₂ ⊔ Ideal.span (Set.range (truncC A n ∘ s)) = ⊤ :=
    ideal_sup_truncC_cover_eq_top I₀ s hcov n I₂ fun e he ↦
      ⟨n + 1, truncC_pow_mem_of_le_map_truncToBase h2 he⟩
  refine le_antisymm ?_ ?_
  · intro x hx
    exact mem_of_map_truncMap_away_mem s n I₂ hcov2 x fun u ↦
      heq u ▸ Ideal.mem_map_of_mem _ hx
  · intro x hx
    exact mem_of_map_truncMap_away_mem s n I₁ hcov1 x fun u ↦
      (heq u).symm ▸ Ideal.mem_map_of_mem _ hx

/-- **Zariski ideal gluing on `TruncPoly A n`**: local ideals `J u` on `TruncPoly (Away (s u)) n`
that agree on all pairwise overlaps glue to `I := ⨅ u, comap (truncMap loc_u n) (J u)`, which
restricts back to `J u` on every open, reduces to `I₀` modulo `ε`, and respects `truncProj`. -/
theorem gluedIdeal_spec {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤) (n : ℕ)
    (J : ∀ u : ι, Ideal (TruncPoly (Localization.Away (s u)) n))
    (hbase : ∀ u : ι,
      Ideal.map (truncToBase (Localization.Away (s u)) n) (J u) =
        Ideal.map (algebraMap A (Localization.Away (s u))) I₀)
    (hoverlap : ∀ u v : ι,
      Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) n) (J u) =
        Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) n) (J v)) :
    let I : Ideal (TruncPoly A n) :=
      ⨅ u : ι, Ideal.comap (truncMap (algebraMap A (Localization.Away (s u))) n) (J u)
    (∀ u : ι, Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I = J u) ∧
      Ideal.map (truncToBase A n) I = I₀ := by
  classical
  cases nonempty_fintype ι
  intro I
  have hmap_eq : ∀ u : ι,
      Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I = J u := fun u ↦ by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]; exact iInf_le _ u
    · intro y hy
      obtain ⟨k₀, x, hkx⟩ := truncMap_away_surj (s u) n y
      have hxu : truncMap (algebraMap A (Localization.Away (s u))) n x ∈ J u := by
        rw [hkx]; exact Ideal.mul_mem_left (J u) _ hy
      have hv_pow : ∀ v : ι, ∃ k : ℕ,
          truncMap (algebraMap A (Localization.Away (s v))) n (truncC A n (s u) ^ k * x) ∈
            J v := fun v ↦ by
        have hcomp_uv :
            truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) n
                (truncMap (algebraMap A (Localization.Away (s v))) n x) =
              truncMap (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))) n
                (truncMap (algebraMap A (Localization.Away (s u))) n x) := by
          rw [← truncMap_comp, ← truncMap_comp]
          have heq : (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))).comp
              (algebraMap A (Localization.Away (s v))) =
              (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))).comp
                (algebraMap A (Localization.Away (s u))) :=
            RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
          rw [heq]
        have hmem_uv :
            truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) n
                (truncMap (algebraMap A (Localization.Away (s v))) n x) ∈
              Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))) n) (J v) := by
          rw [hcomp_uv, ← hoverlap u v]
          exact Ideal.mem_map_of_mem _ hxu
        have hmem_comm :
            truncMap (locAwayLiftOfDvd ⟨s u, mul_comm (s u) (s v)⟩) n
                (truncMap (algebraMap A (Localization.Away (s v))) n x) ∈
              Ideal.map (truncMap (locAwayLiftOfDvd ⟨s u, mul_comm (s u) (s v)⟩) n) (J v) :=
          hmem_uv
        obtain ⟨k, hk⟩ :=
          (mem_map_truncMap_locAwayLiftOfDvd_iff (s u) (mul_comm (s u) (s v)) n (J v) _).mp
            hmem_comm
        refine ⟨k, ?_⟩
        simpa [map_mul, map_pow, truncMap_truncC] using hk
      choose k hk using hv_pow
      let K : ℕ := Finset.univ.sup k
      have hzI : truncC A n (s u) ^ K * x ∈ I := by
        rw [Submodule.mem_iInf]
        intro v
        change truncMap (algebraMap A (Localization.Away (s v))) n (truncC A n (s u) ^ K * x) ∈ J v
        have hle : k v ≤ K := Finset.le_sup (Finset.mem_univ v)
        have hpow : truncC A n (s u) ^ K =
            truncC A n (s u) ^ (K - k v) * truncC A n (s u) ^ k v := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, mul_assoc, map_mul]
        exact Ideal.mul_mem_left (J v) _ (hk v)
      have hu : IsUnit (truncC (Localization.Away (s u)) n
          (algebraMap A (Localization.Away (s u)) (s u)) ^ (K + k₀)) :=
        ((IsLocalization.Away.algebraMap_isUnit (s u)).map (truncC _ n)).pow (K + k₀)
      obtain ⟨unit, hunit⟩ := hu
      have hmul_mem : truncC (Localization.Away (s u)) n
          (algebraMap A (Localization.Away (s u)) (s u)) ^ (K + k₀) * y ∈
            Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) n) I := by
        have h1 := Ideal.mem_map_of_mem (truncMap (algebraMap A (Localization.Away (s u))) n) hzI
        rw [map_mul, map_pow, truncMap_truncC, hkx, ← mul_assoc, ← pow_add] at h1
        exact h1
      rw [← hunit] at hmul_mem
      have hinv := Ideal.mul_mem_left _ (unit⁻¹ : _ˣ).1 hmul_mem
      simpa [← mul_assoc] using hinv
  have hpowI : ∀ e ∈ I₀, ∃ N : ℕ, truncC A n e ^ N ∈ I := fun e he ↦ by
    refine ⟨n + 1, ?_⟩
    rw [Submodule.mem_iInf]
    intro u
    change truncMap (algebraMap A (Localization.Away (s u))) n (truncC A n e ^ (n + 1)) ∈ J u
    rw [map_pow, truncMap_truncC]
    exact truncC_pow_mem_of_le_map_truncToBase (hbase u).ge (Ideal.mem_map_of_mem _ he)
  have hcovI : I ⊔ Ideal.span (Set.range (truncC A n ∘ s)) = ⊤ :=
    ideal_sup_truncC_cover_eq_top I₀ s hcov n I hpowI
  refine ⟨hmap_eq, ?_⟩
  have hcov_base : Ideal.map (truncToBase A n) I ⊔ Ideal.span (Set.range s) = ⊤ := by
    have h1 := congrArg (Ideal.map (truncToBase A n)) hcovI
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Ideal.map_top] at h1
    have hrange : Set.range (truncToBase A n ∘ (truncC A n ∘ s)) = Set.range s := by
      ext z; simp [Function.comp_apply]
    rw [hrange] at h1
    exact h1
  have hloc_base : ∀ u : ι,
      Ideal.map (algebraMap A (Localization.Away (s u))) (Ideal.map (truncToBase A n) I) =
        Ideal.map (algebraMap A (Localization.Away (s u))) I₀ := fun u ↦ by
    rw [Ideal.map_map]
    have hcomm : (algebraMap A (Localization.Away (s u))).comp (truncToBase A n) =
        (truncToBase (Localization.Away (s u)) n).comp
          (truncMap (algebraMap A (Localization.Away (s u))) n) :=
      RingHom.ext fun x ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, truncToBase_truncMap]
    rw [hcomm, ← Ideal.map_map, hmap_eq u, hbase u]
  apply le_antisymm
  · intro a ha
    have hk : ∀ u : ι, ∃ k : ℕ, s u ^ k * a ∈ I₀ := fun u ↦
      (mem_map_away_iff_of_isLoc (s u) I₀ a).mp (hloc_base u ▸ Ideal.mem_map_of_mem _ ha)
    choose k hk using hk
    obtain ⟨c, r, hc, hsum⟩ := exists_partition_of_unity I₀ s hcov k
    have ha_eq : a = c * a + ∑ u : ι, r u * (s u ^ k u * a) := by
      have h1 := congrArg (· * a) hsum
      simp only [add_mul, Finset.sum_mul, one_mul, mul_assoc] at h1
      exact h1.symm
    rw [ha_eq]
    exact Ideal.add_mem I₀ (Ideal.mul_mem_right a I₀ hc)
      (Ideal.sum_mem I₀ fun u _ ↦ Ideal.mul_mem_left I₀ _ (hk u))
  · intro a ha
    have hk : ∀ u : ι, ∃ k : ℕ, s u ^ k * a ∈ Ideal.map (truncToBase A n) I := fun u ↦
      (mem_map_away_iff_of_isLoc (s u) _ a).mp ((hloc_base u).symm ▸ Ideal.mem_map_of_mem _ ha)
    choose k hk using hk
    obtain ⟨c, r, hc, hsum⟩ := exists_partition_of_unity _ s hcov_base k
    have ha_eq : a = c * a + ∑ u : ι, r u * (s u ^ k u * a) := by
      have h1 := congrArg (· * a) hsum
      simp only [add_mul, Finset.sum_mul, one_mul, mul_assoc] at h1
      exact h1.symm
    rw [ha_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right a _ hc)
      (Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (hk u))

/-- **Global Artinian flatness exactness** from a regular-sequence cover: if `I ⊆ TruncPoly A (n+1)`
reduces to `I₀` mod `ε` and is a regular-sequence lift on every open `Away (s u)` covering
`Spec(A / I₀)`, then `ε ^ (n + 1) * truncC a ∈ I ↔ a ∈ I₀`. -/
theorem eps_pow_mul_mem_of_regSeqCover {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I₀ : Ideal A) (s : ι → A) (hcov : I₀ ⊔ Ideal.span (Set.range s) = ⊤) {n : ℕ}
    (I : Ideal (TruncPoly A (n + 1)))
    (hbase : Ideal.map (truncToBase A (n + 1)) I = I₀)
    (hreg : ∀ u : ι,
      IsRegSeqLift (Ideal.map (algebraMap A (Localization.Away (s u))) I₀) (n + 1)
        (Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) I))
    (a : A) :
    truncEps A (n + 1) ^ (n + 1) * truncC A (n + 1) a ∈ I ↔ a ∈ I₀ := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro ha
    have hk : ∀ u : ι, ∃ k : ℕ, s u ^ k * a ∈ I₀ := fun u ↦ by
      have hloc : truncEps (Localization.Away (s u)) (n + 1) ^ (n + 1) *
          truncC (Localization.Away (s u)) (n + 1) (algebraMap A (Localization.Away (s u)) a) ∈
            Ideal.map (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) I := by
        have h1 :=
          Ideal.mem_map_of_mem (truncMap (algebraMap A (Localization.Away (s u))) (n + 1)) ha
        simpa [map_mul, map_pow, truncMap_truncEps, truncMap_truncC] using h1
      have ha_u : algebraMap A (Localization.Away (s u)) a ∈
          Ideal.map (algebraMap A (Localization.Away (s u))) I₀ :=
        ((hreg u).isKoszulLift.eps_pow_mul_mem_iff _).mp hloc
      exact (mem_map_away_iff_of_isLoc (s u) I₀ a).mp ha_u
    choose k hk using hk
    obtain ⟨c, r, hc, hsum⟩ := exists_partition_of_unity I₀ s hcov k
    have ha_eq : a = c * a + ∑ u : ι, r u * (s u ^ k u * a) := by
      have h1 := congrArg (· * a) hsum
      simp only [add_mul, Finset.sum_mul, one_mul, mul_assoc] at h1
      exact h1.symm
    rw [ha_eq]
    exact Ideal.add_mem I₀ (Ideal.mul_mem_right a I₀ hc)
      (Ideal.sum_mem I₀ fun u _ ↦ Ideal.mul_mem_left I₀ _ (hk u))
  · intro ha
    have hcovI : I ⊔ Ideal.span (Set.range (truncC A (n + 1) ∘ s)) = ⊤ :=
      ideal_sup_truncC_cover_eq_top I₀ s hcov (n + 1) I fun e he ↦
        ⟨n + 2, truncC_pow_mem_of_le_map_truncToBase hbase.ge he⟩
    refine mem_of_map_truncMap_away_mem s (n + 1) I hcovI _ fun u ↦ ?_
    rw [map_mul, map_pow, truncMap_truncEps, truncMap_truncC]
    exact ((hreg u).isKoszulLift.eps_pow_mul_mem_iff _).mpr (Ideal.mem_map_of_mem _ ha)

end RegSeqGluing

end AlgebraicGeometry
