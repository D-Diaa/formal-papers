/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Chamber
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive

/-!
# Filtered Varchenko--Gelfand Algebras of Central Arrangements

Pointwise chamber function algebras `VarchenkoGelfand A R := Chamber A → R`, Heaviside
generators `heaviside`, the degree filtration `vgFiltration A R p`, orientation independence,
exhaustivity, algebra generation, filtered pullback criteria, linear invariance, and concrete
singleton filtration witnesses for finite central hyperplane arrangements
`A : Finset (ℙ K (Module.Dual K V))` over any linearly ordered field `K`.

## Main declarations

- **Varchenko--Gelfand algebra and Heaviside generators**:
  `VarchenkoGelfand`, `heaviside`, `heaviside_def`, `heaviside_apply`,
  `heaviside_apply_of_pos`, `heaviside_apply_of_neg`, `heaviside_apply_eq_one_iff`,
  `heaviside_apply_eq_zero_iff`, `heaviside_mul_self`, `heaviside_smul_pos`,
  `heaviside_neg`, `heaviside_smul_neg`.
- **Degree filtration and exhaustivity**:
  `vgFiltration`, `vgFiltration_def`, `vgFiltration_mono`, `vgFiltration_zero`,
  `vgFiltration_one`, `heaviside_mem_vgFiltration_one`, `heaviside_rep_mem_vgFiltration_one`,
  `vgFiltration_eq_pow_one`, `vgFiltration_eq_of_orientation`, `instGradedMonoidVgFiltration`,
  `instIsRingFiltrationVgFiltration`, `chamberIndicator_mem_vgFiltration`,
  `vgFiltration_card_eq_top`, `instIsExhaustiveVgFiltration`, `adjoin_heaviside_eq_top`.
- **Filtered pullback morphisms and isomorphisms**:
  `chamberPullback`, `chamberPullback_def`, `chamberPullback_apply`,
  `chamberPullback_symm_apply`, `chamberPullback_symm`,
  `map_vgFiltration_chamberPullback_le_of_deg_one`,
  `isFilteredAlgHom_chamberPullback_of_deg_one`,
  `map_vgFiltration_chamberPullback_eq_of_deg_one`,
  `isStrictAlgHom_chamberPullback_of_deg_one`,
  `map_vgFiltration_chamberPullback_eq_iff_of_deg_one`,
  `AreFilteredIsoVG`, `areFilteredIsoVG_def`, `areFilteredIsoVG_refl`,
  `AreFilteredIsoVG.symm`, `AreFilteredIsoVG.trans`,
  `areFilteredIsoVG_of_chamberEquiv`, `areFilteredIsoVG_mapCentral`.
- **Non-vacuity and sharpness witnesses**:
  `vgFiltration_singleton_witness`, `vgFiltration_coordPlaneZero_witness`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset Pointwise
open Module (Dual)
open PaperLib.Projectivization (hyperplane_mk)

/-! ### 1. Varchenko--Gelfand algebra and Heaviside generators -/

section AlgebraDef

variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- The Varchenko--Gelfand `R`-algebra `Chamber A → R` of `R`-valued functions on the chambers
of a finite central hyperplane arrangement `A`. -/
abbrev VarchenkoGelfand (A : Finset (ℙ K (Dual K V))) (R : Type*) : Type _ :=
  Chamber A → R

end AlgebraDef

section Heaviside

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

private lemma apply_rep_ne_zero {A : Finset (ℙ K (Dual K V))} {α : Dual K V} {hα : α ≠ 0}
    (hmem : Projectivization.mk K α hα ∈ A) (C : Chamber A) : α C.rep ≠ 0 := by
  have hnot := C.rep_mem_centralComplement _ hmem
  rwa [hyperplane_mk, LinearMap.mem_ker] at hnot

private lemma apply_pos_of_mem {A : Finset (ℙ K (Dual K V))} {α : Dual K V} {hα : α ≠ 0}
    (hmem : Projectivization.mk K α hα ∈ A) {C : Chamber A} {v : V} (hv : v ∈ C)
    (hpos : 0 < α v) : 0 < α C.rep := by
  have hs := C.sameSide_of_mem hv C.rep_mem hmem
  rw [sameSide_mk hα] at hs
  exact pos_of_mul_pos_right hs hpos.le

private lemma apply_neg_of_mem {A : Finset (ℙ K (Dual K V))} {α : Dual K V} {hα : α ≠ 0}
    (hmem : Projectivization.mk K α hα ∈ A) {C : Chamber A} {v : V} (hv : v ∈ C)
    (hneg : α v < 0) : α C.rep < 0 := by
  have hs := C.sameSide_of_mem hv C.rep_mem hmem
  rw [sameSide_mk hα] at hs
  exact neg_of_mul_pos_right hs hneg.le

/-- The Heaviside indicator function `h_α ∈ VarchenkoGelfand A R` of a linear functional
`α : Dual K V`, taking value `1` on chambers where `α C.rep > 0` and `0` otherwise. -/
noncomputable def heaviside (A : Finset (ℙ K (Dual K V))) (R : Type*) [Semiring R]
    (α : Dual K V) : VarchenkoGelfand A R :=
  fun C ↦ @ite R (0 < α C.rep) (Classical.propDecidable _) 1 0

/-- Definitional characterization of `heaviside A R α`. -/
theorem heaviside_def (A : Finset (ℙ K (Dual K V))) (R : Type*) [Semiring R] (α : Dual K V) :
    heaviside A R α = fun C ↦ @ite R (0 < α C.rep) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =]
theorem heaviside_apply (A : Finset (ℙ K (Dual K V))) (R : Type*) [Semiring R]
    (α : Dual K V) (C : Chamber A) :
    heaviside A R α C = @ite R (0 < α C.rep) (Classical.propDecidable _) 1 0 := by rfl

private lemma heaviside_eq_one_of_pos {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    {α : Dual K V} {C : Chamber A} (h : 0 < α C.rep) : heaviside A R α C = 1 := by
  rw [heaviside_apply]
  split_ifs
  rfl

private lemma heaviside_eq_zero_of_not_pos {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    {α : Dual K V} {C : Chamber A} (h : ¬ 0 < α C.rep) : heaviside A R α C = 0 := by
  rw [heaviside_apply]
  split_ifs
  rfl

/-- If `[α] ∈ A` and `α v > 0` at any point `v ∈ C`, then `heaviside A R α C = 1`. -/
theorem heaviside_apply_of_pos {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A)
    {C : Chamber A} {v : V} (hv : v ∈ C) (hpos : 0 < α v) :
    heaviside A R α C = 1 :=
  heaviside_eq_one_of_pos (apply_pos_of_mem hmem hv hpos)

/-- If `[α] ∈ A` and `α v < 0` at any point `v ∈ C`, then `heaviside A R α C = 0`. -/
theorem heaviside_apply_of_neg {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A)
    {C : Chamber A} {v : V} (hv : v ∈ C) (hneg : α v < 0) :
    heaviside A R α C = 0 :=
  heaviside_eq_zero_of_not_pos (not_lt_of_gt (apply_neg_of_mem hmem hv hneg))

/-- Over a nontrivial semiring `R`, `heaviside A R α C = 1 ↔ 0 < α C.rep`. -/
theorem heaviside_apply_eq_one_iff {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    [Nontrivial R] {α : Dual K V} {C : Chamber A} :
    heaviside A R α C = 1 ↔ 0 < α C.rep := by
  rw [heaviside_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Over a nontrivial semiring `R`, when `[α] ∈ A`, `heaviside A R α C = 0 ↔ α C.rep < 0`. -/
theorem heaviside_apply_eq_zero_iff {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    [Nontrivial R] {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A)
    {C : Chamber A} :
    heaviside A R α C = 0 ↔ α C.rep < 0 := by
  rw [heaviside_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_lt_of_gt h)
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h) (apply_rep_ne_zero hmem C))

/-- Over a nontrivial semiring `R`, when `[α] ∈ A` and `v ∈ C`,
`heaviside A R α C = 1 ↔ 0 < α v`. -/
theorem heaviside_apply_eq_one_iff_of_mem {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    [Nontrivial R] {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A)
    {C : Chamber A} {v : V} (hv : v ∈ C) :
    heaviside A R α C = 1 ↔ 0 < α v :=
  ⟨fun h ↦ by
    have hpos := heaviside_apply_eq_one_iff.mp h
    have hs := C.sameSide_of_mem C.rep_mem hv hmem
    rw [sameSide_mk hα] at hs
    exact pos_of_mul_pos_right hs hpos.le,
  fun hpos ↦ heaviside_apply_of_pos hmem hv hpos⟩

/-- Over a nontrivial semiring `R`, when `[α] ∈ A` and `v ∈ C`,
`heaviside A R α C = 0 ↔ α v < 0`. -/
theorem heaviside_apply_eq_zero_iff_of_mem {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    [Nontrivial R] {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A)
    {C : Chamber A} {v : V} (hv : v ∈ C) :
    heaviside A R α C = 0 ↔ α v < 0 :=
  ⟨fun h ↦ by
    have hneg := (heaviside_apply_eq_zero_iff hmem).mp h
    have hs := C.sameSide_of_mem C.rep_mem hv hmem
    rw [sameSide_mk hα] at hs
    exact neg_of_mul_pos_right hs hneg.le,
  fun hneg ↦ heaviside_apply_of_neg hmem hv hneg⟩

/-- Every Heaviside function is idempotent: `h_α * h_α = h_α`. -/
theorem heaviside_mul_self (A : Finset (ℙ K (Dual K V))) (R : Type*) [Semiring R]
    (α : Dual K V) :
    heaviside A R α * heaviside A R α = heaviside A R α := by
  ext C
  simp only [Pi.mul_apply, heaviside_apply]
  split_ifs <;> simp

/-- Positive scaling preserves Heaviside functions: `h_{c • α} = h_α` for `0 < c`. -/
theorem heaviside_smul_pos {A : Finset (ℙ K (Dual K V))} {R : Type*} [Semiring R]
    {c : K} (hc : 0 < c) (α : Dual K V) :
    heaviside A R (c • α) = heaviside A R α := by
  ext C
  by_cases h : 0 < α C.rep
  · have hc' : 0 < (c • α) C.rep := by
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos hc h
    rw [heaviside_eq_one_of_pos hc', heaviside_eq_one_of_pos h]
  · have hc' : ¬ 0 < (c • α) C.rep := by
      rw [LinearMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc]
      exact h
    rw [heaviside_eq_zero_of_not_pos hc', heaviside_eq_zero_of_not_pos h]

/-- Negation complements the Heaviside function of a hyperplane in `A`: `h_{-α} = 1 - h_α`. -/
theorem heaviside_neg {A : Finset (ℙ K (Dual K V))} {R : Type*} [Ring R]
    {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A) :
    heaviside A R (-α) = 1 - heaviside A R α := by
  ext C
  rw [Pi.sub_apply, Pi.one_apply]
  by_cases hpos : 0 < α C.rep
  · have hneg : ¬ 0 < (-α) C.rep := by
      rw [LinearMap.neg_apply, Right.neg_pos_iff]
      exact not_lt_of_gt hpos
    rw [heaviside_eq_zero_of_not_pos hneg, heaviside_eq_one_of_pos hpos, sub_self]
  · have hlt : α C.rep < 0 := lt_of_le_of_ne (not_lt.mp hpos) (apply_rep_ne_zero hmem C)
    have hnpos : 0 < (-α) C.rep := by
      rw [LinearMap.neg_apply, Right.neg_pos_iff]
      exact hlt
    rw [heaviside_eq_one_of_pos hnpos, heaviside_eq_zero_of_not_pos hpos, sub_zero]

/-- Negative scaling complements the Heaviside function of a hyperplane in `A`:
`h_{c • α} = 1 - h_α` for `c < 0`. -/
theorem heaviside_smul_neg {A : Finset (ℙ K (Dual K V))} {R : Type*} [Ring R]
    {c : K} (hc : c < 0) {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A) :
    heaviside A R (c • α) = 1 - heaviside A R α := by
  rw [show c • α = (-c) • (-α) by simp [smul_neg, neg_smul],
    heaviside_smul_pos (neg_pos.mpr hc), heaviside_neg hmem]

end Heaviside

/-! ### 2. Degree filtration, orientation independence, and exhaustivity -/

section Filtration

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

private lemma listSpan_zero {R B ι : Type*} [CommRing R] [CommRing B] [Algebra R B] (g : ι → B) :
    Submodule.span R {f | ∃ l : List ι, l.length ≤ 0 ∧ f = (l.map g).prod} = 1 := by
  have hs : {f : B | ∃ l : List ι, l.length ≤ 0 ∧ f = (l.map g).prod} = {1} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hf ↦ ⟨[], le_rfl, by simpa using hf⟩⟩
    rintro ⟨l, hl, rfl⟩
    cases l with
    | nil => simp
    | cons _ _ => simp at hl
  rw [hs, Submodule.one_eq_span]

private lemma listSpan_one {R B ι : Type*} [CommRing R] [CommRing B] [Algebra R B] (g : ι → B) :
    Submodule.span R {f | ∃ l : List ι, l.length ≤ 1 ∧ f = (l.map g).prod} =
      Submodule.span R (insert (1 : B) (Set.range g)) := by
  have hs : {f : B | ∃ l : List ι, l.length ≤ 1 ∧ f = (l.map g).prod} =
      insert (1 : B) (Set.range g) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl, rfl⟩
      cases l with
      | nil => left; simp
      | cons a t =>
        cases t with
        | nil => right; exact ⟨a, by simp⟩
        | cons _ _ => simp at hl
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨[], Nat.zero_le 1, by simp⟩
      · exact ⟨[a], le_rfl, by simp⟩
  rw [hs]

private lemma listSpan_eq_pow_one {R B ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (g : ι → B) (p : ℕ) :
    Submodule.span R {f | ∃ l : List ι, l.length ≤ p ∧ f = (l.map g).prod} =
      (Submodule.span R {f | ∃ l : List ι, l.length ≤ 1 ∧ f = (l.map g).prod}) ^ p := by
  let S : ℕ → Set B := fun q ↦ {f | ∃ l : List ι, l.length ≤ q ∧ f = (l.map g).prod}
  change Submodule.span R (S p) = (Submodule.span R (S 1)) ^ p
  induction p with
  | zero =>
    rw [pow_zero]
    exact listSpan_zero g
  | succ p ih =>
    rw [pow_succ', ← ih, Submodule.span_mul_span]
    have hset : S (p + 1) = S 1 * S p := by
      ext f
      refine ⟨?_, ?_⟩
      · rintro ⟨l, hl, rfl⟩
        cases l with
        | nil =>
          exact ⟨1, ⟨[], Nat.zero_le 1, by simp⟩, 1, ⟨[], Nat.zero_le p, by simp⟩, by simp⟩
        | cons a t =>
          refine ⟨g a, ⟨[a], le_rfl, by simp⟩, (t.map g).prod, ⟨t, ?_, rfl⟩, by simp⟩
          simpa using hl
      · rintro ⟨a, ⟨l₁, hl₁, rfl⟩, b, ⟨l₂, hl₂, rfl⟩, rfl⟩
        refine ⟨l₁ ++ l₂, ?_, ?_⟩
        · rw [List.length_append]
          omega
        · rw [List.map_append, List.prod_append]
    rw [hset]

private lemma list_subtype_iff {α : Type*} (A : Finset α) (p : ℕ) (P : List α → Prop)
    (hP : ∀ (l₁ : List A) (l₂ : List α),
      l₂ = l₁.map Subtype.val → (P l₂ ↔ P (l₁.map Subtype.val))) :
    (∃ l : List α, l.length ≤ p ∧ (∀ x ∈ l, x ∈ A) ∧ P l) ↔
      (∃ l : List A, l.length ≤ p ∧ P (l.map Subtype.val)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, hA, hPl⟩
    have hex : ∀ m : List α, (∀ x ∈ m, x ∈ A) → ∃ m' : List A, m'.map Subtype.val = m := by
      intro m hm
      induction m with
      | nil => exact ⟨[], rfl⟩
      | cons a t ih =>
        obtain ⟨t', ht'⟩ := ih fun x hx ↦ hm x (List.mem_cons_of_mem a hx)
        exact ⟨⟨a, hm a (List.mem_cons_self)⟩ :: t', by simp [ht']⟩
    obtain ⟨l', hl'⟩ := hex l hA
    refine ⟨l', ?_, ?_⟩
    · simpa [← hl'] using hl
    · exact (hP l' l hl'.symm).mp hPl
  · rintro ⟨l, hl, hPl⟩
    refine ⟨l.map Subtype.val, ?_, ?_, hPl⟩
    · simpa using hl
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.2

/-- The degree-`p` step `F^p VG(A)_R` of the Varchenko--Gelfand filtration, defined as the
`R`-submodule spanned by products of at most `p` Heaviside generators `h_{H.rep}` (`H ∈ A`). -/
noncomputable def vgFiltration (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R]
    (p : ℕ) : Submodule R (VarchenkoGelfand A R) :=
  Submodule.span R {f | ∃ l : List (ℙ K (Dual K V)),
    l.length ≤ p ∧ (∀ H ∈ l, H ∈ A) ∧ f = (l.map fun H ↦ heaviside A R H.rep).prod}

/-- Definitional characterization of `vgFiltration A R p`. -/
theorem vgFiltration_def (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] (p : ℕ) :
    vgFiltration A R p = Submodule.span R {f | ∃ l : List (ℙ K (Dual K V)),
      l.length ≤ p ∧ (∀ H ∈ l, H ∈ A) ∧ f = (l.map fun H ↦ heaviside A R H.rep).prod} := by rfl

private lemma vgFiltration_eq_listSpan (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R]
    (p : ℕ) :
    vgFiltration A R p = Submodule.span R {f | ∃ l : List A,
      l.length ≤ p ∧ f = (l.map fun H : A ↦ heaviside A R H.1.rep).prod} := by
  rw [vgFiltration_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  rw [list_subtype_iff A p (fun l ↦ f = (l.map fun H ↦ heaviside A R H.rep).prod)
    (fun _ _ h ↦ by subst h; rfl)]
  simp only [List.map_map]
  rfl

/-- Monotonicity of `vgFiltration A R`: `p ≤ q` implies
`vgFiltration A R p ≤ vgFiltration A R q`. -/
theorem vgFiltration_mono {A : Finset (ℙ K (Dual K V))} {R : Type*} [CommRing R]
    {p q : ℕ} (hpq : p ≤ q) : vgFiltration A R p ≤ vgFiltration A R q := by
  rw [vgFiltration_def, vgFiltration_def]
  exact Submodule.span_mono fun _ ⟨l, hl, hA, hEq⟩ ↦ ⟨l, hl.trans hpq, hA, hEq⟩

/-- The degree-`0` step `vgFiltration A R 0` equals the scalar unit submodule `1`. -/
theorem vgFiltration_zero (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    vgFiltration A R 0 = 1 := by
  rw [vgFiltration_eq_listSpan]
  exact listSpan_zero (fun H : A ↦ heaviside A R H.1.rep)

/-- The degree-`1` step `vgFiltration A R 1` is the `R`-span of `1` and the Heaviside generators
`heaviside A R H.rep` for `H ∈ A`. -/
theorem vgFiltration_one (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    vgFiltration A R 1 =
      Submodule.span R (insert 1
        ((fun H : ℙ K (Dual K V) ↦ heaviside A R H.rep) '' (A : Set (ℙ K (Dual K V))))) := by
  rw [vgFiltration_eq_listSpan, listSpan_one]
  congr 1
  ext f
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists,
    exists_prop]

/-- Any Heaviside function `heaviside A R α` whose projective class `[α]` lies in `A` belongs to
the degree-`1` filtration step `vgFiltration A R 1`. -/
theorem heaviside_mem_vgFiltration_one {A : Finset (ℙ K (Dual K V))} {R : Type*} [CommRing R]
    {α : Dual K V} {hα : α ≠ 0} (hmem : Projectivization.mk K α hα ∈ A) :
    heaviside A R α ∈ vgFiltration A R 1 := by
  let H : ℙ K (Dual K V) := Projectivization.mk K α hα
  have hrep : Projectivization.mk K α hα = Projectivization.mk K H.rep H.rep_ne_zero :=
    (Projectivization.mk_rep H).symm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hrep
  have hc0 : c ≠ 0 := fun h0 ↦ hα (by rw [← hc, h0, zero_smul])
  have hH1 : heaviside A R H.rep ∈ vgFiltration A R 1 := by
    rw [vgFiltration_one]
    exact Submodule.subset_span (Or.inr ⟨H, hmem, rfl⟩)
  have h1 : (1 : VarchenkoGelfand A R) ∈ vgFiltration A R 1 := by
    rw [vgFiltration_one]
    exact Submodule.subset_span (Or.inl rfl)
  rw [← hc]
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · rw [heaviside_smul_neg hneg (hα := H.rep_ne_zero)
      (by simpa [H, Projectivization.mk_rep] using hmem)]
    exact (vgFiltration A R 1).sub_mem h1 hH1
  · rw [heaviside_smul_pos hpos]
    exact hH1

/-- For every hyperplane `H ∈ A`, `heaviside A R H.rep ∈ vgFiltration A R 1`. -/
theorem heaviside_rep_mem_vgFiltration_one {A : Finset (ℙ K (Dual K V))} {R : Type*} [CommRing R]
    {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    heaviside A R H.rep ∈ vgFiltration A R 1 :=
  heaviside_mem_vgFiltration_one (hα := H.rep_ne_zero) (by simpa [Projectivization.mk_rep] using hH)

/-- Multiplicative generation of the Varchenko--Gelfand filtration:
`vgFiltration A R p = (vgFiltration A R 1) ^ p`. -/
theorem vgFiltration_eq_pow_one (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] (p : ℕ) :
    vgFiltration A R p = (vgFiltration A R 1) ^ p := by
  rw [vgFiltration_eq_listSpan, vgFiltration_eq_listSpan]
  exact listSpan_eq_pow_one (fun H : A ↦ heaviside A R H.1.rep) p

/-- Orientation independence: choosing any nonzero defining form `φ ⟨H, hH⟩` for each `H ∈ A`
spans the exact same `p`-th filtration step `vgFiltration A R p`. -/
theorem vgFiltration_eq_of_orientation {A : Finset (ℙ K (Dual K V))} {R : Type*} [CommRing R]
    (φ : A → Dual K V)
    (hφ : ∀ H (hH : H ∈ A), ∃ hne : φ ⟨H, hH⟩ ≠ 0, Projectivization.mk K (φ ⟨H, hH⟩) hne = H)
    (p : ℕ) :
    Submodule.span R {f | ∃ l : List A, l.length ≤ p ∧
      f = (l.map fun H ↦ heaviside A R (φ H)).prod} = vgFiltration A R p := by
  rw [listSpan_eq_pow_one (fun H : A ↦ heaviside A R (φ H)) p, vgFiltration_eq_pow_one]
  congr 1
  rw [listSpan_one]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro f (rfl | ⟨⟨H, hH⟩, rfl⟩)
    · rw [vgFiltration_one]
      exact Submodule.subset_span (Or.inl rfl)
    · obtain ⟨hne, hmk⟩ := hφ H hH
      exact heaviside_mem_vgFiltration_one (hmk.symm ▸ hH)
  · rw [vgFiltration_one, Submodule.span_le]
    rintro f (rfl | ⟨H, hH, rfl⟩)
    · exact Submodule.subset_span (Or.inl rfl)
    · dsimp only
      obtain ⟨hne, hmk⟩ := hφ H hH
      have hmk' : Projectivization.mk K H.rep H.rep_ne_zero =
          Projectivization.mk K (φ ⟨H, hH⟩) hne := by
        rw [Projectivization.mk_rep, hmk]
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hmk'
      have hc0 : c ≠ 0 := fun h0 ↦ H.rep_ne_zero (by rw [← hc, h0, zero_smul])
      have hφ1 : heaviside A R (φ ⟨H, hH⟩) ∈
          Submodule.span R (insert (1 : VarchenkoGelfand A R)
            (Set.range fun x : A ↦ heaviside A R (φ x))) :=
        Submodule.subset_span (Or.inr ⟨⟨H, hH⟩, rfl⟩)
      have h1 : (1 : VarchenkoGelfand A R) ∈
          Submodule.span R (insert (1 : VarchenkoGelfand A R)
            (Set.range fun x : A ↦ heaviside A R (φ x))) :=
        Submodule.subset_span (Or.inl rfl)
      rw [← hc]
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · rw [heaviside_smul_neg hneg (hmk.symm ▸ hH)]
        exact Submodule.sub_mem _ h1 hφ1
      · rw [heaviside_smul_pos hpos]
        exact hφ1

/-- `SetLike.GradedMonoid` instance on `vgFiltration A R`. -/
instance instGradedMonoidVgFiltration (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    SetLike.GradedMonoid (vgFiltration A R) where
  one_mem := by
    rw [vgFiltration_zero, Submodule.one_eq_span]
    exact Submodule.subset_span (Set.mem_singleton 1)
  mul_mem {i j _ _} hx hy := by
    rw [vgFiltration_eq_pow_one] at hx hy ⊢
    rw [pow_add]
    exact Submodule.mul_mem_mul hx hy

/-- `vgFiltration A R` is an increasing multiplicative `R`-algebra filtration on
`VarchenkoGelfand A R`. -/
instance instIsRingFiltrationVgFiltration (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    IsRingFiltration (vgFiltration A R) (Algebra.Filtration.prev (vgFiltration A R)) :=
  Algebra.Filtration.isRingFiltration fun _ _ hmn ↦ vgFiltration_mono hmn

/-- Every chamber indicator `Pi.single C (1 : R)` belongs to `vgFiltration A R A.card`. -/
theorem chamberIndicator_mem_vgFiltration {A : Finset (ℙ K (Dual K V))} {R : Type*} [CommRing R]
    [DecidableEq (Chamber A)] (C : Chamber A) :
    Pi.single C (1 : R) ∈ vgFiltration A R A.card := by
  classical
  let φ : A → Dual K V := fun H ↦
    @ite (Dual K V) (0 < H.1.rep C.rep) (Classical.propDecidable _) H.1.rep (-H.1.rep)
  have hφ_mem : ∀ H : A, heaviside A R (φ H) ∈ vgFiltration A R 1 := fun H ↦ by
    dsimp [φ]
    split_ifs
    · exact heaviside_rep_mem_vgFiltration_one H.2
    · have hHmk : Projectivization.mk K H.1.rep H.1.rep_ne_zero ∈ A := by
        simp [Projectivization.mk_rep, H.2]
      rw [heaviside_neg hHmk]
      exact (vgFiltration A R 1).sub_mem
        (vgFiltration_mono (Nat.zero_le 1) (SetLike.one_mem_graded (vgFiltration A R)))
        (heaviside_rep_mem_vgFiltration_one H.2)
  have hprod_mem : ∀ s : Finset A, (∏ H ∈ s, heaviside A R (φ H)) ∈ vgFiltration A R s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact SetLike.one_mem_graded (vgFiltration A R)
    | @insert H s hHs ih =>
      rw [Finset.prod_insert hHs, Finset.card_insert_of_notMem hHs, add_comm]
      exact SetLike.mul_mem_graded (hφ_mem H) ih
  have hprod_eq : (∏ H : A, heaviside A R (φ H)) = Pi.single C (1 : R) := by
    ext D
    rw [Finset.prod_apply]
    by_cases hDC : D = C
    · rw [hDC, Pi.single_eq_same]
      refine Finset.prod_eq_one fun H _ ↦ ?_
      have hHmk : Projectivization.mk K H.1.rep H.1.rep_ne_zero ∈ A := by
        simp [Projectivization.mk_rep, H.2]
      have hne : H.1.rep C.rep ≠ 0 := apply_rep_ne_zero hHmk C
      dsimp [φ]
      split_ifs with hpos
      · exact heaviside_eq_one_of_pos hpos
      · have hneg : 0 < (-H.1.rep) C.rep := by
          simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne)
        exact heaviside_eq_one_of_pos hneg
    · rw [Pi.single_eq_of_ne hDC]
      have hne_sep : sepSet C D ≠ ∅ := by
        intro h
        exact hDC (sepSet_eq_empty_iff.mp h).symm
      obtain ⟨H₀, hH₀sep⟩ := Finset.nonempty_iff_ne_empty.mpr hne_sep
      obtain ⟨hH₀A, hopp⟩ := mem_sepSet_iff.mp hH₀sep
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨H₀, hH₀A⟩) ?_
      rw [oppSide_def] at hopp
      have hHmk : Projectivization.mk K H₀.rep H₀.rep_ne_zero ∈ A := by
        simp [Projectivization.mk_rep, hH₀A]
      have hne : H₀.rep C.rep ≠ 0 := apply_rep_ne_zero hHmk C
      dsimp [φ]
      split_ifs with hpos
      · have hDneg : H₀.rep D.rep < 0 := neg_of_mul_neg_right hopp hpos.le
        exact heaviside_eq_zero_of_not_pos (not_lt_of_gt hDneg)
      · have hCneg : H₀.rep C.rep < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        have hDneg : (-H₀.rep) D.rep < 0 := by
          simpa using neg_neg_of_pos (pos_of_mul_neg_right hopp hCneg.le)
        exact heaviside_eq_zero_of_not_pos (not_lt_of_gt hDneg)
  rw [← hprod_eq]
  simpa only [Finset.card_univ, Fintype.card_coe] using hprod_mem Finset.univ

/-- The Varchenko--Gelfand filtration stabilizes at `⊤` by degree `A.card`. -/
theorem vgFiltration_card_eq_top (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    vgFiltration A R A.card = ⊤ := by
  classical
  refine top_unique fun f _ ↦ ?_
  have hf : f = ∑ C : Chamber A, f C • Pi.single C (1 : R) := by
    ext D
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun C _ ↦
    Submodule.smul_mem _ (f C) (chamberIndicator_mem_vgFiltration C)

/-- The Varchenko--Gelfand filtration `vgFiltration A R` is exhaustive. -/
instance instIsExhaustiveVgFiltration (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    Algebra.Filtration.IsExhaustive (vgFiltration A R) :=
  (Algebra.Filtration.isExhaustive_iff_forall_exists_mem
    (fun _ _ h ↦ vgFiltration_mono h)).mpr fun _ ↦
    ⟨A.card, (vgFiltration_card_eq_top A R).symm ▸ Submodule.mem_top⟩

/-- The Heaviside functions `{heaviside A R H.rep | H ∈ A}` generate `VarchenkoGelfand A R` as
an `R`-algebra. -/
theorem adjoin_heaviside_eq_top (A : Finset (ℙ K (Dual K V))) (R : Type*) [CommRing R] :
    Algebra.adjoin R
      ((fun H : ℙ K (Dual K V) ↦ heaviside A R H.rep) '' (A : Set (ℙ K (Dual K V)))) = ⊤ := by
  let S := Algebra.adjoin R
    ((fun H : ℙ K (Dual K V) ↦ heaviside A R H.rep) '' (A : Set (ℙ K (Dual K V))))
  have hle : vgFiltration A R A.card ≤ S.toSubmodule := by
    rw [vgFiltration_def, Submodule.span_le]
    rintro f ⟨l, _, hA, rfl⟩
    change (l.map fun H ↦ heaviside A R H.rep).prod ∈ S
    refine S.list_prod_mem fun g hg ↦ ?_
    obtain ⟨H, hHl, rfl⟩ := List.mem_map.mp hg
    exact Algebra.subset_adjoin ⟨H, hA H hHl, rfl⟩
  rw [vgFiltration_card_eq_top] at hle
  exact top_unique fun f _ ↦ hle Submodule.mem_top

end Filtration

/-! ### 3. Filtered algebra morphisms and isomorphisms -/

section Pullback

variable {K₁ V₁ K₂ V₂ K₃ V₃ : Type*}
  [Field K₁] [LinearOrder K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Field K₂] [LinearOrder K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Field K₃] [LinearOrder K₃] [AddCommGroup V₃] [Module K₃ V₃]

/-- Pullback `R`-algebra isomorphism `VarchenkoGelfand B R ≃ₐ[R] VarchenkoGelfand A R` induced by
a chamber bijection `e : Chamber A ≃ Chamber B` via precomposition `g ↦ g ∘ e`. -/
def chamberPullback (R : Type*) [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B) :
    VarchenkoGelfand B R ≃ₐ[R] VarchenkoGelfand A R where
  toFun g := g ∘ e
  invFun f := f ∘ e.symm
  left_inv g := by ext D; simp
  right_inv f := by ext C; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Definitional formula for `chamberPullback R e g`. -/
theorem chamberPullback_def (R : Type*) [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B) (g : VarchenkoGelfand B R) :
    chamberPullback R e g = g ∘ e := by rfl

@[simp, grind =]
theorem chamberPullback_apply (R : Type*) [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B) (g : VarchenkoGelfand B R) (C : Chamber A) :
    chamberPullback R e g C = g (e C) := by rfl

@[simp, grind =]
theorem chamberPullback_symm_apply (R : Type*) [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B) (f : VarchenkoGelfand A R) (D : Chamber B) :
    (chamberPullback R e).symm f D = f (e.symm D) := by rfl

/-- The inverse algebra equivalence of `chamberPullback R e` is `chamberPullback R e.symm`. -/
theorem chamberPullback_symm (R : Type*) [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B) :
    (chamberPullback R e).symm = chamberPullback R e.symm := by rfl

end Pullback

section FilteredMorphisms

variable {K₁ V₁ K₂ V₂ K₃ V₃ : Type*}
  [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Field K₃] [LinearOrder K₃] [IsStrictOrderedRing K₃] [AddCommGroup V₃] [Module K₃ V₃]

private lemma submodule_pow_mono {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {M N : Submodule R A} (hMN : M ≤ N) (p : ℕ) : M ^ p ≤ N ^ p := by
  induction p with
  | zero => rw [pow_zero, pow_zero]
  | succ p ih =>
    rw [pow_succ, pow_succ]
    exact Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul (ih ha) (hMN hb)

/-- If `chamberPullback R e` sends every degree-`1` Heaviside generator of `B` into
`vgFiltration A R 1`, then it preserves all filtration steps `p : ℕ`. -/
theorem map_vgFiltration_chamberPullback_le_of_deg_one {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B)
    (hdeg : ∀ H ∈ B, chamberPullback R e (heaviside B R H.rep) ∈ vgFiltration A R 1) :
    ∀ p : ℕ, (vgFiltration B R p).map (chamberPullback R e).toLinearMap ≤ vgFiltration A R p := by
  have h1 : (vgFiltration B R 1).map (chamberPullback R e).toLinearMap ≤ vgFiltration A R 1 := by
    rw [vgFiltration_one, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g, rfl | ⟨H, hH, rfl⟩, rfl⟩
    · change chamberPullback R e 1 ∈ vgFiltration A R 1
      rw [map_one]
      exact vgFiltration_mono (Nat.zero_le 1) (SetLike.one_mem_graded (vgFiltration A R))
    · exact hdeg H hH
  intro p
  rw [vgFiltration_eq_pow_one B R p, vgFiltration_eq_pow_one A R p,
    show (chamberPullback R e).toLinearMap = (chamberPullback R e).toAlgHom.toLinearMap from rfl,
    Submodule.map_pow]
  exact submodule_pow_mono h1 p

/-- Filtered algebra morphism criterion for `chamberPullback R e` from degree-`1` generators. -/
theorem isFilteredAlgHom_chamberPullback_of_deg_one {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B)
    (hdeg : ∀ H ∈ B, chamberPullback R e (heaviside B R H.rep) ∈ vgFiltration A R 1) :
    Algebra.Filtration.IsFilteredAlgHom (vgFiltration B R) (vgFiltration A R)
      (chamberPullback R e).toAlgHom :=
  (Algebra.Filtration.isFilteredAlgHom_iff _ _ _).mpr fun p _ hg ↦
    map_vgFiltration_chamberPullback_le_of_deg_one e hdeg p (Submodule.mem_map_of_mem hg)

/-- If both `chamberPullback R e` and `chamberPullback R e.symm` preserve degree-`1` Heaviside
generators, then `chamberPullback R e` maps each `vgFiltration B R p` onto `vgFiltration A R p`. -/
theorem map_vgFiltration_chamberPullback_eq_of_deg_one {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B)
    (hAB : ∀ H ∈ B, chamberPullback R e (heaviside B R H.rep) ∈ vgFiltration A R 1)
    (hBA : ∀ H ∈ A, chamberPullback R e.symm (heaviside A R H.rep) ∈ vgFiltration B R 1) :
    ∀ p : ℕ, (vgFiltration B R p).map (chamberPullback R e).toLinearMap = vgFiltration A R p := by
  intro p
  refine le_antisymm (map_vgFiltration_chamberPullback_le_of_deg_one e hAB p) ?_
  have hbwd := map_vgFiltration_chamberPullback_le_of_deg_one e.symm hBA p
  have hmap := Submodule.map_mono (f := (chamberPullback R e).toLinearMap) hbwd
  rw [← Submodule.map_comp, ← chamberPullback_symm,
    show (chamberPullback R e).toLinearMap ∘ₗ (chamberPullback R e).symm.toLinearMap =
      LinearMap.id by ext; simp,
    Submodule.map_id] at hmap
  exact hmap

/-- Strict filtered algebra morphism criterion for `chamberPullback R e` from degree-`1`
generators in both directions. -/
theorem isStrictAlgHom_chamberPullback_of_deg_one {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B)
    (hAB : ∀ H ∈ B, chamberPullback R e (heaviside B R H.rep) ∈ vgFiltration A R 1)
    (hBA : ∀ H ∈ A, chamberPullback R e.symm (heaviside A R H.rep) ∈ vgFiltration B R 1) :
    Algebra.Filtration.IsStrictAlgHom (vgFiltration B R) (vgFiltration A R)
      (chamberPullback R e).toAlgHom := by
  rw [Algebra.Filtration.isStrictAlgHom_iff]
  have heq := map_vgFiltration_chamberPullback_eq_of_deg_one e hAB hBA
  intro p g
  rw [← heq p]
  exact ⟨fun hg ↦ let ⟨g', hg', hgg'⟩ := Submodule.mem_map.mp hg
    (chamberPullback R e).injective hgg' ▸ hg',
    fun hg ↦ Submodule.mem_map_of_mem hg⟩

/-- Necessary and sufficient degree-`1` criterion for `chamberPullback R e` to be a filtered
algebra isomorphism. -/
theorem map_vgFiltration_chamberPullback_eq_iff_of_deg_one {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B) :
    (∀ p : ℕ, (vgFiltration B R p).map (chamberPullback R e).toLinearMap = vgFiltration A R p) ↔
      (∀ H ∈ B, chamberPullback R e (heaviside B R H.rep) ∈ vgFiltration A R 1) ∧
      (∀ H ∈ A, chamberPullback R e.symm (heaviside A R H.rep) ∈ vgFiltration B R 1) := by
  refine ⟨fun heq ↦ ⟨fun H hH ↦ ?_, fun H hH ↦ ?_⟩,
    fun ⟨hAB, hBA⟩ ↦ map_vgFiltration_chamberPullback_eq_of_deg_one e hAB hBA⟩
  · rw [← heq 1]
    exact Submodule.mem_map_of_mem (heaviside_rep_mem_vgFiltration_one hH)
  · have hmem : heaviside A R H.rep ∈
        (vgFiltration B R 1).map (chamberPullback R e).toLinearMap := by
      rw [heq 1]
      exact heaviside_rep_mem_vgFiltration_one hH
    obtain ⟨g, hg, hge⟩ := Submodule.mem_map.mp hmem
    have hsym : chamberPullback R e.symm (heaviside A R H.rep) = g := by
      rw [← chamberPullback_symm, ← hge]
      exact (chamberPullback R e).symm_apply_apply g
    exact hsym ▸ hg

/-- Two central arrangements `A` and `B` have isomorphic filtered Varchenko--Gelfand algebras
over `R` if there exists an `R`-algebra isomorphism
`VarchenkoGelfand A R ≃ₐ[R] VarchenkoGelfand B R` identifying each filtration piece
`vgFiltration A R p` with `vgFiltration B R p`. -/
def AreFilteredIsoVG (R : Type*) [CommRing R]
    (A : Finset (ℙ K₁ (Dual K₁ V₁))) (B : Finset (ℙ K₂ (Dual K₂ V₂))) : Prop :=
  ∃ e : VarchenkoGelfand A R ≃ₐ[R] VarchenkoGelfand B R,
    ∀ p : ℕ, (vgFiltration A R p).map e.toLinearMap = vgFiltration B R p

/-- Definitional characterization of `AreFilteredIsoVG R A B`. -/
theorem areFilteredIsoVG_def (R : Type*) [CommRing R]
    (A : Finset (ℙ K₁ (Dual K₁ V₁))) (B : Finset (ℙ K₂ (Dual K₂ V₂))) :
    AreFilteredIsoVG R A B ↔
      ∃ e : VarchenkoGelfand A R ≃ₐ[R] VarchenkoGelfand B R,
        ∀ p : ℕ, (vgFiltration A R p).map e.toLinearMap = vgFiltration B R p := Iff.rfl

/-- Reflexivity of filtered Varchenko--Gelfand algebra isomorphism. -/
theorem areFilteredIsoVG_refl (R : Type*) [CommRing R]
    (A : Finset (ℙ K₁ (Dual K₁ V₁))) : AreFilteredIsoVG R A A :=
  ⟨(AlgEquiv.refl : VarchenkoGelfand A R ≃ₐ[R] VarchenkoGelfand A R), fun p ↦ by
    rw [show (AlgEquiv.refl : VarchenkoGelfand A R ≃ₐ[R] VarchenkoGelfand A R).toLinearMap =
      LinearMap.id by ext; simp, Submodule.map_id]⟩

/-- Symmetry of filtered Varchenko--Gelfand algebra isomorphism. -/
theorem AreFilteredIsoVG.symm {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (h : AreFilteredIsoVG R A B) : AreFilteredIsoVG R B A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun p ↦ ?_⟩
  rw [← he p, ← Submodule.map_comp,
    show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext; simp, Submodule.map_id]

/-- Transitivity of filtered Varchenko--Gelfand algebra isomorphism. -/
theorem AreFilteredIsoVG.trans {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    {C : Finset (ℙ K₃ (Dual K₃ V₃))}
    (h₁ : AreFilteredIsoVG R A B) (h₂ : AreFilteredIsoVG R B C) :
    AreFilteredIsoVG R A C := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun p ↦ ?_⟩
  rw [show (e₁.trans e₂).toLinearMap = e₂.toLinearMap ∘ₗ e₁.toLinearMap by ext; simp,
    Submodule.map_comp, he₁ p, he₂ p]

/-- Construct a filtered Varchenko--Gelfand algebra isomorphism from a chamber bijection
satisfying the degree-`1` pullback conditions in both directions. -/
theorem areFilteredIsoVG_of_chamberEquiv {R : Type*} [CommRing R]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (e : Chamber A ≃ Chamber B)
    (hAB : ∀ H ∈ B, chamberPullback R e (heaviside B R H.rep) ∈ vgFiltration A R 1)
    (hBA : ∀ H ∈ A, chamberPullback R e.symm (heaviside A R H.rep) ∈ vgFiltration B R 1) :
    AreFilteredIsoVG R A B :=
  AreFilteredIsoVG.symm
    ⟨chamberPullback R e, map_vgFiltration_chamberPullback_eq_of_deg_one e hAB hBA⟩

/-- Every `K`-linear isomorphism `e : V ≃ₗ[K] W` induces a filtered Varchenko--Gelfand algebra
isomorphism between `A` and `mapCentral e A`. -/
theorem areFilteredIsoVG_mapCentral {K V W : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (R : Type*) [CommRing R] (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    AreFilteredIsoVG R A (mapCentral e A) := by
  let φ : Chamber A ≃ Chamber (mapCentral e A) := chamberEquivMapCentral e A
  refine areFilteredIsoVG_of_chamberEquiv φ ?_ ?_
  · intro H' hH'
    let β : Dual K V := e.dualMap H'.rep
    have hβ : β ≠ 0 := e.dualMap.map_ne_zero_iff.mpr H'.rep_ne_zero
    have hβmk : Projectivization.mk K β hβ = mapDual e.symm H' := by
      have hmk := mapDual_mk e.symm H'.rep_ne_zero
      rw [Projectivization.mk_rep] at hmk
      simpa [β, LinearEquiv.symm_symm] using hmk.symm
    have hβA : Projectivization.mk K β hβ ∈ A :=
      hβmk ▸ (mem_mapCentral_iff e).mp hH'
    have hpull :
        chamberPullback R φ (heaviside (mapCentral e A) R H'.rep) = heaviside A R β := by
      ext C
      rw [chamberPullback_apply]
      have heC : e C.rep ∈ φ C :=
        (mem_chamberEquivMapCentral_iff e A C).mpr (by simpa using C.rep_mem)
      have hH'mk : Projectivization.mk K H'.rep H'.rep_ne_zero ∈ mapCentral e A := by
        simpa [Projectivization.mk_rep] using hH'
      rcases lt_or_gt_of_ne (apply_rep_ne_zero hβA C) with hneg | hpos
      · have hneg' : H'.rep (e C.rep) < 0 := hneg
        rw [heaviside_apply_of_neg hH'mk heC hneg',
          heaviside_apply_of_neg hβA C.rep_mem hneg]
      · have hpos' : 0 < H'.rep (e C.rep) := hpos
        rw [heaviside_apply_of_pos hH'mk heC hpos',
          heaviside_apply_of_pos hβA C.rep_mem hpos]
    rw [hpull]
    exact heaviside_mem_vgFiltration_one hβA
  · intro H hH
    let β' : Dual K W := e.symm.dualMap H.rep
    have hβ' : β' ≠ 0 := e.symm.dualMap.map_ne_zero_iff.mpr H.rep_ne_zero
    have hβ'mk : Projectivization.mk K β' hβ' = mapDual e H := by
      have hmk := mapDual_mk e H.rep_ne_zero
      rw [Projectivization.mk_rep] at hmk
      exact hmk.symm
    have hβ'A : Projectivization.mk K β' hβ' ∈ mapCentral e A :=
      hβ'mk ▸ (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
    have hpull :
        chamberPullback R φ.symm (heaviside A R H.rep) = heaviside (mapCentral e A) R β' := by
      ext C'
      rw [chamberPullback_apply]
      have heC' : e.symm C'.rep ∈ φ.symm C' :=
        (mem_chamberEquivMapCentral_iff e A (φ.symm C')).mp
          ((φ.apply_symm_apply C').symm ▸ C'.rep_mem)
      have hHmk : Projectivization.mk K H.rep H.rep_ne_zero ∈ A := by
        simpa [Projectivization.mk_rep] using hH
      rcases lt_or_gt_of_ne (apply_rep_ne_zero hβ'A C') with hneg | hpos
      · have hneg' : H.rep (e.symm C'.rep) < 0 := hneg
        rw [heaviside_apply_of_neg hHmk heC' hneg',
          heaviside_apply_of_neg hβ'A C'.rep_mem hneg]
      · have hpos' : 0 < H.rep (e.symm C'.rep) := hpos
        rw [heaviside_apply_of_pos hHmk heC' hpos',
          heaviside_apply_of_pos hβ'A C'.rep_mem hpos]
    rw [hpull]
    exact heaviside_mem_vgFiltration_one hβ'A

end FilteredMorphisms

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness for the Varchenko--Gelfand filtration on a singleton arrangement `{H}`
over any nontrivial commutative ring `R`: `1 ∈ vgFiltration {H} R 0` and
`heaviside {H} R H.rep ∈ vgFiltration {H} R 1`, while
`heaviside {H} R H.rep ∉ vgFiltration {H} R 0`. -/
theorem vgFiltration_singleton_witness {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]
    (R : Type*) [CommRing R] [Nontrivial R] (H : ℙ K (Dual K V)) :
    (1 : VarchenkoGelfand ({H} : Finset (ℙ K (Dual K V))) R) ∈
        vgFiltration ({H} : Finset (ℙ K (Dual K V))) R 0 ∧
      heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep ∈
        vgFiltration ({H} : Finset (ℙ K (Dual K V))) R 1 ∧
      heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep ∉
        vgFiltration ({H} : Finset (ℙ K (Dual K V))) R 0 := by
  classical
  have h0 : (1 : VarchenkoGelfand ({H} : Finset (ℙ K (Dual K V))) R) ∈
      vgFiltration ({H} : Finset (ℙ K (Dual K V))) R 0 :=
    SetLike.one_mem_graded (vgFiltration ({H} : Finset (ℙ K (Dual K V))) R)
  have h1 : heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep ∈
      vgFiltration ({H} : Finset (ℙ K (Dual K V))) R 1 :=
    heaviside_rep_mem_vgFiltration_one (Finset.mem_singleton_self H)
  refine ⟨h0, h1, fun hmem ↦ ?_⟩
  rw [vgFiltration_zero, Submodule.mem_one] at hmem
  obtain ⟨r, hr⟩ := hmem
  let C : Chamber ({H} : Finset (ℙ K (Dual K V))) := Classical.arbitrary _
  have hconst : heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep C =
      heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep C.neg := by
    rw [← hr, Pi.algebraMap_apply, Pi.algebraMap_apply]
  have hneg_mem : -C.rep ∈ C.neg := (Chamber.mem_neg_iff C).mpr (by simpa using C.rep_mem)
  have hHmk : Projectivization.mk K H.rep H.rep_ne_zero ∈ ({H} : Finset (ℙ K (Dual K V))) := by
    simp [Projectivization.mk_rep]
  rcases lt_or_gt_of_ne (apply_rep_ne_zero hHmk C) with hlt | hgt
  · have hC0 : heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep C = 0 :=
      heaviside_apply_of_neg hHmk C.rep_mem hlt
    have hCn1 : heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep C.neg = 1 :=
      heaviside_apply_of_pos hHmk hneg_mem (by simpa using neg_pos.mpr hlt)
    exact zero_ne_one (hC0.symm.trans (hconst.trans hCn1))
  · have hC1 : heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep C = 1 :=
      heaviside_apply_of_pos hHmk C.rep_mem hgt
    have hCn0 : heaviside ({H} : Finset (ℙ K (Dual K V))) R H.rep C.neg = 0 :=
      heaviside_apply_of_neg hHmk hneg_mem (by simpa using neg_neg_of_pos hgt)
    exact one_ne_zero (hC1.symm.trans (hconst.trans hCn0))

/-- Concrete non-vacuity witness instantiating `vgFiltration_singleton_witness` on the coordinate
line `{coordPlaneZero ℚ}` in `Fin 2 → ℚ` over `ℤ`. -/
theorem vgFiltration_coordPlaneZero_witness :
    (1 : VarchenkoGelfand ({coordPlaneZero ℚ} : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) ℤ) ∈
        vgFiltration ({coordPlaneZero ℚ} : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) ℤ 0 ∧
      heaviside ({coordPlaneZero ℚ} : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) ℤ
          (coordPlaneZero ℚ).rep ∈
        vgFiltration ({coordPlaneZero ℚ} : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) ℤ 1 ∧
      heaviside ({coordPlaneZero ℚ} : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) ℤ
          (coordPlaneZero ℚ).rep ∉
        vgFiltration ({coordPlaneZero ℚ} : Finset (ℙ ℚ (Dual ℚ (Fin 2 → ℚ)))) ℤ 0 :=
  vgFiltration_singleton_witness ℤ (coordPlaneZero ℚ)

end Witnesses

end HyperplaneArrangement
