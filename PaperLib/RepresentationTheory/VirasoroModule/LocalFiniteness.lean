module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import PaperLib.RepresentationTheory.VirasoroModule.WhittakerPair

/-!
# Positive-Tail Annihilators, Weight-Bounded Submodules, and Eigenvalue Span Bounds

This file develops positive-tail annihilator submodules, weight-bounded local nilpotency and
local finiteness on irreducible Virasoro modules, and finite-dimensionality of positive-tail
images of eigenvectors:

* `posTailGen`, `posTailModeSpan`: mode generators `l_i` (`k < i`) inside
  `posTailSubalgebra K k` and their 1-dimensional Lie spans.
* `posTailAnnihilator`: for any `VirasoroAlgebra K`-module `M`, the subspace
  `{v ∈ M : ∀ i > k, l_i v = 0}` is a `nonnegSubalgebra K`-submodule of `M`.
* `isLocallyNilpotent_and_isLocallyFinite_of_posTail_annihilator`: any irreducible
  `VirasoroAlgebra K`-module possessing a nonzero vector killed by `posTailSubalgebra K n` is both
  `IsLocallyNilpotent` and `IsLocallyFinite` over `posTailSubalgebra K n`.

## Main declarations

* `VirasoroAlgebra.posTailGen`, `VirasoroAlgebra.posTailModeSpan`.
* `VirasoroAlgebra.posTailAnnihilator`: positive-tail annihilator `nonnegSubalgebra K`-submodule.
* `VirasoroAlgebra.isLocallyNilpotent_and_isLocallyFinite_of_posTail_annihilator`.
* `VirasoroAlgebra.exists_finset_span_posTail_of_eigenvalue` and
  `VirasoroAlgebra.finite_posTail_range_of_eigenvalue`: if `V` is a `posTailSubalgebra K k`-module
  on which `l_{k+1}` acts locally finitely and `l_{k+1} v = μ • v`, then
  `posTailSubalgebra K k · v` is finite-dimensional over `K`.
-/

public section

open Polynomial (X aeval)

namespace VirasoroAlgebra

section PosTailGenAndAnnihilator

variable (K : Type*) [Field K] [CharZero K]

/-- Mode generator `l_i` (`k < i`) inside `posTailSubalgebra K k`. -/
noncomputable def posTailGen (k i : ℕ) (hi : k < i) : posTailSubalgebra K k :=
  ⟨gen K (i : ℤ), gen_mem_posTailSubalgebra K (by exact_mod_cast hi)⟩

/-- Underlying Virasoro element of `posTailGen K k i hi` is `gen K i`. -/
@[simp] theorem coe_posTailGen (k i : ℕ) (hi : k < i) :
    (posTailGen K k i hi : VirasoroAlgebra K) = gen K (i : ℤ) := by rfl

/-- Lie bracket of mode generators inside `posTailSubalgebra K k`. -/
theorem lie_posTailGen {k i j : ℕ} (hi : k < i) (hj : k < j) :
    ⁅posTailGen K k i hi, posTailGen K k j hj⁆ =
      (((j : ℤ) - (i : ℤ) : K)) • posTailGen K k (i + j) (by omega) := by
  apply Subtype.ext
  change ⁅gen K (i : ℤ), gen K (j : ℤ)⁆ = ((j : ℤ) - (i : ℤ) : K) • gen K ((i + j : ℕ) : ℤ)
  rw [lie_gen_gen_of_add_ne_zero (by omega), Nat.cast_add]; push_cast; rfl

/-- One-dimensional subalgebra of `posTailSubalgebra K k` spanned by `l_i` (`k < i`). -/
noncomputable def posTailModeSpan (k i : ℕ) (hi : k < i) :
    LieSubalgebra K (posTailSubalgebra K k) :=
  LieSubalgebra.lieSpan K (posTailSubalgebra K k) {posTailGen K k i hi}

/-- Underlying subalgebra characterization of `posTailModeSpan`. -/
theorem posTailModeSpan_def (k i : ℕ) (hi : k < i) :
    posTailModeSpan K k i hi =
      LieSubalgebra.lieSpan K (posTailSubalgebra K k) {posTailGen K k i hi} := by rfl

/-- `posTailSubalgebra K k` equals the `K`-linear span of `{posTailGen K k i hi | k < i}`. -/
theorem posTailSubalgebra_span_posTailGen (k : ℕ) :
    Submodule.span K (Set.range fun p : {i : ℕ // k < i} ↦ posTailGen K k p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hx' : x ∈ (posTailSubalgebra K k).toSubmodule := hx
  rw [posTailSubalgebra_def] at hx'
  suffices ∀ u ∈ Submodule.span K (basis K '' {idx | ∃ i > (k : ℤ), idx = some i}),
      ∀ (hu : u ∈ posTailSubalgebra K k),
      (⟨u, hu⟩ : posTailSubalgebra K k) ∈
        Submodule.span K (Set.range fun p : {i : ℕ // k < i} ↦ posTailGen K k p.1 p.2) from
    this x hx' hx
  intro u hu
  refine Submodule.span_induction ?_ (fun _ ↦ Submodule.zero_mem _)
    (fun a b haS hbS ha hb hab ↦ by
      have ha' : a ∈ posTailSubalgebra K k := by
        rw [← LieSubalgebra.mem_toSubmodule, posTailSubalgebra_def]; exact haS
      have hb' : b ∈ posTailSubalgebra K k := by
        rw [← LieSubalgebra.mem_toSubmodule, posTailSubalgebra_def]; exact hbS
      exact Submodule.add_mem _ (ha ha') (hb hb'))
    (fun c a haS ha hca ↦ by
      have ha' : a ∈ posTailSubalgebra K k := by
        rw [← LieSubalgebra.mem_toSubmodule, posTailSubalgebra_def]; exact haS
      exact Submodule.smul_mem _ c (ha ha')) hu
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩ hmem
  have hipos : k < i.toNat := by omega
  have heq : (⟨basis K (some i), hmem⟩ : posTailSubalgebra K k) = posTailGen K k i.toNat hipos := by
    apply Subtype.ext; change basis K (some i) = gen K (i.toNat : ℤ)
    rw [basis_some]; congr 1; omega
  rw [heq]; exact Submodule.subset_span ⟨⟨i.toNat, hipos⟩, rfl⟩

/-- **Positive-tail annihilator submodule (`N = {v ∈ M : ∀ i > k, l_i v = 0}`)**:
since `posTailSubalgebra K k` is normalized by `nonnegSubalgebra K`, its annihilator in any
`VirasoroAlgebra K`-module `M` is a `nonnegSubalgebra K`-submodule of `M`. -/
noncomputable def posTailAnnihilator (k : ℕ) (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] :
    LieSubmodule K (nonnegSubalgebra K) M where
  carrier := {v : M | ∀ i : ℕ, k < i → ⁅gen K (i : ℤ), v⁆ = 0}
  zero_mem' _ _ := lie_zero _
  add_mem' {a b} ha hb i hi := by rw [lie_add, ha i hi, hb i hi, add_zero]
  smul_mem' c {a} ha i hi := by rw [lie_smul, ha i hi, smul_zero]
  lie_mem {y v} hv := by
    intro j hj
    change ⁅gen K (j : ℤ), ⁅(y : VirasoroAlgebra K), v⁆⁆ = 0
    have hy : y.1 ∈ Submodule.span K (basis K '' {idx | ∃ s ≥ 0, idx = some s}) := by
      rw [← nonnegSubalgebra_def]; exact y.2
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_lie, lie_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [smul_lie, lie_smul, ha, smul_zero]) hy
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [basis_some, leibniz_lie, hv j hj, lie_zero, add_zero,
      lie_gen_gen_of_add_ne_zero (by omega), smul_lie]
    have hjs : k < j + s.toNat := by omega
    have heq : (j : ℤ) + s = ((j + s.toNat : ℕ) : ℤ) := by omega
    rw [heq, hv (j + s.toNat) hjs, smul_zero]

/-- Membership characterization for `posTailAnnihilator K k M`. -/
@[simp] theorem mem_posTailAnnihilator_iff {k : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] {v : M} :
    v ∈ posTailAnnihilator K k M ↔ ∀ i : ℕ, k < i → ⁅gen K (i : ℤ), v⁆ = 0 := by rfl

/-- Elements of `posTailAnnihilator K k M` are annihilated by all of `posTailSubalgebra K k`. -/
theorem lie_posTail_eq_zero_of_mem_posTailAnnihilator {k : ℕ} {M : Type*} [AddCommGroup M]
    [Module K M] [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M]
    {v : M} (hv : v ∈ posTailAnnihilator K k M) (x : posTailSubalgebra K k) :
    ⁅x, v⁆ = 0 := by
  have hx : x ∈ (⊤ : Submodule K (posTailSubalgebra K k)) := trivial
  rw [← posTailSubalgebra_span_posTailGen K k] at hx
  refine Submodule.span_induction ?_ (zero_lie v)
    (fun a b _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [smul_lie, ha, smul_zero]) hx
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  exact hv i hi

end PosTailGenAndAnnihilator

section WeightBoundedSubmodule

variable {K : Type*} [Field K] [CharZero K]

private abbrev PosIdx (n : ℕ) : Type := {j : ℕ // n < j}

private def wtPos {n : ℕ} (l : List (PosIdx n)) : ℕ :=
  (l.map (·.1)).sum

@[simp] private lemma wtPos_nil {n : ℕ} : wtPos ([] : List (PosIdx n)) = 0 := rfl

@[simp] private lemma wtPos_cons {n : ℕ} (j : PosIdx n) (l : List (PosIdx n)) :
    wtPos (j :: l) = j.1 + wtPos l := rfl

private noncomputable def actTailList {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] :
    List (PosIdx n) → M → M
  | [], m => m
  | j :: l, m => actTailList l ⁅gen K (j.1 : ℤ), m⁆

@[simp] private lemma actTailList_zero {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M]
    (l : List (PosIdx n)) : actTailList (K := K) l (0 : M) = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [actTailList, ih]

private lemma actTailList_add {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M]
    (l : List (PosIdx n)) (a b : M) :
    actTailList (K := K) l (a + b) = actTailList (K := K) l a + actTailList (K := K) l b := by
  induction l generalizing a b with
  | nil => rfl
  | cons j l ih => simp [actTailList, lie_add, ih]

private lemma actTailList_smul {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M]
    (l : List (PosIdx n)) (c : K) (a : M) :
    actTailList (K := K) l (c • a) = c • actTailList (K := K) l a := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih => simp [actTailList, lie_smul, ih]

private lemma actTailList_central {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M]
    (l : List (PosIdx n)) (a : M) :
    actTailList (K := K) l ⁅central K, a⁆ = ⁅central K, actTailList (K := K) l a⁆ := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih =>
    simp only [actTailList]
    rw [← ih, leibniz_lie, lie_central_right, zero_lie, zero_add]

private lemma actTailList_gen_nonneg {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M]
    (s : ℕ) (l : List (PosIdx n)) :
    ∀ {a : M} {D : ℕ}, (∀ l' : List (PosIdx n), D < wtPos l' → actTailList (K := K) l' a = 0) →
      D < wtPos l → actTailList (K := K) l ⁅gen K (s : ℤ), a⁆ = 0 := by
  induction l with
  | nil => intro _ _ _ hlt; simp at hlt
  | cons j l ih =>
    intro a D ha hlt
    rw [wtPos_cons] at hlt
    simp only [actTailList]
    have hj : n < j.1 := j.2
    rw [leibniz_lie, actTailList_add, lie_gen_gen_of_add_ne_zero (by omega), smul_lie,
      actTailList_smul]
    have hfirst : actTailList (K := K) l ⁅gen K ((j.1 : ℤ) + (s : ℤ)), a⁆ = 0 := by
      let js : PosIdx n := ⟨j.1 + s, by omega⟩
      have heq : (j.1 : ℤ) + (s : ℤ) = (js.1 : ℤ) := rfl
      rw [heq]
      exact ha (js :: l) (by rw [wtPos_cons]; dsimp [js]; omega)
    rw [hfirst, smul_zero, zero_add]
    by_cases hDj : D < j.1
    · have hj0 : ⁅gen K (j.1 : ℤ), a⁆ = 0 := ha [j] (by simp [hDj])
      rw [hj0, lie_zero, actTailList_zero]
    · exact ih (D := D - j.1) (fun l' hl' ↦ ha (j :: l') (by rw [wtPos_cons]; omega)) (by omega)

private lemma actTailList_gen_neg {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] :
    ∀ (r : ℕ) (l : List (PosIdx n)) {a : M} {D : ℕ},
      (∀ l' : List (PosIdx n), D < wtPos l' → actTailList (K := K) l' a = 0) →
      D + r * (n + 1) < wtPos l → actTailList (K := K) l ⁅gen K (-(r : ℤ)), a⁆ = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ihr =>
    rcases r with _ | r'
    · intro l a D ha hlt
      simpa using actTailList_gen_nonneg 0 l ha (by omega)
    · set r := r' + 1
      intro l
      induction l with
      | nil => intro _ _ _ hlt; simp at hlt
      | cons j l ihl =>
        intro a D ha hlt
        rw [wtPos_cons] at hlt
        simp only [actTailList]
        have hj : n < j.1 := j.2
        rw [leibniz_lie, actTailList_add]
        have hcomm : actTailList (K := K) l ⁅⁅gen K (j.1 : ℤ), gen K (-(r : ℤ))⁆, a⁆ = 0 := by
          rcases lt_trichotomy j.1 r with hjr | hjr_eq | hjr
          · let d := r - j.1
            have hd_lt : d < r := by omega
            rw [lie_gen_gen_of_add_ne_zero (by omega), smul_lie, actTailList_smul,
              show (j.1 : ℤ) + -(r : ℤ) = -(d : ℤ) by omega]
            have hsub : D + d * (n + 1) < wtPos l := by
              have hmul : r * (n + 1) = d * (n + 1) + j.1 * (n + 1) := by
                rw [← add_mul, show d + j.1 = r by omega]
              have hj_le : j.1 ≤ j.1 * (n + 1) := Nat.le_mul_of_pos_right j.1 (by omega)
              omega
            rw [ihr d hd_lt l ha hsub, smul_zero]
          · rw [hjr_eq, lie_gen_neg_gen, add_lie, smul_lie, smul_lie, actTailList_add,
              actTailList_smul, actTailList_smul, actTailList_central]
            have hD_lt : D < wtPos l := by
              have hr_le : r ≤ r * (n + 1) := Nat.le_mul_of_pos_right r (by omega)
              omega
            rw [← Nat.cast_zero, actTailList_gen_nonneg 0 l ha hD_lt, ha l hD_lt,
              lie_zero, smul_zero, smul_zero, add_zero]
          · rw [lie_gen_gen_of_add_ne_zero (by omega), smul_lie, actTailList_smul]
            by_cases hjn : n < j.1 - r
            · let js : PosIdx n := ⟨j.1 - r, hjn⟩
              have hjs_wt : D < wtPos (js :: l) := by
                rw [wtPos_cons]; dsimp only [js]
                have hr_le : r ≤ r * (n + 1) := Nat.le_mul_of_pos_right r (by omega)
                omega
              have hjs0 : actTailList (K := K) l ⁅gen K (js.1 : ℤ), a⁆ = 0 := ha (js :: l) hjs_wt
              rw [show (j.1 : ℤ) + -(r : ℤ) = (js.1 : ℤ) by dsimp [js]; omega, hjs0, smul_zero]
            · let s := j.1 - r
              have hle : j.1 ≤ r * (n + 1) := by
                have h1 : j.1 ≤ r + n := by omega
                have h2 : r + n ≤ r + r * n := by
                  have : 1 * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
                  omega
                calc j.1 ≤ r + r * n := le_trans h1 h2
                  _ = r * (n + 1) := by ring
              have hD_lt : D < wtPos l := by omega
              rw [show (j.1 : ℤ) + -(r : ℤ) = (s : ℤ) by omega,
                actTailList_gen_nonneg s l ha hD_lt, smul_zero]
        rw [hcomm, zero_add]
        by_cases hDj : D < j.1
        · have hj0 : ⁅gen K (j.1 : ℤ), a⁆ = 0 := ha [j] (by simp [hDj])
          rw [hj0, lie_zero, actTailList_zero]
        · exact ihl (D := D - j.1)
            (fun l' hl' ↦ ha (j :: l') (by rw [wtPos_cons]; omega)) (by omega)

private noncomputable def posTailBoundedSubmodule (n : ℕ) (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] :
    LieSubmodule K (VirasoroAlgebra K) M where
  carrier := {m : M | ∃ D : ℕ, ∀ l : List (PosIdx n), D < wtPos l → actTailList (K := K) l m = 0}
  zero_mem' := ⟨0, fun l _ ↦ actTailList_zero l⟩
  add_mem' {a b} := by
    rintro ⟨Da, ha⟩ ⟨Db, hb⟩
    refine ⟨max Da Db, fun l hl ↦ ?_⟩
    rw [actTailList_add, ha l (lt_of_le_of_lt (le_max_left _ _) hl),
      hb l (lt_of_le_of_lt (le_max_right _ _) hl), add_zero]
  smul_mem' c {a} := by
    rintro ⟨Da, ha⟩
    exact ⟨Da, fun l hl ↦ by rw [actTailList_smul, ha l hl, smul_zero]⟩
  lie_mem {x a} := by
    rintro ⟨Da, ha⟩
    have hx : x ∈ (⊤ : Submodule K (VirasoroAlgebra K)) := trivial
    rw [← (basis K).span_eq] at hx
    refine Submodule.span_induction ?_ ⟨0, fun l _ ↦ by rw [zero_lie, actTailList_zero]⟩
      (fun u v _ _ ⟨Du, hu⟩ ⟨Dv, hv⟩ ↦ ⟨max Du Dv, fun l hl ↦ by
        rw [add_lie, actTailList_add, hu l (lt_of_le_of_lt (le_max_left _ _) hl),
          hv l (lt_of_le_of_lt (le_max_right _ _) hl), add_zero]⟩)
      (fun c u _ ⟨Du, hu⟩ ↦ ⟨Du, fun l hl ↦ by
        rw [smul_lie, actTailList_smul, hu l hl, smul_zero]⟩) hx
    rintro _ ⟨idx, rfl⟩
    cases idx with
    | none =>
      refine ⟨Da, fun l hl ↦ ?_⟩
      rw [basis_none, actTailList_central, ha l hl, lie_zero]
    | some i =>
      rw [basis_some]
      by_cases hi : 0 ≤ i
      · refine ⟨Da, fun l hl ↦ ?_⟩
        rw [show i = (i.toNat : ℤ) by omega]
        exact actTailList_gen_nonneg i.toNat l ha hl
      · refine ⟨Da + (-i).toNat * (n + 1), fun l hl ↦ ?_⟩
        have hieq : i = -((-i).toNat : ℤ) := by omega
        rw [hieq]
        exact actTailList_gen_neg (-i).toNat l ha hl

private lemma foldr_posTail_eq_zero_of_bounded {n D : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] {m : M}
    (hm : ∀ l : List (PosIdx n), D < wtPos l → actTailList (K := K) l m = 0) :
    ∀ (lx : List (posTailSubalgebra K n)) (acc : List (PosIdx n)),
      D < lx.length + wtPos acc →
        actTailList (K := K) acc (lx.foldr (fun x v ↦ ⁅x, v⁆) m) = 0 := by
  intro lx
  induction lx with
  | nil => intro acc hlt; exact hm acc (by simpa using hlt)
  | cons x lx ih =>
    intro acc hlt
    simp only [List.foldr_cons, List.length_cons] at hlt ⊢
    have hx : x ∈ (⊤ : Submodule K (posTailSubalgebra K n)) := trivial
    rw [← posTailSubalgebra_span_posTailGen K n] at hx
    refine Submodule.span_induction ?_ (by rw [zero_lie, actTailList_zero])
      (fun a b _ _ ha hb ↦ by rw [add_lie, actTailList_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [smul_lie, actTailList_smul, ha, smul_zero]) hx
    rintro _ ⟨j, rfl⟩
    exact ih (j :: acc) (by rw [wtPos_cons]; have := j.2; omega)

private lemma finite_lieSpan_of_bounded {n D : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (VirasoroAlgebra K) M] [LieModule K (VirasoroAlgebra K) M] {m : M}
    (hm : ∀ l : List (PosIdx n), D < wtPos l → actTailList (K := K) l m = 0) :
    Module.Finite K (LieSubmodule.lieSpan K (posTailSubalgebra K n) {m}) := by
  classical
  let Box : Type := Σ s : Fin (D + 1), Fin s.1 → Finset.Ioc n (n + D + 1)
  let toWord (b : Box) : List (PosIdx n) :=
    (List.finRange b.1.1).map fun r ↦ ⟨(b.2 r).1, (Finset.mem_Ioc.mp (b.2 r).2).1⟩
  let S : Submodule K M :=
    Submodule.span K (Set.range fun b : Box ↦ actTailList (K := K) (toWord b) m)
  have _ : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range _)
  have hword_mem : ∀ l : List (PosIdx n), actTailList (K := K) l m ∈ S := fun l ↦ by
    by_cases hlt : D < wtPos l
    · rw [hm l hlt]; exact S.zero_mem
    · push Not at hlt
      have hlen : l.length ≤ D := by
        have hsum : l.length ≤ wtPos l := by
          clear hlt hm
          induction l with
          | nil => simp
          | cons j l ih => rw [List.length_cons, wtPos_cons]; have := j.2; omega
        omega
      have hall : ∀ r : Fin l.length, n < (l.get r).1 ∧ (l.get r).1 ≤ n + D + 1 := fun r ↦ by
        refine ⟨(l.get r).2, ?_⟩
        have hmem : (l.get r).1 ∈ l.map (·.1) := List.mem_map_of_mem (List.get_mem l r)
        have hle_wt : (l.get r).1 ≤ wtPos l := List.le_sum_of_mem hmem
        omega
      let b : Box := ⟨⟨l.length, by omega⟩, fun r ↦ ⟨(l.get r).1, Finset.mem_Ioc.mpr (hall r)⟩⟩
      have heq : toWord b = l := by
        apply List.ext_getElem
        · simp [toWord, b]
        · intro r hr1 hr2; simp [toWord, b]
      rw [← heq]
      exact Submodule.subset_span ⟨b, rfl⟩
  have hS_lie : ∀ (x : posTailSubalgebra K n) (u : M), u ∈ S → ⁅x, u⁆ ∈ S := fun x u hu ↦ by
    have hx : x ∈ (⊤ : Submodule K (posTailSubalgebra K n)) := trivial
    rw [← posTailSubalgebra_span_posTailGen K n] at hx
    refine Submodule.span_induction ?_ (by rw [zero_lie]; exact S.zero_mem)
      (fun a b _ _ ha hb ↦ by rw [add_lie]; exact S.add_mem ha hb)
      (fun c a _ ha ↦ by rw [smul_lie]; exact S.smul_mem c ha) hx
    rintro _ ⟨j, rfl⟩
    refine Submodule.span_induction ?_ (by rw [lie_zero]; exact S.zero_mem)
      (fun a b _ _ ha hb ↦ by rw [lie_add]; exact S.add_mem ha hb)
      (fun c a _ ha ↦ by rw [lie_smul]; exact S.smul_mem c ha) hu
    rintro _ ⟨b, rfl⟩
    change ⁅gen K (j.1 : ℤ), actTailList (K := K) (toWord b) m⁆ ∈ S
    have happ : ∀ (w : List (PosIdx n)) (v : M),
        ⁅gen K (j.1 : ℤ), actTailList (K := K) w v⁆ = actTailList (K := K) (w ++ [j]) v := by
      intro w
      induction w with
      | nil => intro _; rfl
      | cons q w ih => intro v; simp [actTailList, ih]
    rw [happ]
    exact hword_mem _
  let SLie : LieSubmodule K (posTailSubalgebra K n) M :=
    { S with lie_mem := fun {x u} hu ↦ hS_lie x u hu }
  have hm_mem : m ∈ SLie := by
    let b0 : Box := ⟨⟨0, Nat.zero_lt_succ D⟩, fun r ↦ r.elim0⟩
    change actTailList (K := K) (toWord b0) m ∈ S
    exact Submodule.subset_span ⟨b0, rfl⟩
  have hle : (LieSubmodule.lieSpan K (posTailSubalgebra K n) {m} : Submodule K M) ≤ S :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hm_mem)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- **Positive-tail nilpotency and local finiteness from a nonzero annihilated vector**
: if an irreducible `VirasoroAlgebra K`-module `L` contains a
nonzero vector annihilated by `{l_i : i > n}`, then `posTailSubalgebra K n` acts both locally
nilpotently and locally finitely on `L`. -/
theorem isLocallyNilpotent_and_isLocallyFinite_of_posTail_annihilator {n : ℕ}
    {L : Type*} [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    {v₀ : L} (hv₀ : v₀ ≠ 0) (hann : ∀ i : ℕ, n < i → ⁅gen K (i : ℤ), v₀⁆ = 0) :
    LieModule.IsLocallyNilpotent K (posTailSubalgebra K n) L ∧
      LieModule.IsLocallyFinite K (posTailSubalgebra K n) L := by
  let B := posTailBoundedSubmodule (K := K) n L
  have hv₀_mem : v₀ ∈ B := by
    refine ⟨0, fun l hl ↦ ?_⟩
    cases l with
    | nil => simp at hl
    | cons j l => simp only [actTailList]; rw [hann j.1 j.2, actTailList_zero]
  have hne_bot : B ≠ ⊥ := fun hbot ↦ hv₀ (by rwa [hbot, LieSubmodule.mem_bot] at hv₀_mem)
  have htop : B = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top B).resolve_left hne_bot
  have hall : ∀ m : L, m ∈ B := fun m ↦ htop ▸ trivial
  refine ⟨(LieModule.isLocallyNilpotent_def K (posTailSubalgebra K n) L).mpr fun m ↦ ?_,
    (LieModule.isLocallyFinite_def K (posTailSubalgebra K n) L).mpr fun m ↦ ?_⟩
  · obtain ⟨D, hD⟩ := hall m
    refine ⟨D + 1, fun lx hlx ↦ ?_⟩
    simpa [actTailList] using foldr_posTail_eq_zero_of_bounded hD lx [] (by omega)
  · obtain ⟨D, hD⟩ := hall m
    exact finite_lieSpan_of_bounded hD

end WeightBoundedSubmodule

section Lemma6

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma exists_monic_annihilator_of_isLocallyFinite_span {G V : Type*} [LieRing G]
    [LieAlgebra K G] [AddCommGroup V] [Module K V] [LieRingModule G V] [LieModule K G V]
    {x : G} (hlf : LieModule.IsLocallyFinite K (LieSubalgebra.lieSpan K G {x}) V)
    (μ : K) (u : V) :
    ∃ P : Polynomial K, P.Monic ∧ 1 ≤ P.natDegree ∧
      (aeval (LieModule.toEnd K G V x - μ • (1 : Module.End K V)) P) u = 0 := by
  let H := LieSubalgebra.lieSpan K G {x}
  let W := LieSubmodule.lieSpan K H {u}
  have _ : Module.Finite K W := (LieModule.isLocallyFinite_def K H V).mp hlf u
  let T : Module.End K V := LieModule.toEnd K G V x - μ • (1 : Module.End K V)
  have hW_inv : ∀ w ∈ W.toSubmodule, T w ∈ W.toSubmodule := fun w hw ↦ by
    have hxH : x ∈ H := LieSubalgebra.subset_lieSpan (Set.mem_singleton x)
    have hxw : ⁅(⟨x, hxH⟩ : H), w⁆ ∈ W := W.lie_mem hw
    exact W.toSubmodule.sub_mem hxw (W.toSubmodule.smul_mem μ hw)
  let T₀ : Module.End K W.toSubmodule := T.restrict hW_inv
  let P : Polynomial K := X * T₀.charpoly
  have hmonic : P.Monic := Polynomial.monic_X.mul T₀.charpoly_monic
  have hdeg : 1 ≤ P.natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero T₀.charpoly_monic.ne_zero,
      Polynomial.natDegree_X]
    omega
  refine ⟨P, hmonic, hdeg, ?_⟩
  have hval : ∀ Q : Polynomial K, ∀ w : W.toSubmodule,
      ((aeval T₀ Q w : W.toSubmodule) : V) = (aeval T Q) w.1 := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      intro w
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
        hp w, hq w]
    | monomial d c =>
      intro w
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        smul_mul_assoc, one_mul, one_mul, LinearMap.smul_apply, LinearMap.smul_apply,
        Submodule.coe_smul_of_tower]
      congr 1
      induction d generalizing w with
      | zero => rfl
      | succ d ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change T ((T₀ ^ d) w).1 = T ((T ^ d) w.1)
        rw [ih w]
  have huW : u ∈ W.toSubmodule := LieSubmodule.subset_lieSpan (Set.mem_singleton u)
  rw [← hval P ⟨u, huW⟩, show P = X * T₀.charpoly from rfl, map_mul, T₀.aeval_self_charpoly,
    mul_zero, LinearMap.zero_apply, Submodule.coe_zero]

private def shiftProd (k i s : ℕ) : ℤ :=
  (Finset.range s).prod fun r ↦ ((i + r * (k + 1) : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)

private lemma shiftProd_ne_zero {k i : ℕ} (hi : k + 2 ≤ i) (s : ℕ) :
    (shiftProd k i s : K) ≠ 0 := by
  dsimp [shiftProd]
  rw [Int.cast_prod]
  refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Int.cast_ne_zero.mpr ?_
  have hmul : (0 : ℤ) ≤ (r : ℤ) * ((k : ℤ) + 1) := mul_nonneg (Int.natCast_nonneg r) (by omega)
  omega

private lemma shift_pow_posTailGen {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    {v : V} {μ : K} (hv : ⁅posTailGen K k (k + 1) (lt_add_one k), v⁆ = μ • v)
    {i : ℕ} (hi : k < i) (s : ℕ) :
    ((LieModule.toEnd K (posTailSubalgebra K k) V (posTailGen K k (k + 1) (lt_add_one k)) -
      μ • (1 : Module.End K V)) ^ s) ⁅posTailGen K k i hi, v⁆ =
      (shiftProd k i s : K) • ⁅posTailGen K k (i + s * (k + 1)) (by omega), v⁆ := by
  induction s with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    simp [shiftProd]
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
      LieModule.toEnd_apply_apply, LinearMap.smul_apply, one_apply_eq_self, leibniz_lie, hv,
      lie_smul, add_sub_cancel_right, lie_posTailGen, smul_lie, smul_smul]
    have hidx : (k + 1) + (i + s * (k + 1)) = i + (s + 1) * (k + 1) := by ring
    have hgen : posTailGen K k ((k + 1) + (i + s * (k + 1))) (by omega) =
        posTailGen K k (i + (s + 1) * (k + 1)) (by omega) := by
      apply Subtype.ext; simp [hidx]
    rw [hgen]
    congr 1
    dsimp [shiftProd]
    rw [Finset.prod_range_succ]
    push_cast; ring

/-- Quantitative spanning bound: there exists `m ≥ k + 1` such that
every `l_j v` (`j > k`) lies in the `K`-span of `{v} ∪ {l_q v : k + 2 ≤ q ≤ m}`. -/
theorem exists_finset_span_posTail_of_eigenvalue {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    (hlf : LieModule.IsLocallyFinite K (posTailModeSpan K k (k + 1) (lt_add_one k)) V)
    {v : V} {μ : K} (hv : ⁅posTailGen K k (k + 1) (lt_add_one k), v⁆ = μ • v) :
    ∃ m : ℕ, k + 1 ≤ m ∧ ∀ j : ℕ, (hj : k < j) →
      ⁅posTailGen K k j hj, v⁆ ∈ Submodule.span K ({v} ∪
        Set.range fun q : Finset.Icc (k + 2) m ↦
          ⁅posTailGen K k q.1 (by have := (Finset.mem_Icc.mp q.2).1; omega), v⁆) := by
  classical
  let a := k + 1
  let T : Module.End K V :=
    LieModule.toEnd K (posTailSubalgebra K k) V (posTailGen K k a (lt_add_one k)) -
      μ • (1 : Module.End K V)
  let R := Finset.Icc (k + 2) (2 * k + 2)
  have hex : ∀ i : {i : ℕ // i ∈ R}, ∃ P : Polynomial K, P.Monic ∧ 1 ≤ P.natDegree ∧
      (aeval T P) ⁅posTailGen K k i.1 (by have := (Finset.mem_Icc.mp i.2).1; omega), v⁆ = 0 :=
    fun i ↦ exists_monic_annihilator_of_isLocallyFinite_span hlf μ
      ⁅posTailGen K k i.1 (by have := (Finset.mem_Icc.mp i.2).1; omega), v⁆
  choose P hP_monic hP_deg hP_ann using hex
  let M_max := Finset.univ.sup fun i : {i : ℕ // i ∈ R} ↦ (P i).natDegree
  let m := (M_max + 2) * a
  have hm_ge : k + 1 ≤ m := Nat.le_mul_of_pos_left a (by omega)
  refine ⟨m, hm_ge, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hj_eq : j = k + 1
    · subst hj_eq; rw [hv]
      exact Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_union_left _ rfl))
    · have hj2 : k + 2 ≤ j := by omega
      by_cases hjm : j ≤ m
      · refine Submodule.subset_span (Set.mem_union_right _ ?_)
        exact ⟨⟨j, Finset.mem_Icc.mpr ⟨hj2, hjm⟩⟩, rfl⟩
      · have hgt : m < j := by omega
        let i_val := (k + 2) + (j - (k + 2)) % a
        let q := (j - (k + 2)) / a
        have hi_R : i_val ∈ R := by
          rw [Finset.mem_Icc]
          have hmod : (j - (k + 2)) % a < a := Nat.mod_lt _ (by dsimp [a]; omega)
          dsimp [i_val, a] at hmod ⊢; omega
        have hj_decomp : j = i_val + q * a := by
          have hdiv := Nat.mod_add_div (j - (k + 2)) a
          rw [mul_comm a ((j - (k + 2)) / a)] at hdiv
          dsimp only [i_val, q]; omega
        let idx : {i : ℕ // i ∈ R} := ⟨i_val, hi_R⟩
        have hdeg_le : (P idx).natDegree ≤ M_max :=
          Finset.le_sup (f := fun i : {i : ℕ // i ∈ R} ↦ (P i).natDegree) (Finset.mem_univ idx)
        have hq_ge : (P idx).natDegree ≤ q := by
          have hi_ub : i_val ≤ 2 * a := by have := (Finset.mem_Icc.mp hi_R).2; dsimp [a]; omega
          have h1 : (M_max + 2) * a < i_val + q * a := hj_decomp ▸ hgt
          have h2 : M_max * a + 2 * a < i_val + q * a := by
            rwa [show (M_max + 2) * a = M_max * a + 2 * a by ring] at h1
          have h3 : M_max < q :=
            (Nat.mul_lt_mul_right (show 0 < a by dsimp [a]; omega)).mp (by omega)
          omega
        let t := q - (P idx).natDegree
        have hqt : t + (P idx).natDegree = q := by omega
        let hi_pos : k < i_val := by have := (Finset.mem_Icc.mp hi_R).1; omega
        have hzero : ((T ^ t) ((aeval T (P idx)) ⁅posTailGen K k i_val hi_pos, v⁆)) = 0 := by
          rw [hP_ann idx, map_zero]
        have hexp : (aeval T (P idx)) ⁅posTailGen K k i_val hi_pos, v⁆ =
            (T ^ (P idx).natDegree) ⁅posTailGen K k i_val hi_pos, v⁆ +
              ∑ s ∈ Finset.range (P idx).natDegree,
                (P idx).coeff s • (T ^ s) ⁅posTailGen K k i_val hi_pos, v⁆ := by
          conv_lhs => rw [(P idx).as_sum_range_C_mul_X_pow]
          rw [map_sum, LinearMap.sum_apply, Finset.sum_range_succ, add_comm]
          congr 1
          · rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
              (hP_monic idx).coeff_natDegree, map_one, one_mul]
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]
        rw [hexp, map_add, map_sum] at hzero
        have hpow_comb : ∀ d : ℕ, (T ^ t) ((T ^ d) ⁅posTailGen K k i_val hi_pos, v⁆) =
            (shiftProd k i_val (t + d) : K) •
              ⁅posTailGen K k (i_val + (t + d) * a) (by
                have : 0 ≤ (t + d) * a := Nat.zero_le _; omega), v⁆ := fun d ↦ by
          rw [← mul_apply_eq_comp, ← pow_add, shift_pow_posTailGen hv hi_pos (t + d)]
        rw [hpow_comb (P idx).natDegree] at hzero
        have hlead_ne : (shiftProd k i_val (t + (P idx).natDegree) : K) ≠ 0 :=
          shiftProd_ne_zero (Finset.mem_Icc.mp hi_R).1 _
        have hpos_j : k < i_val + (t + (P idx).natDegree) * a := by
          have : 0 ≤ (t + (P idx).natDegree) * a := Nat.zero_le _; omega
        have hlead_eq : ⁅posTailGen K k j hj, v⁆ =
            ⁅posTailGen K k (i_val + (t + (P idx).natDegree) * a) hpos_j, v⁆ := by
          congr 1; apply Subtype.ext; simp [hqt, ← hj_decomp]
        rw [hlead_eq]
        have hsub : ⁅posTailGen K k (i_val + (t + (P idx).natDegree) * a) hpos_j, v⁆ =
            -(shiftProd k i_val (t + (P idx).natDegree) : K)⁻¹ •
              ∑ s ∈ Finset.range (P idx).natDegree,
                (T ^ t) ((P idx).coeff s • (T ^ s) ⁅posTailGen K k i_val hi_pos, v⁆) := by
          have h1 := eq_neg_of_add_eq_zero_left hzero
          have h2 := congrArg ((shiftProd k i_val (t + (P idx).natDegree) : K)⁻¹ • ·) h1
          rwa [inv_smul_smul₀ hlead_ne, smul_neg, ← neg_smul] at h2
        rw [hsub, neg_smul]
        refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs ↦ ?_))
        rw [map_smul, hpow_comb s, smul_smul]
        have hs_lt : s < (P idx).natDegree := Finset.mem_range.mp hs
        have hlt_j : i_val + (t + s) * a < j := by
          have : (t + s) * a < q * a :=
            (Nat.mul_lt_mul_right (show 0 < a by dsimp [a]; omega)).mpr (by omega)
          omega
        have hpos_s : k < i_val + (t + s) * a := by
          have : 0 ≤ (t + s) * a := Nat.zero_le _; omega
        exact Submodule.smul_mem _ _ (ih (i_val + (t + s) * a) hlt_j hpos_s)

/-- **Positive-Tail Eigenvalue Span Lemma**: if `V` is a `posTailSubalgebra K k`-module on which
`l_{k+1}` acts locally finitely and `l_{k+1} v = μ • v`, then `posTailSubalgebra K k · v` is
finite-dimensional over `K`. -/
theorem finite_posTail_range_of_eigenvalue {k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (posTailSubalgebra K k) V] [LieModule K (posTailSubalgebra K k) V]
    (hlf : LieModule.IsLocallyFinite K (posTailModeSpan K k (k + 1) (lt_add_one k)) V)
    {v : V} {μ : K} (hv : ⁅posTailGen K k (k + 1) (lt_add_one k), v⁆ = μ • v) :
    Module.Finite K (LinearMap.range ((LieModule.toEnd K (posTailSubalgebra K k) V).flip v)) := by
  obtain ⟨m, _, hspan⟩ := exists_finset_span_posTail_of_eigenvalue hlf hv
  let GenSet : Set V := {v} ∪ Set.range fun q : Finset.Icc (k + 2) m ↦
    ⁅posTailGen K k q.1 (by have := (Finset.mem_Icc.mp q.2).1; omega), v⁆
  let S := Submodule.span K GenSet
  have _ : Module.Finite K S :=
    Module.Finite.span_of_finite K ((Set.finite_singleton v).union (Set.finite_range _))
  have hle : LinearMap.range ((LieModule.toEnd K (posTailSubalgebra K k) V).flip v) ≤ S := by
    rintro _ ⟨x, rfl⟩
    change ⁅x, v⁆ ∈ S
    have hx : x ∈ (⊤ : Submodule K (posTailSubalgebra K k)) := trivial
    rw [← posTailSubalgebra_span_posTailGen K k] at hx
    refine Submodule.span_induction ?_ (by rw [zero_lie]; exact S.zero_mem)
      (fun a b _ _ ha hb ↦ by rw [add_lie]; exact S.add_mem ha hb)
      (fun c a _ ha ↦ by rw [smul_lie]; exact S.smul_mem c ha) hx
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact hspan j hj
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end Lemma6

end VirasoroAlgebra
