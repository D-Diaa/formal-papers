module

public import PaperLib.GroupTheory.Braid.SalvettiMatching
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Integral and Rational Cohomology of the De Concini–Salvetti Complex: Arnol'd's Theorems

This module proves, solely under standard Lean axioms (zero `megatheorem`s), the integral and
rational cohomology structure of the De Concini–Salvetti cochain complex
`PaperLib.BraidGroup.SalvettiComplex` via the discrete Morse matching machinery of
`PaperLib.GroupTheory.Braid.SalvettiMatching`:

1. **Odd-part splitting, even-strand repetition, surjectivity, and integral stability**:
   - `PaperLib.BraidGroup.bijective_salvettiRestrictCohomology_of_even`: over any commutative
     ring `R`, $\pi_{2m}^*$ is bijective for every $m, k \in \mathbb{N}$.
   - `PaperLib.BraidGroup.surjective_salvettiRestrictCohomology`: over any commutative ring `R`,
     $\pi_n^*$ is surjective for every $n, k \in \mathbb{N}$.
   - `PaperLib.BraidGroup.salvettiCohomology_int_stability`: for $i \ge 2$ and $n \ge 2i - 2$,
     $H^i(C_{\mathrm{Sal}}^\bullet(n; \mathbb{Z})) \simeq_{\mathbb{Z}}
     H^i(C_{\mathrm{Sal}}^\bullet(2i - 2; \mathbb{Z}))$.
2. **Rational acyclicity and integral finiteness** (Arnol'd):
   - `PaperLib.BraidGroup.subsingleton_salvettiCohomology_rat_of_two_le`:
     $H^k(C_{\mathrm{Sal}}^\bullet(n; \mathbb{Q})) = 0$ for all $n \in \mathbb{N}$ and $k \ge 2$.
   - `PaperLib.BraidGroup.finite_salvettiCohomology_int`:
     $H^k(C_{\mathrm{Sal}}^\bullet(n; \mathbb{Z}))$ is finite for all $n \in \mathbb{N}$ and
     $k \ge 2$.

## References

- V. I. Arnol'd, "On some topological invariants of algebraic functions" (Russian),
  *Trudy Moskov. Mat. Obshch.* **21** (1970), 27–46 (Theorems 1–4); English transl.,
  *Trans. Moscow Math. Soc.* **21** (1970), 30–52.
- C. De Concini and M. Salvetti, "Cohomology of Artin groups", *Math. Res. Lett.* **3** (1996),
  no. 2, 293–297, Theorem 1 (DOI: `10.4310/MRL.1996.v3.n2.a13`).
- C. De Concini, C. Procesi, and M. Salvetti, "Arithmetic properties of the cohomology of braid
  groups", *Topology* **40** (2001), no. 4, 739–751, Sections 1–2
  (DOI: `10.1016/S0040-9383(99)00081-6`).
-/

public section

universe u

namespace PaperLib

namespace BraidGroup

/-! ### 1. Odd-Part Splitting, Repetition, Surjectivity, and Integral Stability -/

section OddPartSplitting

private def hasOddList (l : List ℕ) : Bool :=
  l.any fun a ↦ a % 2 == 1

private theorem hasOddList_eq_true_iff {l : List ℕ} :
    hasOddList l = true ↔ ∃ a ∈ l, a % 2 = 1 := by
  simp [hasOddList]

private theorem hasOddList_eq_false_iff {l : List ℕ} :
    hasOddList l = false ↔ ∀ a ∈ l, a % 2 = 0 := by
  constructor
  · intro h a ha
    have hne : (a % 2 == 1) ≠ true := by
      intro ht
      have := hasOddList_eq_true_iff.mpr ⟨a, ha, by simpa using ht⟩
      rw [h] at this
      exact Bool.noConfusion this
    have : a % 2 ≠ 1 := fun h1 ↦ hne (by simp [h1])
    omega
  · intro h
    cases ho : hasOddList l with
    | false => rfl
    | true =>
      obtain ⟨a, ha, h1⟩ := hasOddList_eq_true_iff.mp ho
      have := h a ha
      omega

private theorem hasOddList_of_sum_odd {l : List ℕ} (h : l.sum % 2 = 1) :
    hasOddList l = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.sum_cons] at h
    by_cases ha : a % 2 = 1
    · exact hasOddList_eq_true_iff.mpr ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, h1⟩ := hasOddList_eq_true_iff.mp (ih (by omega))
      exact hasOddList_eq_true_iff.mpr ⟨b, List.mem_cons_of_mem a hb, h1⟩

private theorem not_odd_and_odd_of_salvettiWeight_ne_zero {R : Type u} [CommRing R] {a b : ℕ}
    (hw : (salvettiWeight a b : R) ≠ 0) : ¬ (Odd a ∧ Odd b) := by
  intro h
  apply hw
  simp [salvettiWeight_def, h]

private theorem hasOddList_splitList {R : Type u} [CommRing R] {l : List ℕ} {t a : ℕ}
    (ht : t < l.length) (ha2 : a < l[t])
    (hw : (salvettiWeight a (l[t] - a) : R) ≠ 0) :
    hasOddList (splitList l t a) = hasOddList l := by
  have hno := not_odd_and_odd_of_salvettiWeight_ne_zero hw
  have hparity : (a % 2 = 1 ∨ (l[t] - a) % 2 = 1) ↔ l[t] % 2 = 1 := by
    rw [Nat.odd_iff, Nat.odd_iff] at hno; omega
  have hlen : (splitList l t a).length = l.length + 1 := length_splitList ht
  apply Bool.eq_iff_iff.mpr
  rw [hasOddList_eq_true_iff, hasOddList_eq_true_iff]
  constructor
  · rintro ⟨x, hx, h1⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases h1lt : i < t
    · rw [getElem_splitList_lt h1lt hi (by omega)] at h1
      exact ⟨l[i]'(by omega), List.getElem_mem (by omega), h1⟩
    · by_cases h2eq : i = t
      · have h1' : (splitList l t a)[t]'(by omega) % 2 = 1 := by simpa [h2eq] using h1
        rw [getElem_splitList_eq ht] at h1'
        exact ⟨l[t]'ht, List.getElem_mem ht, hparity.mp (Or.inl h1')⟩
      · by_cases h3eq : i = t + 1
        · have h1' : (splitList l t a)[t + 1]'(by omega) % 2 = 1 := by simpa [h3eq] using h1
          rw [getElem_splitList_succ ht] at h1'
          exact ⟨l[t]'ht, List.getElem_mem ht, hparity.mp (Or.inr h1')⟩
        · rw [getElem_splitList_gt ht (by omega) hi] at h1
          exact ⟨l[i - 1]'(by omega), List.getElem_mem (by omega), h1⟩
  · rintro ⟨x, hx, h1⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases h1lt : i < t
    · refine ⟨(splitList l t a)[i]'(by omega), List.getElem_mem (by omega), ?_⟩
      rwa [getElem_splitList_lt h1lt (by omega) hi]
    · by_cases h2eq : i = t
      · have h1' : l[t]'ht % 2 = 1 := by simpa [h2eq] using h1
        rcases hparity.mpr h1' with ha1 | hb1
        · refine ⟨(splitList l t a)[t]'(by omega), List.getElem_mem (by omega), ?_⟩
          rwa [getElem_splitList_eq ht]
        · refine ⟨(splitList l t a)[t + 1]'(by omega), List.getElem_mem (by omega), ?_⟩
          rwa [getElem_splitList_succ ht]
      · refine ⟨(splitList l t a)[i + 1]'(by omega), List.getElem_mem (by omega), ?_⟩
        have hgt : t + 1 < i + 1 := by omega
        have hget := getElem_splitList_gt (a := a) ht hgt (by omega)
        simpa [Nat.add_sub_cancel] using hget.symm ▸ h1

private theorem odd_lastIdx_exact (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ k, SalvettiComp n k → Prop)
    (hP_odd : ∀ k c, P k c → hasOddList c.1 = true)
    (hP_split : ∀ k (c : SalvettiComp n (k + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P k (splitComp c t ht a ha1 ha2) ↔ P (k + 1) c))
    (hP_merge : ∀ k (c : SalvettiComp n k) t (ht : t + 1 < c.1.length),
      P k c → c.1[t] = 1 → (c.1[t + 1] % 2 == 1) = false →
      P (k + 1) (mergeComp c t ht)) :
    (∀ z : SalvettiCochain R n 0,
      (∀ c, ¬ (P 0 c ∧ c.1.getLast? ≠ some 1) → z c = 0) →
      salvettiDiff R n 0 z = 0 → z = 0) ∧
    (∀ m (z : SalvettiCochain R n (m + 1)),
      (∀ c, ¬ (P (m + 1) c ∧ c.1.getLast? ≠ some 1) → z c = 0) →
      salvettiDiff R n (m + 1) z = 0 →
      ∃ y : SalvettiCochain R n m,
        (∀ c, ¬ (P m c ∧ c.1.getLast? ≠ some 1) → y c = 0) ∧
          salvettiDiff R n m y = z) := by
  refine exact_of_lastIdx_matching R n (fun a ↦ a % 2 == 1) 1 (le_refl 1) rfl P
    (fun k c hP ↦ by
      obtain ⟨a, ha, h1⟩ := hasOddList_eq_true_iff.mp (hP_odd k c hP)
      exact ⟨a, ha, by simp [h1]⟩)
    (fun k c _ a ha ↦ c.2.1 a ha) hP_split hP_merge ?_ ?_ ?_ ?_ ?_
  · intro k c t ht a _ ha2 _ hw
    have hno := not_odd_and_odd_of_salvettiWeight_ne_zero hw
    rw [Nat.odd_iff, Nat.odd_iff] at hno
    simp only [beq_iff_eq]
    constructor <;> omega
  · intro b _ hb
    simp only [beq_eq_false_iff_ne] at hb
    simp only [beq_iff_eq]; omega
  · intro a ha1 ha2
    simp only [beq_iff_eq] at ha2
    simp only [beq_eq_false_iff_ne]; omega
  · intro a ha1 ha2; omega
  · intro a ha1 ha2
    simp only [beq_iff_eq] at ha2
    have hno : ¬ (Odd 1 ∧ Odd (a - 1)) := by
      rw [Nat.odd_iff, Nat.odd_iff]; omega
    have hw : salvettiWeight 1 (a - 1) = 1 := by
      have h12 : (1 : ℕ) / 2 = 0 := rfl
      rw [salvettiWeight_def, ite_eq_right (fun h ↦ (hno h).elim), h12, Nat.choose_zero_right]
    rw [hw, Nat.cast_one]
    exact isUnit_one

private noncomputable def salvettiCohomologyEquivBlockUnit (R : Type u) [CommRing R] (n k : ℕ) :
    salvettiCohomology R n k ≃ₗ[R] blockCohomology R n (fun _ _ ↦ () = ()) k :=
  (salvettiCohomologyBlockEquiv R n {()} (fun _ _ ↦ ())
    (fun _ _ ↦ Finset.mem_singleton_self ()) (fun _ _ _ _ _ _ _ _ ↦ rfl) k).trans
    { toFun := fun f ↦ f ⟨(), Finset.mem_singleton_self ()⟩
      invFun := fun x i ↦
        match i with
        | ⟨(), _⟩ => x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun ⟨u, _⟩ ↦ by cases u; rfl
      right_inv := fun _ ↦ rfl }

private theorem salvettiCohomologyEquivBlockUnit_mk (R : Type u) [CommRing R] (n k : ℕ)
    (z : salvettiZ R n k)
    (hz : blockRestrict R n (fun _ _ ↦ () = ()) k z.1 ∈
      blockZ R n (fun _ _ ↦ () = ()) k) :
    salvettiCohomologyEquivBlockUnit R n k (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨blockRestrict R n (fun _ _ ↦ () = ()) k z.1, hz⟩ := by
  exact salvettiCohomologyBlockEquiv_mk R n {()} (fun _ _ ↦ ())
    (fun _ _ ↦ Finset.mem_singleton_self ()) (fun _ _ _ _ _ _ _ _ ↦ rfl) k z
    ⟨(), Finset.mem_singleton_self ()⟩

private noncomputable def blockCohomologyCast (R : Type u) [CommRing R] (n : ℕ)
    (P : ∀ j, SalvettiComp n j → Prop) [∀ j, DecidablePred (P j)] {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    blockCohomology R n P k₁ ≃ₗ[R] blockCohomology R n P k₂ :=
  h ▸ LinearEquiv.refl R _

private theorem blockAppendRestrict_one_cast_mk (R : Type u) [CommRing R] {n₁ n₂ : ℕ}
    (hn : n₂ = n₁ + 1)
    (P₁ : ∀ k, SalvettiComp n₁ k → Prop) [∀ k, DecidablePred (P₁ k)]
    (P₂ : ∀ k, SalvettiComp n₂ k → Prop) [∀ k, DecidablePred (P₂ k)]
    (hP₂_split : ∀ k (c : SalvettiComp n₂ (k + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (P₂ k (splitComp c t ht a ha1 ha2) ↔ P₂ (k + 1) c))
    (hP_app : ∀ k (c : SalvettiComp n₁ k),
      P₁ k c ↔ P₂ ((1 - 1) + k) ⟨c.1 ++ [1], by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact c.2.1 a h
        · simp_all,
        by simp [c.2.2.1, hn],
        by simp only [List.length_append, List.length_cons, List.length_nil]
           have := c.2.2.2; omega⟩)
    (hker :
      (∀ z : SalvettiCochain R n₂ 0,
        (∀ c, ¬ (P₂ 0 c ∧ c.1.getLast? ≠ some 1) → z c = 0) →
        salvettiDiff R n₂ 0 z = 0 → z = 0) ∧
      (∀ m (z : SalvettiCochain R n₂ (m + 1)),
        (∀ c, ¬ (P₂ (m + 1) c ∧ c.1.getLast? ≠ some 1) → z c = 0) →
        salvettiDiff R n₂ (m + 1) z = 0 →
        ∃ y : SalvettiCochain R n₂ m,
          (∀ c, ¬ (P₂ m c ∧ c.1.getLast? ≠ some 1) → y c = 0) ∧
            salvettiDiff R n₂ m y = z))
    {k k' : ℕ} (hk : k' = 0 + k)
    (z : SalvettiCochain R n₂ k')
    (hz2 : blockRestrict R n₂ P₂ k' z ∈ blockZ R n₂ P₂ k')
    (z1 : BlockCochain R n₁ P₁ k)
    (hz1 : z1 ∈ blockZ R n₁ P₁ k)
    (hagree : ∀ c : { c : SalvettiComp n₁ k // P₁ k c },
      z1 c = z ⟨c.1.1 ++ [1], by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact c.1.2.1 a h
        · simp_all,
        by simp [c.1.2.2.1, hn],
        by simp only [List.length_append, List.length_cons, List.length_nil]
           have := c.1.2.2.2; omega⟩) :
    blockAppendRestrictCohomology R (le_refl 1) hn P₁ P₂ hP₂_split (fun _ h1 h2 ↦ by omega)
        hP_app hker k
      (blockCohomologyCast R n₂ P₂ hk
        (Submodule.Quotient.mk ⟨blockRestrict R n₂ P₂ k' z, hz2⟩)) =
      Submodule.Quotient.mk ⟨z1, hz1⟩ := by
  subst hk
  have heq : z1 = fun c : { c : SalvettiComp n₁ k // P₁ k c } ↦
      blockRestrict R n₂ P₂ (0 + k) z ⟨⟨c.1.1 ++ [1], by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact c.1.2.1 a h
        · simp only [List.mem_singleton] at h; omega,
        by simp [c.1.2.2.1, hn],
        by simp only [List.length_append, List.length_cons, List.length_nil]
           have := c.1.2.2.2; omega⟩, (hP_app k c.1).mp c.2⟩ :=
    funext fun c ↦ by rw [blockRestrict_apply]; exact hagree c
  have hmk := blockAppendRestrictCohomology_mk R (le_refl 1) hn P₁ P₂ hP₂_split
    (fun _ h1 h2 ↦ by omega) hP_app hker k ⟨blockRestrict R n₂ P₂ (0 + k) z, hz2⟩ (heq ▸ hz1)
  refine hmk.trans ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext heq.symm)

/-- **Arnol'd / Fuks Even-Strand Repetition (Salvetti Complex)**: over every commutative ring `R`,
for every `m, k : ℕ`, the parabolic restriction map
`salvettiRestrictCohomology R (2 * m) k : H^k(Sal(2m + 1); R) → H^k(Sal(2m); R)` is bijective. -/
theorem bijective_salvettiRestrictCohomology_of_even (R : Type u) [CommRing R] (m k : ℕ) :
    Function.Bijective (salvettiRestrictCohomology R (2 * m) k) := by
  have hker := odd_lastIdx_exact R (2 * m + 1) (fun _ _ ↦ () = ())
    (fun _ c _ ↦ hasOddList_of_sum_odd (by rw [c.2.2.1]; omega))
    (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)
    (fun _ _ _ _ _ _ _ ↦ rfl)
  let eApp : blockCohomology R (2 * m + 1) (fun _ _ ↦ () = ()) (0 + k) ≃ₗ[R]
      blockCohomology R (2 * m) (fun _ _ ↦ () = ()) k :=
    blockAppendRestrictCohomology R (le_refl 1) rfl (fun _ _ ↦ () = ()) (fun _ _ ↦ () = ())
      (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl) (fun _ h1 h2 ↦ by omega) (fun _ _ ↦ Iff.rfl) hker k
  let eCast := blockCohomologyCast R (2 * m + 1) (fun _ _ ↦ () = ()) (Nat.zero_add k).symm
  let eTot := (salvettiCohomologyEquivBlockUnit R (2 * m + 1) k).trans
    (eCast.trans (eApp.trans (salvettiCohomologyEquivBlockUnit R (2 * m) k).symm))
  have heq : (salvettiRestrictCohomology R (2 * m) k : _ → _) = eTot := by
    funext x
    induction x using Submodule.Quotient.induction_on with | _ z =>
    apply (salvettiCohomologyEquivBlockUnit R (2 * m) k).injective
    simp only [eTot, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [salvettiRestrictCohomology_mk]
    have hz1 : blockRestrict R (2 * m) (fun _ _ ↦ () = ()) k
        (salvettiRestrict R (2 * m) k z.1) ∈ blockZ R (2 * m) (fun _ _ ↦ () = ()) k := by
      rw [LinearMap.mem_ker, blockDiff_comp_blockRestrict R _ _ (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)]
      have hc := LinearMap.congr_fun (salvettiRestrict_comp_salvettiDiff R (2 * m) k) z.1
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, LinearMap.mem_ker.mp z.2, map_zero, map_zero]
    rw [salvettiCohomologyEquivBlockUnit_mk R (2 * m) k _ hz1]
    have hz2 : blockRestrict R (2 * m + 1) (fun _ _ ↦ () = ()) k z.1 ∈
        blockZ R (2 * m + 1) (fun _ _ ↦ () = ()) k := by
      rw [LinearMap.mem_ker, blockDiff_comp_blockRestrict R _ _ (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl),
        LinearMap.mem_ker.mp z.2, map_zero]
    rw [salvettiCohomologyEquivBlockUnit_mk R (2 * m + 1) k z hz2]
    exact (blockAppendRestrict_one_cast_mk R rfl (fun _ _ ↦ () = ()) (fun _ _ ↦ () = ())
      (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) hker (Nat.zero_add k).symm z.1 hz2
      _ hz1 fun c ↦ by
        rw [blockRestrict_apply, salvettiRestrict_apply]
        exact congrArg z.1 (Subtype.ext (coe_appendOneComp c.1))).symm
  rw [heq]
  exact eTot.bijective

private noncomputable def salvettiCohomologyEvenSplit (R : Type u) [CommRing R] (m k : ℕ) :
    { e : salvettiCohomology R (2 * m + 2) k ≃ₗ[R]
        salvettiCohomology R (2 * m + 1) k ×
          blockCohomology R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = false) k //
      ∀ x, (e x).1 = salvettiRestrictCohomology R (2 * m + 1) k x } := by
  let s : Finset Bool := {true, false}
  have hcol_mem : ∀ j (c : SalvettiComp (2 * m + 2) j), hasOddList c.1 ∈ s := fun _ c ↦ by
    cases hasOddList c.1 <;> simp [s]
  have hcol_split : ∀ j (c : SalvettiComp (2 * m + 2) (j + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      hasOddList (splitComp c t ht a ha1 ha2).1 = hasOddList c.1 :=
    fun _ c t ht a _ ha2 hw ↦ by
      rw [coe_splitComp]
      exact hasOddList_splitList ht ha2 hw
  let eBlock := salvettiCohomologyBlockEquiv R (2 * m + 2) s (fun _ c ↦ hasOddList c.1)
    hcol_mem hcol_split k
  let eProd : (∀ b : s, blockCohomology R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = b.1) k) ≃ₗ[R]
      blockCohomology R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = true) k ×
        blockCohomology R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = false) k :=
    { toFun := fun f ↦ (f ⟨true, by simp [s]⟩, f ⟨false, by simp [s]⟩)
      invFun := fun p b ↦
        match b with
        | ⟨true, _⟩ => p.1
        | ⟨false, _⟩ => p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun ⟨b, hb⟩ ↦ by cases b <;> rfl
      right_inv := fun _ ↦ rfl }
  have hP2_split : ∀ j (c : SalvettiComp (2 * m + 2) (j + 1)) t ht a ha1 ha2,
      (salvettiWeight a (c.1[t] - a) : R) ≠ 0 →
      (hasOddList (splitComp c t ht a ha1 ha2).1 = true ↔ hasOddList c.1 = true) :=
    fun j c t ht a ha1 ha2 hw ↦ by rw [hcol_split j c t ht a ha1 ha2 hw]
  have hker := odd_lastIdx_exact R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = true)
    (fun _ _ h ↦ h) hP2_split
    (fun _ c t ht _ h1 h2 ↦ by
      rw [coe_mergeComp]
      have hlen : (mergeList c.1 t).length = c.1.length - 1 := mergeList_length ht
      have hge : t < (mergeList c.1 t).length := by omega
      refine hasOddList_eq_true_iff.mpr
        ⟨(mergeList c.1 t)[t]'hge, List.getElem_mem hge, ?_⟩
      rw [getElem_mergeList_eq ht, h1]
      simp only [beq_eq_false_iff_ne] at h2
      omega)
  have hP_app : ∀ j (c : SalvettiComp (2 * m + 1) j),
      (() = ()) ↔ hasOddList (c.1 ++ [1]) = true := fun _ _ ↦
    ⟨fun _ ↦ hasOddList_eq_true_iff.mpr ⟨1, by simp, by decide⟩, fun _ ↦ rfl⟩
  let eApp : blockCohomology R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = true) (0 + k) ≃ₗ[R]
      blockCohomology R (2 * m + 1) (fun _ _ ↦ () = ()) k :=
    blockAppendRestrictCohomology R (le_refl 1) (by omega)
      (fun _ _ ↦ () = ()) (fun _ c ↦ hasOddList c.1 = true)
      hP2_split (fun _ h1 h2 ↦ by omega) hP_app hker k
  let eCast := blockCohomologyCast R (2 * m + 2) (fun _ c ↦ hasOddList c.1 = true)
    (Nat.zero_add k).symm
  let eUnit := eCast.trans (eApp.trans (salvettiCohomologyEquivBlockUnit R (2 * m + 1) k).symm)
  let eFinal := eBlock.trans (eProd.trans (LinearEquiv.prodCongr eUnit (LinearEquiv.refl R _)))
  refine ⟨eFinal, fun x ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | _ z =>
  apply (salvettiCohomologyEquivBlockUnit R (2 * m + 1) k).injective
  simp only [eFinal, eUnit, eProd, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  rw [salvettiRestrictCohomology_mk]
  have hz1 : blockRestrict R (2 * m + 1) (fun _ _ ↦ () = ()) k
      (salvettiRestrict R (2 * m + 1) k z.1) ∈ blockZ R (2 * m + 1) (fun _ _ ↦ () = ()) k := by
    rw [LinearMap.mem_ker, blockDiff_comp_blockRestrict R _ _ (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)]
    have hc := LinearMap.congr_fun (salvettiRestrict_comp_salvettiDiff R (2 * m + 1) k) z.1
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, LinearMap.mem_ker.mp z.2, map_zero, map_zero]
  rw [salvettiCohomologyEquivBlockUnit_mk R (2 * m + 1) k _ hz1]
  rw [salvettiCohomologyBlockEquiv_mk]
  exact blockAppendRestrict_one_cast_mk R (by omega) (fun _ _ ↦ () = ())
    (fun _ c ↦ hasOddList c.1 = true) hP2_split hP_app hker (Nat.zero_add k).symm z.1 _ _ hz1
    fun c ↦ by
      rw [blockRestrict_apply, salvettiRestrict_apply]
      exact congrArg z.1 (Subtype.ext (coe_appendOneComp c.1))

/-- **Universal Surjectivity of Parabolic Restriction (Salvetti Complex)**: over every commutative
ring `R`, for all `n, k : ℕ`, `salvettiRestrictCohomology R n k` is surjective. -/
theorem surjective_salvettiRestrictCohomology (R : Type u) [CommRing R] (n k : ℕ) :
    Function.Surjective (salvettiRestrictCohomology R n k) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by omega
    rw [h2]
    exact (bijective_salvettiRestrictCohomology_of_even R m k).2
  · obtain ⟨e, he⟩ := salvettiCohomologyEvenSplit R m k
    intro y
    refine ⟨e.symm (y, 0), ?_⟩
    rw [← he, e.apply_symm_apply]

private theorem subsingleton_allEven_int_of_le (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : k ≤ m) :
    Subsingleton (blockCohomology ℤ (2 * m) (fun _ c ↦ hasOddList c.1 = false) k) := by
  let P : ∀ j, SalvettiComp (2 * m) j → Prop := fun _ c ↦ hasOddList c.1 = false
  have hlen_le : ∀ j (c : SalvettiComp (2 * m) j), P j c → c.1.length ≤ m := by
    intro j c hc
    have heven := hasOddList_eq_false_iff.mp hc
    have hge2 : ∀ a ∈ c.1, 2 ≤ a := fun a ha ↦ by
      have h1 := c.2.1 a ha; have h2 := heven a ha; omega
    have hsum : 2 * c.1.length ≤ c.1.sum := by
      have := List.sum_le_sum (l := c.1) (f := fun _ ↦ 2) (g := id) (fun a ha ↦ hge2 a ha)
      simpa [List.sum_const_nat, mul_comm] using this
    rw [c.2.2.1] at hsum; omega
  by_cases hlt : k < m
  · have hempty : IsEmpty { c : SalvettiComp (2 * m) k // P k c } :=
      ⟨fun ⟨c, hc⟩ ↦ by have := hlen_le k c hc; have := c.2.2.2; omega⟩
    have : Subsingleton (BlockCochain ℤ (2 * m) P k) := inferInstance
    have : Subsingleton (blockZ ℤ (2 * m) P k) := inferInstance
    exact Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
  · have hkeq : k = m := by omega
    subst k
    let c0 : SalvettiComp (2 * m) m :=
      ⟨List.replicate m 2,
        fun a ha ↦ by rw [List.mem_replicate] at ha; omega,
        by simp [mul_comm],
        by simp; omega⟩
    have hc0P : P m c0 := hasOddList_eq_false_iff.mpr fun a ha ↦ by
      rw [List.mem_replicate] at ha; omega
    have huniq : ∀ c : { c : SalvettiComp (2 * m) m // P m c }, c = ⟨c0, hc0P⟩ := by
      intro ⟨c, hc⟩
      apply Subtype.ext; apply Subtype.ext
      have hlen : c.1.length = m := by have := c.2.2.2; omega
      have heven := hasOddList_eq_false_iff.mp hc
      have hge2 : ∀ a ∈ c.1, 2 ≤ a := fun a ha ↦ by
        have h1 := c.2.1 a ha; have h2 := heven a ha; omega
      have hall2 : ∀ a ∈ c.1, a = 2 := by
        intro a ha
        by_contra hne
        have hgt : 3 ≤ a := by have := hge2 a ha; omega
        have hsum_gt : 2 * c.1.length < c.1.sum := by
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ha
          have h1 : 2 * l₁.length ≤ l₁.sum := by
            have := List.sum_le_sum (l := l₁) (f := fun _ ↦ 2) (g := id)
              (fun x hx ↦ hge2 x (by rw [hl]; simp [hx]))
            simpa [List.sum_const_nat, mul_comm] using this
          have h2 : 2 * l₂.length ≤ l₂.sum := by
            have := List.sum_le_sum (l := l₂) (f := fun _ ↦ 2) (g := id)
              (fun x hx ↦ hge2 x (by rw [hl]; simp [hx]))
            simpa [List.sum_const_nat, mul_comm] using this
          rw [hl, List.length_append, List.length_cons, List.sum_append, List.sum_cons]
          omega
        rw [hlen, c.2.2.1] at hsum_gt; omega
      exact List.eq_replicate_iff.mpr ⟨hlen, hall2⟩
    let c1 : SalvettiComp (2 * m) (m + 1) :=
      ⟨4 :: List.replicate (m - 2) 2,
        fun a ha ↦ by
          rcases List.mem_cons.mp ha with rfl | ha'
          · omega
          · rw [List.mem_replicate] at ha'; omega,
        by simp; omega,
        by simp; omega⟩
    have hc1P : P (m + 1) c1 := hasOddList_eq_false_iff.mpr fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha'
      · decide
      · rw [List.mem_replicate] at ha'; omega
    have hZ_sub : Subsingleton (blockZ ℤ (2 * m) P m) := by
      refine ⟨fun z₁ z₂ ↦ Subtype.ext (funext fun c ↦ ?_)⟩
      have hdiff := congrFun (LinearMap.mem_ker.mp (z₁ - z₂).2) ⟨c1, hc1P⟩
      have h0 : 0 < c1.1.length := by simp [c1]
      have h2lt : 2 < c1.1[0]'h0 := by simp [c1]
      have hsingle := salvettiDiff_eq_single_split ℤ (c := c1)
        (f := blockExtend ℤ (2 * m) P m (z₁ - z₂).1) 0 h0 2 (by omega) h2lt
        (by
          intro t ht a ha1 ha2 hne hw
          have hno := not_odd_and_odd_of_salvettiWeight_ne_zero hw
          rw [Nat.odd_iff, Nat.odd_iff] at hno
          cases t with
          | zero =>
            have hc10 : c1.1[0]'ht = 4 := rfl
            rw [hc10] at ha2 hno
            have ha_ne : a ≠ 2 := hne.resolve_left (not_not.mpr rfl)
            omega
          | succ t' =>
            have hc1t : c1.1[t' + 1]'ht = 2 := by
              change (List.replicate (m - 2) 2)[t']'_ = 2
              simp
            rw [hc1t] at ha2 hno
            omega)
      rw [blockDiff_apply] at hdiff
      rw [hsingle] at hdiff
      have hs_eq : splitComp c1 0 h0 2 (by omega) h2lt = c0 := by
        apply Subtype.ext
        rw [coe_splitComp]
        change splitList (4 :: List.replicate (m - 2) 2) 0 2 = List.replicate m 2
        have hlen_s : (splitList (4 :: List.replicate (m - 2) 2) 0 2).length = m := by
          have := length_splitList (l := 4 :: List.replicate (m - 2) 2) (t := 0) (a := 2) (by simp)
          simp at this ⊢; omega
        refine List.eq_replicate_iff.mpr ⟨hlen_s, fun x hx ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        cases i with
        | zero => exact getElem_splitList_eq (t := 0) (by simp)
        | succ i' =>
          cases i' with
          | zero =>
            rw [getElem_splitList_succ (t := 0) (by simp)]; rfl
          | succ i'' =>
            rw [getElem_splitList_gt (t := 0) (by simp) (by omega) hi]
            change (List.replicate (m - 2) 2)[i'']'_ = 2; simp
      have hw22 : salvettiWeight 2 (c1.1[0]'h0 - 2) = 2 := by
        change salvettiWeight 2 (4 - 2) = 2
        rw [salvettiWeight_def]; decide
      rw [hs_eq, hw22, blockExtend_apply_of_mem _ hc0P] at hdiff
      simp only [pow_zero, one_mul, Nat.cast_ofNat, Pi.zero_apply] at hdiff
      have hzero : (z₁ - z₂).1 ⟨c0, hc0P⟩ = 0 := by omega
      rw [huniq c]
      exact sub_eq_zero.mp hzero
    exact Submodule.Quotient.subsingleton_iff.mpr
      (eq_top_iff.mpr fun x _ ↦ by rw [hZ_sub.elim x 0]; exact Submodule.zero_mem _)

/-- **Arnol'd's Integral Homological Stability (Salvetti Complex)**: for every $i \ge 2$ and
$n \ge 2i - 2$, $H^i(C_{\mathrm{Sal}}^\bullet(n; \mathbb{Z})) \simeq_{\mathbb{Z}}
H^i(C_{\mathrm{Sal}}^\bullet(2i - 2; \mathbb{Z}))$. -/
theorem salvettiCohomology_int_stability {n i : ℕ} (hi : 2 ≤ i) (hn : 2 * i - 2 ≤ n) :
    Nonempty (salvettiCohomology ℤ n i ≃ₗ[ℤ] salvettiCohomology ℤ (2 * i - 2) i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ⟨LinearEquiv.refl ℤ _⟩
  | succ d ih =>
    obtain ⟨ePrev⟩ := ih (by omega)
    have hstep : Nonempty (salvettiCohomology ℤ (2 * i - 2 + d + 1) i ≃ₗ[ℤ]
        salvettiCohomology ℤ (2 * i - 2 + d) i) := by
      rcases Nat.even_or_odd (2 * i - 2 + d) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2 : 2 * i - 2 + d = 2 * m := by omega
        rw [h2]
        exact ⟨LinearEquiv.ofBijective _ (bijective_salvettiRestrictCohomology_of_even ℤ m i)⟩
      · have h2 : 2 * i - 2 + d = 2 * m + 1 := by omega
        have h2' : 2 * i - 2 + d + 1 = 2 * m + 2 := by omega
        rw [h2', h2]
        obtain ⟨e, _⟩ := salvettiCohomologyEvenSplit ℤ m i
        have hsub : Subsingleton (blockCohomology ℤ (2 * (m + 1))
            (fun _ c ↦ hasOddList c.1 = false) i) :=
          subsingleton_allEven_int_of_le (m + 1) (by omega) (by omega)
        have hmul : 2 * (m + 1) = 2 * m + 2 := by omega
        have hsub' : Subsingleton (blockCohomology ℤ (2 * m + 2)
            (fun _ c ↦ hasOddList c.1 = false) i) := hmul ▸ hsub
        let eProj : (salvettiCohomology ℤ (2 * m + 1) i ×
            blockCohomology ℤ (2 * m + 2) (fun _ c ↦ hasOddList c.1 = false) i) ≃ₗ[ℤ]
            salvettiCohomology ℤ (2 * m + 1) i :=
          { toFun := Prod.fst
            invFun := fun x ↦ (x, 0)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (hsub'.elim 0 y)
            right_inv := fun _ ↦ rfl }
        exact ⟨e.trans eProj⟩
    obtain ⟨eS⟩ := hstep
    exact ⟨eS.trans ePrev⟩

end OddPartSplitting

/-! ### 2. Rational Acyclicity and Arnol'd's Integral Finiteness Theorem -/

section RationalAndFiniteness

private theorem allEven_exact_rat (m : ℕ) (hm : 2 ≤ m) :
    (∀ z : SalvettiCochain ℚ (2 * m) 0,
      (∀ c, ¬ (hasOddList c.1 = false) → z c = 0) →
      salvettiDiff ℚ (2 * m) 0 z = 0 → z = 0) ∧
    (∀ k (z : SalvettiCochain ℚ (2 * m) (k + 1)),
      (∀ c, ¬ (hasOddList c.1 = false) → z c = 0) →
      salvettiDiff ℚ (2 * m) (k + 1) z = 0 →
      ∃ y : SalvettiCochain ℚ (2 * m) k,
        (∀ c, ¬ (hasOddList c.1 = false) → y c = 0) ∧
          salvettiDiff ℚ (2 * m) k y = z) := by
  let S : ∀ k, SalvettiComp (2 * m) k → Prop := fun _ c ↦ hasOddList c.1 = false
  let isTypeD : ∀ k, SalvettiComp (2 * m) k → Prop := fun _ c ↦ c.1.getD 0 0 = 2
  let level : ∀ k, SalvettiComp (2 * m) k → ℕ := fun _ c ↦
    if c.1.getD 0 0 = 2 then c.1.getD 0 0 + c.1.getD 1 0 else c.1.getD 0 0
  have hlen_pos : ∀ k (c : SalvettiComp (2 * m) k), 0 < c.1.length := by
    intro k c
    by_contra h0
    have hnil := List.eq_nil_of_length_eq_zero (by omega : c.1.length = 0)
    have hsum := c.2.2.1; rw [hnil, List.sum_nil] at hsum; omega
  have hD_len : ∀ k (c : SalvettiComp (2 * m) k), isTypeD k c → 1 < c.1.length := by
    intro k c hD
    have h0 := hlen_pos k c
    by_contra hle
    have hlen1 : c.1.length = 1 := by omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
    have hsum := c.2.2.1; rw [ha, List.sum_singleton] at hsum
    have hget : a = 2 := by simpa [isTypeD, ha] using hD
    omega
  have hU_gt2 : ∀ k (c : SalvettiComp (2 * m) k), S k c → ¬ isTypeD k c →
      2 < c.1[0]'(hlen_pos k c) := by
    intro k c hS hU
    have h0 := hlen_pos k c
    have hev := hasOddList_eq_false_iff.mp hS _ (List.getElem_mem h0)
    have hpos := c.2.1 _ (List.getElem_mem h0)
    have hne : c.1[0]'h0 ≠ 2 := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, h0] using hU
    omega
  let up (k : ℕ) (c : SalvettiComp (2 * m) k) (_ : S k c) (hD : isTypeD k c) :
      SalvettiComp (2 * m) (k + 1) :=
    mergeComp c 0 (hD_len k c hD)
  let down (k : ℕ) (c : SalvettiComp (2 * m) (k + 1)) (hS : S (k + 1) c)
      (hU : ¬ isTypeD (k + 1) c) : SalvettiComp (2 * m) k :=
    splitComp c 0 (hlen_pos (k + 1) c) 2 (by omega) (hU_gt2 (k + 1) c hS hU)
  have hup_val : ∀ k c hS hD, (up k c hS hD).1 = mergeList c.1 0 :=
    fun _ _ _ _ ↦ coe_mergeComp _ _ _
  have hdown_val : ∀ k c hS hU, (down k c hS hU).1 = splitList c.1 0 2 :=
    fun _ _ _ _ ↦ coe_splitComp _ _ _ _ _ _
  have hup_S : ∀ k c hS hD, S (k + 1) (up k c hS hD) := by
    intro k c hS hD
    dsimp only [S]; rw [hup_val k c hS hD]
    have h1 := hD_len k c hD
    have hlen : (mergeList c.1 0).length = c.1.length - 1 := mergeList_length h1
    refine hasOddList_eq_false_iff.mpr fun a ha ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    cases i with
    | zero =>
      rw [getElem_mergeList_eq h1]
      simp only [Nat.zero_add]
      have h0 := hasOddList_eq_false_iff.mp hS _ (List.getElem_mem (by omega : 0 < c.1.length))
      have h1' := hasOddList_eq_false_iff.mp hS _ (List.getElem_mem h1)
      omega
    | succ i' =>
      rw [getElem_mergeList_gt h1 (by omega) hi]
      exact hasOddList_eq_false_iff.mp hS _ (List.getElem_mem (by omega))
  have hup_notD : ∀ k c hS hD, ¬ isTypeD (k + 1) (up k c hS hD) := by
    intro k c hS hD hD'
    have h1 := hD_len k c hD
    have hlen : (mergeList c.1 0).length = c.1.length - 1 := mergeList_length h1
    dsimp only [isTypeD] at hD'
    rw [hup_val k c hS hD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 0 < (mergeList c.1 0).length),
      Option.getD_some, getElem_mergeList_eq h1] at hD'
    simp only [Nat.zero_add] at hD'
    have h0 : c.1[0]'(by omega) = 2 := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, (by omega : 0 < c.1.length)] using hD
    have hpos := c.2.1 _ (List.getElem_mem h1)
    omega
  have hdown_S : ∀ k c hS hU, S k (down k c hS hU) := by
    intro k c hS hU
    dsimp only [S]; rw [hdown_val k c hS hU]
    have h0 := hlen_pos (k + 1) c
    have hgt := hU_gt2 (k + 1) c hS hU
    have hlen : (splitList c.1 0 2).length = c.1.length + 1 := length_splitList h0
    refine hasOddList_eq_false_iff.mpr fun a ha ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    cases i with
    | zero => rw [getElem_splitList_eq h0]
    | succ i' =>
      cases i' with
      | zero =>
        rw [getElem_splitList_succ h0]
        have hev := hasOddList_eq_false_iff.mp hS _ (List.getElem_mem h0)
        omega
      | succ i'' =>
        rw [getElem_splitList_gt h0 (by omega) hi]
        exact hasOddList_eq_false_iff.mp hS _ (List.getElem_mem (by omega))
  have hdown_D : ∀ k c hS hU, isTypeD k (down k c hS hU) := by
    intro k c hS hU
    have h0 := hlen_pos (k + 1) c
    have hlen : (splitList c.1 0 2).length = c.1.length + 1 := length_splitList h0
    dsimp only [isTypeD]
    rw [hdown_val k c hS hU, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 0 < (splitList c.1 0 2).length),
      Option.getD_some, getElem_splitList_eq h0]
  have hdown_up : ∀ k c hS hD,
      down k (up k c hS hD) (hup_S k c hS hD) (hup_notD k c hS hD) = c := by
    intro k c hS hD
    apply Subtype.ext
    have h1 := hD_len k c hD
    have h0 : c.1[0]'(by omega) = 2 := by
      simpa [isTypeD, List.getD_eq_getElem?_getD, (by omega : 0 < c.1.length)] using hD
    rw [hdown_val k (up k c hS hD) (hup_S k c hS hD) (hup_notD k c hS hD),
      hup_val k c hS hD]
    have hsp := splitList_mergeList h1
    rwa [h0] at hsp
  have hup_down : ∀ k c hS hU,
      up k (down k c hS hU) (hdown_S k c hS hU) (hdown_D k c hS hU) = c := by
    intro k c hS hU
    apply Subtype.ext
    have h0 := hlen_pos (k + 1) c
    have hgt := hU_gt2 (k + 1) c hS hU
    rw [hup_val k (down k c hS hU) (hdown_S k c hS hU) (hdown_D k c hS hU),
      hdown_val k c hS hU]
    exact mergeList_splitList h0 (Nat.le_of_lt hgt)
  have hlevel_down : ∀ k c hS hU, level k (down k c hS hU) = level (k + 1) c := by
    intro k c hS hU
    have h0 := hlen_pos (k + 1) c
    have hgt := hU_gt2 (k + 1) c hS hU
    have hlen : (splitList c.1 0 2).length = c.1.length + 1 := length_splitList h0
    dsimp only [level]
    have hne : c.1.getD 0 0 ≠ 2 := hU
    have hget0 : c.1.getD 0 0 = c.1[0]'h0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    have hd0 : (down k c hS hU).1.getD 0 0 = 2 := hdown_D k c hS hU
    have hd1 : (down k c hS hU).1.getD 1 0 = c.1[0]'h0 - 2 := by
      rw [hdown_val k c hS hU, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 1 < (splitList c.1 0 2).length),
        Option.getD_some, getElem_splitList_succ h0]
    simp only [hd0, hne, ↓reduceIte]
    rw [hd1, hget0]
    omega
  have hsplit_level : ∀ k (c : SalvettiComp (2 * m) (k + 1)) (hS : S (k + 1) c)
      (t : ℕ) (ht : t < c.1.length) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t]),
      (salvettiWeight a (c.1[t] - a) : ℚ) ≠ 0 →
      let s := splitComp c t ht a ha1 ha2
      level k s ≤ level (k + 1) c ∧
      (¬ isTypeD (k + 1) c → (t ≠ 0 ∨ a ≠ 2) →
        level k s < level (k + 1) c ∨ (level k s = level (k + 1) c ∧ ¬ isTypeD k s)) := by
    intro k c hS t ht a ha1 ha2 hw s
    have hs_val : s.1 = splitList c.1 t a := coe_splitComp c t ht a ha1 ha2
    have hlen_s : (splitList c.1 t a).length = c.1.length + 1 := length_splitList ht
    have hs_S : hasOddList (splitList c.1 t a) = false := by
      rw [hasOddList_splitList ht ha2 hw]; exact hS
    have ha_ev : a % 2 = 0 := by
      have hmem : (splitList c.1 t a)[t]'(by omega) ∈ splitList c.1 t a :=
        List.getElem_mem (by omega)
      rw [getElem_splitList_eq ht] at hmem
      exact hasOddList_eq_false_iff.mp hs_S a hmem
    have hb_ev : (c.1[t] - a) % 2 = 0 := by
      have hmem : (splitList c.1 t a)[t + 1]'(by omega) ∈ splitList c.1 t a :=
        List.getElem_mem (by omega)
      rw [getElem_splitList_succ ht] at hmem
      exact hasOddList_eq_false_iff.mp hs_S (c.1[t] - a) hmem
    cases t with
    | zero =>
      have hc0_gt : 2 < c.1[0]'ht := by omega
      have hs0 : s.1.getD 0 0 = a := by
        rw [hs_val, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < (splitList c.1 0 a).length),
          Option.getD_some, getElem_splitList_eq ht]
      have hs1 : s.1.getD 1 0 = c.1[0]'ht - a := by
        rw [hs_val, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 1 < (splitList c.1 0 a).length),
          Option.getD_some, getElem_splitList_succ ht]
      have hc0 : c.1.getD 0 0 = c.1[0]'ht := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      have hc0_ne : c.1.getD 0 0 ≠ 2 := by rw [hc0]; omega
      by_cases ha2eq : a = 2
      · subst ha2eq
        have hlev : level k s = level (k + 1) c := by
          dsimp only [level]
          simp only [hs0, hc0_ne, ↓reduceIte]
          rw [hs1, hc0]
          omega
        exact ⟨le_of_eq hlev, fun _ hne ↦ (hne.resolve_left (not_not.mpr rfl) rfl).elim⟩
      · have hs0_ne : s.1.getD 0 0 ≠ 2 := by rw [hs0]; exact ha2eq
        have hlev_lt : level k s < level (k + 1) c := by
          dsimp only [level]
          simp only [hs0_ne, hc0_ne, ↓reduceIte]
          rw [hs0, hc0]
          exact ha2
        exact ⟨Nat.le_of_lt hlev_lt, fun _ _ ↦ Or.inl hlev_lt⟩
    | succ t' =>
      have h0 : 0 < c.1.length := by omega
      have hs0 : s.1.getD 0 0 = c.1.getD 0 0 := by
        rw [hs_val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < (splitList c.1 (t' + 1) a).length),
          List.getElem?_eq_getElem h0, Option.getD_some, Option.getD_some,
          getElem_splitList_lt (by omega) (by omega) h0]
      by_cases hcD : c.1.getD 0 0 = 2
      · have hs1_le : s.1.getD 1 0 ≤ c.1.getD 1 0 := by
          have h1c : 1 < c.1.length := by omega
          rw [hs_val, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 1 < (splitList c.1 (t' + 1) a).length),
            List.getElem?_eq_getElem h1c, Option.getD_some, Option.getD_some]
          cases t' with
          | zero => rw [getElem_splitList_eq ht]; exact Nat.le_of_lt ha2
          | succ t'' => rw [getElem_splitList_lt (by omega) (by omega) h1c]
        have hlev_le : level k s ≤ level (k + 1) c := by
          dsimp only [level]; simp only [hs0, hcD, ↓reduceIte]; omega
        exact ⟨hlev_le, fun hU _ ↦ (hU hcD).elim⟩
      · have hlev : level k s = level (k + 1) c := by
          dsimp only [level]; simp only [hs0, hcD, ↓reduceIte]
        exact ⟨le_of_eq hlev, fun _ _ ↦ Or.inr ⟨hlev, by dsimp only [isTypeD]; rwa [hs0]⟩⟩
  classical
  let unitCoeff (k : ℕ) (c : SalvettiComp (2 * m) k) : ℚˣ :=
    if h : S k c ∧ isTypeD k c then
      let h1 := hD_len k c h.2
      have hne : (salvettiWeight 2 (c.1[1]'h1) : ℚ) ≠ 0 := by
        have hev := hasOddList_eq_false_iff.mp h.1 _ (List.getElem_mem h1)
        have hno : ¬ (Odd 2 ∧ Odd (c.1[1]'h1)) := by
          rw [Nat.odd_iff, Nat.odd_iff]; omega
        have hw : salvettiWeight 2 (c.1[1]'h1) = (2 + c.1[1]'h1) / 2 := by
          rw [salvettiWeight_def]; simp [hno]
        rw [hw]
        exact Nat.cast_ne_zero.mpr (by omega)
      Units.mk0 (salvettiWeight 2 (c.1[1]'h1) : ℚ) hne
    else 1
  refine exact_of_matching ℚ (2 * m) (2 * m) S isTypeD level up down unitCoeff
    hup_S hup_notD hdown_S hdown_D hdown_up hup_down hlevel_down ?_ ?_ ?_ ?_ ?_
  · intro k c _
    have h0 := hlen_pos k c
    dsimp only [level]
    split_ifs with hD
    · have h1 := hD_len k c hD
      have hdrop : c.1 = c.1[0]'h0 :: c.1[1]'h1 :: c.1.drop 2 :=
        calc c.1 = c.1[0]'h0 :: c.1.drop 1 := by simpa using List.drop_eq_getElem_cons h0
          _ = c.1[0]'h0 :: c.1[1]'h1 :: c.1.drop 2 := by rw [List.drop_eq_getElem_cons h1]
      have htot := congrArg List.sum hdrop
      rw [c.2.2.1, List.sum_cons, List.sum_cons] at htot
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
        Option.getD_some, Option.getD_some]
      omega
    · have hle : c.1[0]'h0 ≤ c.1.sum := List.le_sum_of_mem (List.getElem_mem h0)
      rw [c.2.2.1] at hle
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
      exact hle
  · intro c hS
    exfalso
    have h0 := hlen_pos 0 c
    have hall1 := mem_salvettiComp_zero_eq_one c _ (List.getElem_mem h0)
    have hev := hasOddList_eq_false_iff.mp hS _ (List.getElem_mem h0)
    omega
  · intro k f hf c hnot
    refine salvettiDiff_eq_zero_of_splits_zero ℚ fun t ht a ha1 ha2 hw ↦ ?_
    refine hf _ fun hSs ↦ hnot ?_
    dsimp only [S] at hSs ⊢
    rwa [coe_splitComp, hasOddList_splitList ht ha2 hw] at hSs
  · intro k f L hfS hflow c hSc hlev
    refine salvettiDiff_eq_zero_of_splits_zero ℚ fun t ht a ha1 ha2 hw ↦ ?_
    by_cases hSs : S k (splitComp c t ht a ha1 ha2)
    · exact hflow _ hSs (lt_of_le_of_lt (hsplit_level k c hSc t ht a ha1 ha2 hw).1 hlev)
    · exact hfS _ hSs
  · intro k f L hfS hflow hfU c hSc hUc hlev
    have h0 := hlen_pos (k + 1) c
    have hgt := hU_gt2 (k + 1) c hSc hUc
    rw [salvettiDiff_eq_single_split ℚ 0 h0 2 (by omega) hgt]
    · have hSD : S k (down k c hSc hUc) ∧ isTypeD k (down k c hSc hUc) :=
        ⟨hdown_S k c hSc hUc, hdown_D k c hSc hUc⟩
      have hu_eq : ((unitCoeff k (down k c hSc hUc) : ℚˣ) : ℚ) =
          (salvettiWeight 2 ((down k c hSc hUc).1[1]'(hD_len k _ hSD.2)) : ℚ) := by
        dsimp only [unitCoeff]; simp only [hSD]; rfl
      have hlen_d : (splitList c.1 0 2).length = c.1.length + 1 := length_splitList h0
      have hget1 : (down k c hSc hUc).1[1]'(hD_len k _ hSD.2) = c.1[0]'h0 - 2 := by
        have h1 : (down k c hSc hUc).1[1]'(hD_len k _ hSD.2) =
            (splitList c.1 0 2)[1]'(by omega) := by
          simp only [hdown_val k c hSc hUc]
        rw [h1, getElem_splitList_succ h0]
      rw [pow_zero, one_mul, hu_eq, hget1]
    · intro t ht a ha1 ha2 hne hw
      by_cases hSs : S k (splitComp c t ht a ha1 ha2)
      · rcases (hsplit_level k c hSc t ht a ha1 ha2 hw).2 hUc hne with hlt' | ⟨heq', hU'⟩
        · exact hflow _ hSs (hlev ▸ hlt')
        · exact hfU _ hSs (heq'.trans hlev) hU'
      · exact hfS _ hSs

/-- **Rational Acyclicity of the Salvetti Complex in Degrees $k \ge 2$**: for every $n \in
\mathbb{N}$ and $k \ge 2$, $H^k(C_{\mathrm{Sal}}^\bullet(n; \mathbb{Q})) = 0$. -/
theorem subsingleton_salvettiCohomology_rat_of_two_le (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (salvettiCohomology ℚ n k) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  match n with
  | 0 =>
    have hempty : IsEmpty (SalvettiComp 0 k) := ⟨fun c ↦ by have := c.2.2.2; omega⟩
    have : Subsingleton (SalvettiCochain ℚ 0 k) := inferInstance
    have : Subsingleton (salvettiZ ℚ 0 k) := inferInstance
    exact Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
  | 1 => exact subsingleton_salvettiCohomology_of_le ℚ (le_refl 1) (by omega)
  | 2 => exact subsingleton_salvettiCohomology_of_le ℚ (by omega) hk
  | n' + 3 =>
    rcases Nat.even_or_odd (n' + 3) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2 : n' + 3 = 2 * (m - 1) + 2 := by omega
      have h2' : 2 * (m - 1) + 2 = 2 * m := by omega
      rw [h2]
      obtain ⟨e, _⟩ := salvettiCohomologyEvenSplit ℚ (m - 1) k
      have : Subsingleton (salvettiCohomology ℚ (2 * (m - 1) + 1) k) := ih _ (by omega)
      have hsub2 : Subsingleton
          (blockCohomology ℚ (2 * m) (fun _ c ↦ hasOddList c.1 = false) k) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact subsingleton_blockCohomology_of_exact ℚ (2 * m)
          (fun _ c ↦ hasOddList c.1 = false)
          (fun _ c t ht a _ ha2 hw ↦ by rw [coe_splitComp, hasOddList_splitList ht ha2 hw])
          (k' + 1) ((allEven_exact_rat m (by omega)).2 k')
      have : Subsingleton
          (blockCohomology ℚ (2 * (m - 1) + 2) (fun _ c ↦ hasOddList c.1 = false) k) := by
        rwa [h2']
      exact e.toEquiv.subsingleton
    · have h2 : n' + 3 = 2 * m + 1 := by omega
      rw [h2]
      have hbij := bijective_salvettiRestrictCohomology_of_even ℚ m k
      have : Subsingleton (salvettiCohomology ℚ (2 * m) k) := ih _ (by omega)
      exact (LinearEquiv.ofBijective _ hbij).toEquiv.subsingleton

private theorem salvettiDiff_map_int_rat (n k : ℕ) (f : SalvettiCochain ℤ n k)
    (c : SalvettiComp n (k + 1)) :
    (salvettiDiff ℤ n k f c : ℚ) = salvettiDiff ℚ n k (fun x ↦ (f x : ℚ)) c := by
  rw [salvettiDiff_apply_sum_range, salvettiDiff_apply_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  split_ifs with ht
  · push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  · simp

/-- **Arnol'd's Integral Cohomology Finiteness (Salvetti Complex)**: for every $n \in \mathbb{N}$
and $k \ge 2$, $H^k(C_{\mathrm{Sal}}^\bullet(n; \mathbb{Z}))$ is finite. -/
theorem finite_salvettiCohomology_int (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Finite (salvettiCohomology ℤ n k) := by
  have htors : ∀ x : salvettiCohomology ℤ n k, ∃ d : ℕ, 0 < d ∧ d • x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with | _ z =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    let zQ : SalvettiCochain ℚ n (m + 1) := fun c ↦ (z.1 c : ℚ)
    have hzQ : zQ ∈ salvettiZ ℚ n (m + 1) := by
      rw [LinearMap.mem_ker]
      funext c
      rw [← salvettiDiff_map_int_rat, congrFun (LinearMap.mem_ker.mp z.2) c]
      simp
    have hsubQ := subsingleton_salvettiCohomology_rat_of_two_le n hk
    have h0Q : (Submodule.Quotient.mk ⟨zQ, hzQ⟩ : salvettiCohomology ℚ n (m + 1)) = 0 :=
      hsubQ.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at h0Q
    simp only [Submodule.mem_comap, Submodule.coe_subtype, salvettiB_succ,
      LinearMap.mem_range] at h0Q
    obtain ⟨yQ, hyQ⟩ := h0Q
    let D : ℕ := ∏ c : SalvettiComp n m, (yQ c).den
    have hD_pos : 0 < D := Finset.prod_pos fun c _ ↦ (yQ c).den_pos
    let yZ : SalvettiCochain ℤ n m := fun c ↦
      (yQ c).num * ((D / (yQ c).den : ℕ) : ℤ)
    have hyZ_cast : ∀ c, (yZ c : ℚ) = (D : ℚ) * yQ c := by
      intro c
      have hdvd : (yQ c).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
      have hD_eq : (D : ℚ) = ((yQ c).den : ℚ) * ((D / (yQ c).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      dsimp only [yZ]
      push_cast
      calc ((yQ c).num : ℚ) * ((D / (yQ c).den : ℕ) : ℚ)
          = (yQ c * ((yQ c).den : ℚ)) * ((D / (yQ c).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((yQ c).den : ℚ) * ((D / (yQ c).den : ℕ) : ℚ)) * yQ c := by
            rw [mul_assoc, mul_comm (yQ c)]
        _ = (D : ℚ) * yQ c := by rw [← hD_eq]
    have hdyZ : salvettiDiff ℤ n m yZ = D • z.1 := by
      funext c
      apply Int.cast_injective (α := ℚ)
      rw [salvettiDiff_map_int_rat]
      have hfun : (fun x ↦ (yZ x : ℚ)) = (D : ℚ) • yQ := funext fun x ↦ hyZ_cast x
      rw [hfun, map_smul, hyQ, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, nsmul_eq_mul]
      simp [zQ]
    refine ⟨D, hD_pos, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, salvettiB_succ, LinearMap.mem_range]
    exact ⟨yZ, hdyZ⟩
  have : IsNoetherian ℤ (SalvettiCochain ℤ n k) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have : Module.Finite ℤ (salvettiZ ℤ n k) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite ℤ (salvettiCohomology ℤ n k) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := salvettiCohomology ℤ n k)
  choose d hd_pos hd_zero using fun g : s ↦ htors g.1
  let φ : (∀ g : s, Fin (d g)) → salvettiCohomology ℤ n k :=
    fun f ↦ ∑ g : s, (f g : ℕ) • g.1
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Submodule.span ℤ (s : Set (salvettiCohomology ℤ n k)) := by
      rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨a, _, rfl⟩ := hx
    let f : ∀ g : s, Fin (d g) := fun g ↦
      ⟨(a g.1 % (d g : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (d g : ℤ) := Int.natCast_pos.mpr (hd_pos g)
        have hnonneg : 0 ≤ a g.1 % (d g : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
        have hlt : a g.1 % (d g : ℤ) < (d g : ℤ) := Int.emod_lt_of_pos _ hpos
        omega⟩
    refine ⟨f, ?_⟩
    dsimp only [φ]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hpos : (0 : ℤ) < (d g : ℤ) := Int.natCast_pos.mpr (hd_pos g)
    have hnonneg : 0 ≤ a g.1 % (d g : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
    have hdiv := (Int.mul_ediv_add_emod (a g.1) (d g : ℤ)).symm
    have hrem : ((f g : ℕ) : ℤ) = a g.1 % (d g : ℤ) := by
      dsimp only [f]; exact Int.toNat_of_nonneg hnonneg
    have hdz : (d g : ℤ) • g.1 = 0 := by rw [natCast_zsmul]; exact hd_zero g
    rw [← natCast_zsmul, hrem]
    conv_rhs => rw [hdiv, add_zsmul, mul_comm (d g : ℤ), mul_zsmul, hdz, zsmul_zero, zero_add]
  exact Finite.of_surjective φ hsurj

end RationalAndFiniteness

end BraidGroup

end PaperLib
