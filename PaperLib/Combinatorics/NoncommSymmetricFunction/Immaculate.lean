module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic
public import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
public import PaperLib.LinearAlgebra.Matrix.NoncommDet
public import Mathlib.Data.List.Lex

/-!
# Immaculate Noncommutative Symmetric Functions and Skew Immaculate Functions

This module develops the noncommutative Bernstein creation operators, the immaculate functions
$\mathfrak{S}_\mu \in \mathrm{NSym}(R)$ (introduced by Berg–Bergeron–Saliola–Serrano–Zabrocki),
their noncommutative Jacobi–Trudi determinantal theorem, lexicographic unitriangularity in the
complete homogeneous basis, and skew immaculate functions $\mathfrak{S}_{\mu/\nu}$ together with
their column-straightening identities and forgetful projection to classical skew Schur polynomials.

## Main declarations

- **Perp operators $F_{1^i}^\perp$**:
  `NSym.perpElem`, `NSym.perpElem_zero`, `NSym.perpElem_one`, `NSym.perpElem_HGen_mul`,
  `NSym.perpElem_HBasis`, `NSym.perpElem_eq_zero_of_maxLength_lt`,
  `NSym.perpElem_ncDet_shiftCol`.
- **Noncommutative Bernstein creation operators $\mathbb{B}_m$**:
  `NSym.maxSupportLength`, `NSym.bernsteinOp`, `NSym.bernsteinOp_def`,
  `NSym.bernsteinOp_apply_eq_sum`, `NSym.bernsteinOp_one`,
  `NSym.bernsteinOp_ncDet_immaculateMatrix`.
- **Immaculate functions and noncommutative Jacobi–Trudi theorem**:
  `NSym.immaculateList`, `NSym.immaculate`, `NSym.immaculateComp`, `NSym.immaculateMatrix`,
  `NSym.immaculate_eq_ncDet_immaculateMatrix`, `NSym.immaculateComp_eq_ncDet`,
  `NSym.coeffH_immaculateComp_eq_zero_of_weight_ne`,
  `NSym.coeffH_immaculateComp_eq_zero_of_lt_lex`, `NSym.coeffH_immaculateComp_self`.
- **Skew immaculate functions, straightening, and forgetful projection**:
  `NSym.skewImmaculateMatrix`, `NSym.skewImmaculate`, `NSym.skewImmaculate_zero_right`,
  `NSym.map_skewImmaculate`, `NSym.skewImmaculate_add_const`, `NSym.skewImmaculate_perm_nu`,
  `NSym.skewImmaculate_straighten_swap`, `NSym.skewImmaculate_eq_zero_of_step_one`,
  `NSym.forgetToMvPoly_skewImmaculate_eq_skewSchurPoly`,
  `NSym.forgetToMvPoly_immaculate_eq_diagramSchurPoly`.
- **Concrete `[Nontrivial]` witnesses**:
  `NSym.immaculate_two_one`, `NSym.immaculate_fin_two_swap_ne`.
-/

@[expose] public section

namespace NSym

open Finset

/-! ### Perp Operators $F_{1^i}^\perp$ -/

section PerpOperators

variable {R : Type*} [CommRing R]

/-- Auxiliary basis action of $F_{1^i}^\perp$ on a strong composition $\alpha$: sums ordered
products over all ways of subtracting $1$ from $i$ distinct positions of $\alpha$. -/
noncomputable def perpElemBasis : ℕ → List ℕ+ → NSym R
  | 0, α => HBasis α
  | _ + 1, [] => 0
  | i + 1, a :: α =>
      HGen (a.val : ℤ) * perpElemBasis (i + 1) α +
        HGen ((a.val : ℤ) - 1) * perpElemBasis i α

private lemma perpElemBasis_eq_zero_of_length_lt :
    ∀ (i : ℕ) (α : List ℕ+), α.length < i → (perpElemBasis i α : NSym R) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | i + 1, a :: α, h => by
      simp [perpElemBasis, perpElemBasis_eq_zero_of_length_lt (i + 1) α (by simp at h; omega),
        perpElemBasis_eq_zero_of_length_lt i α (by simp at h; omega)]

private lemma perpElemBasis_append :
    ∀ (i : ℕ) (α β : List ℕ+),
      (perpElemBasis i (α ++ β) : NSym R) =
        ∑ j ∈ range (i + 1), perpElemBasis j α * perpElemBasis (i - j) β
  | 0, α, β => by simp [perpElemBasis]
  | i + 1, [], β => by
      rw [List.nil_append, Finset.sum_range_succ']
      simp only [perpElemBasis, Nat.sub_zero, HBasis_nil, one_mul, zero_mul, sum_const_zero,
        zero_add]
  | i + 1, a :: α, β => by
      rw [List.cons_append, perpElemBasis, perpElemBasis_append (i + 1) α β,
        perpElemBasis_append i α β, Finset.mul_sum, Finset.mul_sum]
      have hL : ∑ j ∈ range (i + 2),
          (HGen (a.val : ℤ) : NSym R) * (perpElemBasis j α * perpElemBasis (i + 1 - j) β) =
          HGen (a.val : ℤ) * (perpElemBasis 0 α * perpElemBasis (i + 1) β) +
            ∑ k ∈ range (i + 1),
              HGen (a.val : ℤ) * (perpElemBasis (k + 1) α * perpElemBasis (i - k) β) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [hL, add_assoc, ← Finset.sum_add_distrib]
      symm
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · rw [perpElemBasis, perpElemBasis, Nat.sub_zero, HGen_pnat, ← mul_assoc, ← HBasis_cons]
      · exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [perpElemBasis, Nat.succ_sub_succ_eq_sub, add_mul, mul_assoc]

/-- The $R$-linear operator $F_{1^i}^\perp : \mathrm{NSym}(R) \to_R \mathrm{NSym}(R)$, dual to
multiplication by the fundamental quasisymmetric function $F_{1^i}$ in $\mathrm{QSym}$. On the
complete homogeneous basis it satisfies the comultiplicative Leibniz rule
$$F_{1^i}^\perp(H_m \cdot f) = H_m \cdot F_{1^i}^\perp(f) + H_{m-1} \cdot F_{1^{i-1}}^\perp(f)$$
for all $i \ge 1$ and $m \in \mathbb{Z}$. -/
noncomputable def perpElem (i : ℕ) : NSym R →ₗ[R] NSym R :=
  (basisH R).constr R (perpElemBasis (R := R) i)

/-- Definitional expansion of `NSym.perpElem` on a basis element $H_\alpha$. -/
theorem perpElem_HBasis_def (i : ℕ) (α : List ℕ+) :
    perpElem i (HBasis α : NSym R) = perpElemBasis i α := by
  rw [← basisH_apply (R := R) α, perpElem, Module.Basis.constr_basis]

/-- For $i = 0$, $F_{1^0}^\perp$ is the identity operator on `NSym R`. -/
@[simp] theorem perpElem_zero : (perpElem 0 : NSym R →ₗ[R] NSym R) = LinearMap.id := by
  apply (basisH R).ext; intro α
  rw [basisH_apply, perpElem_HBasis_def, perpElemBasis, LinearMap.id_apply]

/-- Evaluation of $F_{1^i}^\perp$ on the identity $1 \in \mathrm{NSym}(R)$. -/
@[simp] theorem perpElem_one (i : ℕ) :
    perpElem i (1 : NSym R) = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp
  | succ i => rw [← HBasis_nil, perpElem_HBasis_def, perpElemBasis]; simp

/-- Multiplicative Leibniz rule for $F_{1^i}^\perp$ on `NSym R`:
$F_{1^i}^\perp(f g) = \sum_{j=0}^i F_{1^j}^\perp(f) \cdot F_{1^{i-j}}^\perp(g)$. -/
theorem perpElem_mul (i : ℕ) (f g : NSym R) :
    perpElem i (f * g) = ∑ j ∈ range (i + 1), perpElem j f * perpElem (i - j) g := by
  rw [eq_sum_coeffH_smul_HBasis f, eq_sum_coeffH_smul_HBasis g]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [HBasis_mul, perpElem_HBasis_def, perpElemBasis_append (R := R), Finset.smul_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [perpElem_HBasis_def, perpElem_HBasis_def]

/-- Action of $F_{1^i}^\perp$ on a single integer-indexed generator $H_m$:
$F_{1^0}^\perp(H_m) = H_m$, $F_{1^1}^\perp(H_m) = H_{m - 1}$, and $F_{1^i}^\perp(H_m) = 0$ for
$i \ge 2$. -/
theorem perpElem_HGen (i : ℕ) (m : ℤ) :
    perpElem i (HGen m : NSym R) =
      if i = 0 then HGen m else if i = 1 then HGen (m - 1) else 0 := by
  cases i with
  | zero => simp
  | succ i =>
      cases i with
      | zero =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]
          rcases lt_trichotomy m 0 with hm | rfl | hm
          · rw [HGen_of_neg hm, map_zero, HGen_of_neg (by omega)]
          · rw [HGen_zero, perpElem_one, HGen_of_neg (by omega)]; simp
          · rw [HGen_of_pos hm, perpElem_HBasis_def, perpElemBasis, perpElemBasis, perpElemBasis]
            simp only [HBasis_nil, mul_zero, mul_one, zero_add, Nat.toPNat, PNat.mk_coe,
              Int.toNat_of_nonneg hm.le]
      | succ i =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_right]
          rcases lt_trichotomy m 0 with hm | rfl | hm
          · rw [HGen_of_neg hm, map_zero]
          · rw [HGen_zero, perpElem_one]; simp
          · rw [HGen_of_pos hm, perpElem_HBasis_def, perpElemBasis, perpElemBasis, perpElemBasis,
              mul_zero, mul_zero, add_zero]

/-- Fundamental creation recursion for $F_{1^{i+1}}^\perp$ acting on $H_m \cdot f$:
$F_{1^{i+1}}^\perp(H_m f) = H_m F_{1^{i+1}}^\perp(f) + H_{m-1} F_{1^i}^\perp(f)$ for all
$m \in \mathbb{Z}$ and $f \in \mathrm{NSym}(R)$. -/
theorem perpElem_HGen_mul (i : ℕ) (m : ℤ) (f : NSym R) :
    perpElem (i + 1) (HGen m * f) =
      HGen m * perpElem (i + 1) f + HGen (m - 1) * perpElem i f := by
  rw [perpElem_mul, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, perpElem_zero, LinearMap.id_apply]
  have h1 : perpElem 1 (HGen m : NSym R) = HGen (m - 1) := by rw [perpElem_HGen]; simp
  have hshift : ∑ k ∈ range i,
      perpElem (k + 1 + 1) (HGen m : NSym R) * perpElem (i - (k + 1)) f = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [perpElem_HGen]; simp
  rw [hshift, zero_add, h1, add_comm]

/-- Helper splitting `powersetCard (i + 1)` of `Fin (k + 1)` into subsets excluding and including
`0`. -/
private lemma sum_powersetCard_succ_fin {M : Type*} [AddCommMonoid M] {k i : ℕ}
    (f : Finset (Fin (k + 1)) → M) :
    ∑ S ∈ (univ : Finset (Fin (k + 1))).powersetCard (i + 1), f S =
      (∑ T ∈ (univ : Finset (Fin k)).powersetCard (i + 1),
        f (T.map ⟨Fin.succ, Fin.succ_injective _⟩)) +
      (∑ T ∈ (univ : Finset (Fin k)).powersetCard i,
        f (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩))) := by
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let S0 := ((univ : Finset (Fin k)).powersetCard (i + 1)).image (fun T ↦ T.map emb)
  let S1 := ((univ : Finset (Fin k)).powersetCard i).image (fun T ↦ insert 0 (T.map emb))
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro A hA0 hA1
    rcases Finset.mem_image.mp hA0 with ⟨T, _, rfl⟩
    rcases Finset.mem_image.mp hA1 with ⟨U, _, hEq⟩
    rcases Finset.mem_map.mp (hEq ▸ Finset.mem_insert_self 0 _) with ⟨j, _, hj⟩
    exact Fin.succ_ne_zero j hj
  have hunion : S0 ∪ S1 = (univ : Finset (Fin (k + 1))).powersetCard (i + 1) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      S0, S1, Finset.mem_image]
    constructor
    · rintro (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
      · simp [hT]
      · rw [Finset.card_insert_of_notMem (by simp [emb])]; simp [hT]
    · intro hcard
      let T : Finset (Fin k) := univ.filter fun j ↦ j.succ ∈ A
      by_cases h0 : (0 : Fin (k + 1)) ∈ A
      · right
        have hA : insert 0 (T.map emb) = A := by
          ext x; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [T, emb]) x
        refine ⟨T, ?_, hA⟩
        have hc := congrArg Finset.card hA
        rw [Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map, hcard] at hc; omega
      · left
        have hA : T.map emb = A := by
          ext x; refine Fin.cases (by simp [h0, emb]) (fun j ↦ by simp [T, emb]) x
        refine ⟨T, ?_, hA⟩
        have hc := congrArg Finset.card hA
        rw [Finset.card_map, hcard] at hc; exact hc
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_image fun _ _ _ _ h ↦ Finset.map_injective emb h
  · refine Finset.sum_image fun T _ U _ h ↦ Finset.map_injective emb ?_
    ext x; by_cases hx0 : x = 0
    · subst hx0; simp [emb]
    · simpa [hx0] using Finset.ext_iff.mp h x

/-- Explicit subset-sum formula for $F_{1^i}^\perp$ acting on an ordered generator product
`HSeq v`. -/
theorem perpElem_HSeq {k : ℕ} (i : ℕ) (v : Fin k → ℤ) :
    perpElem i (HSeq v : NSym R) =
      ∑ S ∈ (univ : Finset (Fin k)).powersetCard i,
        HSeq (fun j : Fin k ↦ v j - if j ∈ S then 1 else 0) := by
  induction k generalizing i with
  | zero =>
      cases i with
      | zero => simp [Finset.powersetCard_zero]
      | succ i =>
          have hempty : (univ : Finset (Fin 0)).powersetCard (i + 1) = ∅ := by
            ext S; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
            intro _; rw [Finset.eq_empty_of_isEmpty S]; simp
          rw [hempty]; simp
  | succ k ih =>
      cases i with
      | zero =>
          simp only [perpElem_zero, LinearMap.id_apply, Finset.powersetCard_zero, sum_singleton,
            notMem_empty, ↓reduceIte, sub_zero]
      | succ i =>
          have hv : v = Fin.cons (v 0) (fun j : Fin k ↦ v j.succ) := by
            ext x; refine Fin.cases rfl (fun _ ↦ rfl) x
          conv_lhs => rw [hv, HSeq_cons]
          rw [perpElem_HGen_mul, ih (i + 1), ih i, Finset.mul_sum, Finset.mul_sum,
            sum_powersetCard_succ_fin]
          congr 1 <;> refine Finset.sum_congr rfl fun T _ ↦ ?_
          · have hseq : (fun j : Fin (k + 1) ↦
                v j - if j ∈ T.map ⟨Fin.succ, Fin.succ_injective _⟩ then 1 else 0) =
                Fin.cons (v 0) (fun j : Fin k ↦ v j.succ - if j ∈ T then 1 else 0) := by
              ext x; refine Fin.cases (by simp) (fun j ↦ by simp) x
            rw [hseq, HSeq_cons]
          · have hseq : (fun j : Fin (k + 1) ↦
                v j - if j ∈ insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩) then 1 else 0) =
                Fin.cons (v 0 - 1) (fun j : Fin k ↦ v j.succ - if j ∈ T then 1 else 0) := by
              ext x; refine Fin.cases (by simp) (fun j ↦ by simp) x
            rw [hseq, HSeq_cons]

/-- Explicit subset-sum formula for $F_{1^i}^\perp(H_\alpha)$: the sum over all $i$-element subsets
$S \subseteq \mathrm{Fin}(\alpha.\mathrm{length})$ of the ordered product obtained by decrementing
the entries of $\alpha$ at positions in $S$ by $1$. -/
theorem perpElem_HBasis (i : ℕ) (α : List ℕ+) :
    perpElem i (HBasis α : NSym R) =
      ∑ S ∈ (univ : Finset (Fin α.length)).powersetCard i,
        HSeq (fun k : Fin α.length ↦ (α.get k : ℤ) - if k ∈ S then 1 else 0) := by
  have hH : (HBasis α : NSym R) = HSeq (fun k : Fin α.length ↦ (α.get k : ℤ)) := by
    rw [HSeq_def, ← HList_map_pnat]
    exact congrArg HList (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
  rw [hH, perpElem_HSeq]

/-- Maximum length of a strong composition appearing in the $H$-basis support of
$f \in \mathrm{NSym}(R)$ (returning $0$ for $f = 0$). -/
noncomputable def maxSupportLength (f : NSym R) : ℕ :=
  (((basisH R).repr f).support).sup List.length

/-- Definitional expansion of `NSym.maxSupportLength`. -/
theorem maxSupportLength_def (f : NSym R) :
    maxSupportLength f = (((basisH R).repr f).support).sup List.length := rfl

@[simp] theorem maxSupportLength_zero : maxSupportLength (0 : NSym R) = 0 := by
  simp [maxSupportLength_def]

/-- Every composition in the $H$-basis support of $f$ has length at most `maxSupportLength f`. -/
theorem length_le_maxSupportLength {f : NSym R} {α : List ℕ+}
    (hα : coeffH α f ≠ 0) : α.length ≤ maxSupportLength f :=
  Finset.le_sup (f := List.length) (by rwa [Finsupp.mem_support_iff, basisH_repr_apply])

/-- The operator $F_{1^i}^\perp$ vanishes on $f$ whenever $i$ strictly exceeds
`maxSupportLength f`. -/
theorem perpElem_eq_zero_of_maxLength_lt {f : NSym R} {i : ℕ}
    (hi : maxSupportLength f < i) : perpElem i f = 0 := by
  rw [eq_sum_coeffH_smul_HBasis f, map_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [map_smul, perpElem_HBasis_def,
    perpElemBasis_eq_zero_of_length_lt i α
      (lt_of_le_of_lt (Finset.le_sup (f := List.length) hα) hi), smul_zero]

private lemma card_filter_lt_fin {n r : ℕ} (hr : r ≤ n) :
    (univ.filter fun j : Fin n ↦ (j : ℕ) < r).card = r := by
  have hbij : (univ.filter fun j : Fin n ↦ (j : ℕ) < r).card = (range r).card :=
    Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rwa [Finset.card_range] at hbij

/-- Any $r$-element subset $T \subseteq \mathrm{Fin}\,n$ distinct from $\{j : j < r\}$ contains
a positive index $j \in T$ whose predecessor $j - 1$ does not belong to $T$. -/
private lemma exists_gap_of_ne_initial {n r : ℕ} (hr : r ≤ n) {T : Finset (Fin n)}
    (hcard : T.card = r) (hne : T ≠ univ.filter fun j : Fin n ↦ (j : ℕ) < r) :
    ∃ j : Fin n, j ∈ T ∧ ∃ _hpos : 0 < (j : ℕ), (⟨(j : ℕ) - 1, by omega⟩ : Fin n) ∉ T := by
  let T₀ : Finset (Fin n) := univ.filter fun j : Fin n ↦ (j : ℕ) < r
  have hT₀_card : T₀.card = r := card_filter_lt_fin hr
  have hex : ∃ j : Fin n, j ∈ T ∧ ¬ ((j : ℕ) < r) := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_of_subset_of_card_le
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩)
      (by change T₀.card ≤ T.card; omega))
  by_contra hnogap; push Not at hnogap
  have hdown : ∀ (d k : ℕ) (h : k + d < n),
      (⟨k + d, h⟩ : Fin n) ∈ T → (⟨k, by omega⟩ : Fin n) ∈ T := by
    intro d; induction d with
    | zero => intro k h hk; simpa using hk
    | succ d ih =>
        intro k h hk
        have hstep : (⟨(k + (d + 1)) - 1, by omega⟩ : Fin n) ∈ T :=
          hnogap ⟨k + (d + 1), h⟩ hk (Nat.succ_pos _)
        exact ih k (by omega) (by convert hstep using 1; ext; simp)
  rcases hex with ⟨j, hjT, hjge⟩
  have hT₀sub : T₀ ⊆ T := by
    intro k hk
    have hkl : (k : ℕ) < r := (Finset.mem_filter.mp hk).2
    have hsum : (k : ℕ) + ((j : ℕ) - (k : ℕ)) < n := by omega
    exact hdown ((j : ℕ) - (k : ℕ)) (k : ℕ) hsum (by convert hjT using 1; ext; simp; omega)
  exact hne (Finset.eq_of_subset_of_card_le hT₀sub (by omega)).symm

/-- Key column-shift lemma for $F_{1^r}^\perp$ acting on a Jacobi–Trudi-type noncommutative
determinant `M i j = HGen (a i + j)`:
- if $r \le n$, then $F_{1^r}^\perp(\mathrm{ncDet}(M))$ equals the noncommutative determinant of the
  matrix obtained by decrementing the indices of the first $r$ columns ($j < r$) by $1$;
- if $n < r$, then $F_{1^r}^\perp(\mathrm{ncDet}(M)) = 0$. -/
theorem perpElem_ncDet_shiftCol {n : ℕ} (a : Fin n → ℤ) (r : ℕ) :
    perpElem r (Matrix.of fun i j : Fin n ↦ (HGen (a i + (j : ℕ)) : NSym R)).ncDet =
      if r ≤ n then
        (Matrix.of fun i j : Fin n ↦
          (HGen (a i + (j : ℕ) - if (j : ℕ) < r then 1 else 0) : NSym R)).ncDet
      else 0 := by
  rw [Matrix.ncDet_def, map_sum]
  have hterm (σ : Equiv.Perm (Fin n)) :
      perpElem r (Equiv.Perm.sign σ •
        (List.ofFn fun i : Fin n ↦ (HGen (a i + (σ i : ℕ)) : NSym R)).prod) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        Equiv.Perm.sign σ •
          (List.ofFn fun i : Fin n ↦
            (HGen (a i + (σ i : ℕ) - if σ i ∈ T then 1 else 0) : NSym R)).prod := by
    rw [Units.smul_def, map_zsmul]
    have hHSeq : (List.ofFn fun i : Fin n ↦ (HGen (a i + (σ i : ℕ)) : NSym R)).prod =
        HSeq (fun i : Fin n ↦ a i + (σ i : ℕ)) := by
      rw [HSeq_def, HList_def, List.map_ofFn]; rfl
    rw [hHSeq, perpElem_HSeq, Finset.smul_sum]
    refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding)
      (fun S hS ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hS).2⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h)
      (fun T hT ↦ ⟨T.map σ.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hT).2⟩,
        by ext x; simp⟩)
      (fun S _ ↦ by
        rw [Units.smul_def]; congr 1
        rw [HSeq_def, HList_def, List.map_ofFn]
        exact congrArg List.prod (congrArg List.ofFn (funext fun i : Fin n ↦ by simp)))
  simp_rw [Matrix.of_apply, hterm]; rw [Finset.sum_comm]
  have hncDet (T : Finset (Fin n)) :
      ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          (List.ofFn fun i : Fin n ↦
            (HGen (a i + (σ i : ℕ) - if σ i ∈ T then 1 else 0) : NSym R)).prod =
      (Matrix.of fun i j : Fin n ↦
        (HGen (a i + (j : ℕ) - if j ∈ T then 1 else 0) : NSym R)).ncDet := rfl
  simp_rw [hncDet]
  split_ifs with hr
  · let T₀ : Finset (Fin n) := univ.filter fun j : Fin n ↦ (j : ℕ) < r
    have hT₀_mem : T₀ ∈ (univ : Finset (Fin n)).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_filter_lt_fin hr⟩
    rw [Finset.sum_eq_single T₀]
    · congr 1; apply Matrix.ext; intro i j; simp [T₀]
    · intro T hT hne
      rcases exists_gap_of_ne_initial hr (Finset.mem_powersetCard.mp hT).2 hne with
        ⟨j, hjT, hpos, hjprev⟩
      let j' : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      refine Matrix.ncDet_eq_zero_of_col_eq _ (j₁ := j) (j₂ := j')
        (fun heq ↦ by have hv := congrArg Fin.val heq; dsimp [j'] at hv; omega) fun i ↦ ?_
      simp only [Matrix.of_apply, hjT, ↓reduceIte, show j' ∉ T from hjprev, sub_zero]
      exact congrArg (HGen (R := R)) (by dsimp [j']; omega)
    · exact fun hnot ↦ absurd hT₀_mem hnot
  · refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hle : T.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    have hcard := (Finset.mem_powersetCard.mp hT).2; omega

end PerpOperators

/-! ### Noncommutative Bernstein Creation Operators $\mathbb{B}_m$ -/

section BernsteinOperators

variable {R : Type*} [CommRing R]

private lemma sum_bernstein_eq_of_le (m : ℤ) (h : NSym R) {N : ℕ}
    (hN : maxSupportLength h ≤ N) :
    ∑ i ∈ range (maxSupportLength h + 1), (-1 : ℤ) ^ i • (HGen (m + i) * perpElem i h) =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i • (HGen (m + i) * perpElem i h) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [perpElem_eq_zero_of_maxLength_lt (by omega), mul_zero, smul_zero]

/-- The noncommutative Bernstein creation operator $\mathbb{B}_m : \mathrm{NSym}(R) \to_R
\mathrm{NSym}(R)$ for $m \in \mathbb{Z}$, defined by
$$\mathbb{B}_m(f) = \sum_{i \ge 0} (-1)^i H_{m + i} \cdot F_{1^i}^\perp(f),$$
truncated at `maxSupportLength f` where all higher $F_{1^i}^\perp(f)$ vanish. -/
noncomputable def bernsteinOp (m : ℤ) : NSym R →ₗ[R] NSym R where
  toFun f :=
    ∑ i ∈ range (maxSupportLength f + 1),
      (-1 : ℤ) ^ i • (HGen (m + i) * perpElem i f)
  map_add' f g := by
    let N := max (maxSupportLength f) (maxSupportLength g)
    have hfg : maxSupportLength (f + g) ≤ N := by
      rw [maxSupportLength_def, Finset.sup_le_iff]; intro α hα
      rw [Finsupp.mem_support_iff, basisH_repr_apply, map_add] at hα
      by_cases hf : coeffH α f ≠ 0
      · exact (length_le_maxSupportLength hf).trans (le_max_left _ _)
      · push Not at hf
        exact (length_le_maxSupportLength fun hg ↦ hα (by rw [hf, hg, add_zero])).trans
          (le_max_right _ _)
    rw [sum_bernstein_eq_of_le m (f + g) hfg, sum_bernstein_eq_of_le m f (le_max_left _ _),
      sum_bernstein_eq_of_le m g (le_max_right _ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, mul_add, smul_add]
  map_smul' r f := by
    have hrf : maxSupportLength (r • f) ≤ maxSupportLength f := by
      rw [maxSupportLength_def, Finset.sup_le_iff]; intro α hα
      rw [Finsupp.mem_support_iff, basisH_repr_apply, map_smul] at hα
      exact length_le_maxSupportLength fun hf ↦ hα (by rw [hf, smul_zero])
    rw [sum_bernstein_eq_of_le m (r • f) hrf, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, mul_smul_comm, smul_comm]

/-- Definitional expansion of `NSym.bernsteinOp`. -/
theorem bernsteinOp_def (m : ℤ) (f : NSym R) :
    bernsteinOp m f =
      ∑ i ∈ range (maxSupportLength f + 1),
        (-1 : ℤ) ^ i • (HGen (m + i) * perpElem i f) := rfl

/-- Evaluating `bernsteinOp m f` with any upper summation bound `N ≥ maxSupportLength f`. -/
theorem bernsteinOp_apply_eq_sum (m : ℤ) {f : NSym R} {N : ℕ}
    (hN : maxSupportLength f ≤ N) :
    bernsteinOp m f =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i • (HGen (m + i) * perpElem i f) :=
  sum_bernstein_eq_of_le m f hN

/-- Evaluating `bernsteinOp m f` with any upper bound `N` above which all $F_{1^i}^\perp(f)$
vanish. -/
theorem bernsteinOp_apply_eq_sum_of_vanish (m : ℤ) {f : NSym R} {N : ℕ}
    (hvan : ∀ i, N < i → perpElem i f = 0) :
    bernsteinOp m f =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i • (HGen (m + i) * perpElem i f) := by
  rw [bernsteinOp_apply_eq_sum m (le_max_right N _)]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [hvan i (by omega), mul_zero, smul_zero]

/-- Applying $\mathbb{B}_m$ to $1 \in \mathrm{NSym}(R)$ produces $H_m$. -/
@[simp] theorem bernsteinOp_one (m : ℤ) :
    bernsteinOp m (1 : NSym R) = HGen m := by
  rw [bernsteinOp_apply_eq_sum_of_vanish m (N := 0) (fun i hi ↦ by
    rw [perpElem_one, ite_eq_right (Nat.ne_of_gt hi)])]
  simp

end BernsteinOperators

/-! ### Immaculate Functions and the Noncommutative Jacobi–Trudi Theorem -/

section ImmaculateFunctions

variable {R : Type*} [CommRing R]

/-- The immaculate noncommutative symmetric function $\mathfrak{S}_l = \mathbb{B}_{l_1} \cdots
\mathbb{B}_{l_k}(1) \in \mathrm{NSym}(R)$ indexed by an integer list `l : List ℤ`. -/
noncomputable def immaculateList : List ℤ → NSym R
  | [] => 1
  | m :: ms => bernsteinOp m (immaculateList ms)

@[simp] theorem immaculateList_nil : (immaculateList ([] : List ℤ) : NSym R) = 1 := rfl

@[simp] theorem immaculateList_cons (m : ℤ) (ms : List ℤ) :
    (immaculateList (m :: ms) : NSym R) = bernsteinOp m (immaculateList ms) := rfl

theorem immaculateList_singleton (m : ℤ) :
    (immaculateList [m] : NSym R) = HGen m := by simp

/-- The immaculate noncommutative symmetric function $\mathfrak{S}_\mu \in \mathrm{NSym}(R)$
indexed by a finite integer sequence $\mu : \mathrm{Fin}\,k \to \mathbb{Z}$. -/
noncomputable def immaculate {k : ℕ} (μ : Fin k → ℤ) : NSym R :=
  immaculateList (List.ofFn μ)

/-- Definitional expansion of `NSym.immaculate`. -/
theorem immaculate_def {k : ℕ} (μ : Fin k → ℤ) :
    (immaculate μ : NSym R) = immaculateList (List.ofFn μ) := rfl

@[simp] theorem immaculate_zero (μ : Fin 0 → ℤ) : (immaculate μ : NSym R) = 1 := rfl

@[simp] theorem immaculate_cons {k : ℕ} (m : ℤ) (μ : Fin k → ℤ) :
    (immaculate (Fin.cons m μ) : NSym R) = bernsteinOp m (immaculate μ) := by
  rw [immaculate_def, List.ofFn_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rfl

/-- The immaculate noncommutative symmetric function $\mathfrak{S}_\alpha \in \mathrm{NSym}(R)$
indexed by a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
noncomputable def immaculateComp (α : List ℕ+) : NSym R :=
  immaculateList (α.map fun a ↦ (a.val : ℤ))

/-- Definitional expansion of `NSym.immaculateComp`. -/
theorem immaculateComp_def (α : List ℕ+) :
    (immaculateComp α : NSym R) = immaculateList (α.map fun a ↦ (a.val : ℤ)) := rfl

@[simp] theorem immaculateComp_nil : (immaculateComp ([] : List ℕ+) : NSym R) = 1 := rfl

@[simp] theorem immaculateComp_cons (a : ℕ+) (α : List ℕ+) :
    (immaculateComp (a :: α) : NSym R) = bernsteinOp (a.val : ℤ) (immaculateComp α) := rfl

/-- The $k \times k$ noncommutative Jacobi–Trudi matrix for an integer sequence
$\mu : \mathrm{Fin}\,k \to \mathbb{Z}$, with entries $(M_\mu)_{i,j} = H_{\mu_i - i + j}$. -/
noncomputable def immaculateMatrix {k : ℕ} (μ : Fin k → ℤ) :
    Matrix (Fin k) (Fin k) (NSym R) :=
  Matrix.of fun i j ↦ HGen (μ i - (i : ℕ) + (j : ℕ))

/-- Definitional expansion of `NSym.immaculateMatrix`. -/
theorem immaculateMatrix_apply {k : ℕ} (μ : Fin k → ℤ) (i j : Fin k) :
    (immaculateMatrix μ : Matrix (Fin k) (Fin k) (NSym R)) i j =
      HGen (μ i - (i : ℕ) + (j : ℕ)) := rfl

/-- Applying the noncommutative Bernstein creation operator $\mathbb{B}_m$ to the Jacobi–Trudi
determinant of $\mu$ prepends a row with parameter $m$:
$$\mathbb{B}_m(\mathrm{ncDet}(M_\mu)) = \mathrm{ncDet}(M_{m :: \mu}).$$ -/
theorem bernsteinOp_ncDet_immaculateMatrix {k : ℕ} (m : ℤ) (μ : Fin k → ℤ) :
    bernsteinOp m (immaculateMatrix μ : Matrix (Fin k) (Fin k) (NSym R)).ncDet =
      (immaculateMatrix (Fin.cons m μ)).ncDet := by
  have hvan : ∀ i, k < i →
      perpElem i (immaculateMatrix μ : Matrix (Fin k) (Fin k) (NSym R)).ncDet = 0 := by
    intro i hi
    have hshift := perpElem_ncDet_shiftCol (R := R) (fun r : Fin k ↦ μ r - (r : ℕ)) i
    rwa [ite_eq_right (not_le.mpr hi)] at hshift
  rw [bernsteinOp_apply_eq_sum_of_vanish m hvan, Matrix.ncDet_succ_row_zero,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htop : (immaculateMatrix (Fin.cons m μ) : Matrix (Fin (k + 1)) (Fin (k + 1)) (NSym R)) 0 j =
      HGen (m + (j : ℕ)) := by simp [immaculateMatrix_apply]
  have hperp : perpElem (j : ℕ) (immaculateMatrix μ : Matrix (Fin k) (Fin k) (NSym R)).ncDet =
      (Matrix.of fun r c : Fin k ↦
        (HGen (μ r - (r : ℕ) + (c : ℕ) - if (c : ℕ) < (j : ℕ) then 1 else 0) : NSym R)).ncDet := by
    have hshift := perpElem_ncDet_shiftCol (R := R) (fun r : Fin k ↦ μ r - (r : ℕ)) (j : ℕ)
    rwa [ite_eq_left (Nat.le_of_lt_succ j.isLt)] at hshift
  rw [htop, hperp]; congr 2; congr 1
  apply Matrix.ext; intro r c
  simp only [Matrix.submatrix_apply, immaculateMatrix_apply, Matrix.of_apply, Fin.cons_succ,
    Fin.val_succ]
  by_cases hcj : (c : ℕ) < (j : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt j c hcj, Fin.val_castSucc, ite_eq_left hcj]
    exact congrArg (HGen (R := R)) (by push_cast; ring)
  · rw [Fin.succAbove_of_le_castSucc j c (Nat.le_of_not_lt hcj), Fin.val_succ, ite_eq_right hcj]
    exact congrArg (HGen (R := R)) (by push_cast; ring)

/-- **Noncommutative Jacobi–Trudi Theorem** (Berg–Bergeron–Saliola–Serrano–Zabrocki): for every
integer sequence $\mu : \mathrm{Fin}\,k \to \mathbb{Z}$, the immaculate function
$\mathfrak{S}_\mu = \mathbb{B}_{\mu_0} \cdots \mathbb{B}_{\mu_{k-1}}(1)$ equals the row-ordered
noncommutative determinant of $(H_{\mu_i - i + j})_{0 \le i, j < k}$. -/
theorem immaculate_eq_ncDet_immaculateMatrix {k : ℕ} (μ : Fin k → ℤ) :
    (immaculate μ : NSym R) = (immaculateMatrix μ).ncDet := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hμ : μ = Fin.cons (μ 0) (fun i : Fin k ↦ μ i.succ) := by
        ext x; refine Fin.cases rfl (fun _ ↦ rfl) x
      conv_lhs => rw [hμ, immaculate_cons, ih]
      conv_rhs => rw [hμ]
      exact bernsteinOp_ncDet_immaculateMatrix (μ 0) (fun i : Fin k ↦ μ i.succ)

/-- **Noncommutative Jacobi–Trudi Theorem for strong compositions**: for every strong composition
$\alpha \in \mathrm{List}\,\mathbb{N}_+$, $\mathfrak{S}_\alpha$ equals the row-ordered
noncommutative determinant of $(H_{\alpha_i - i + j})$. -/
theorem immaculateComp_eq_ncDet (α : List ℕ+) :
    (immaculateComp α : NSym R) =
      (immaculateMatrix (fun i : Fin α.length ↦ ((α.get i : ℕ+) : ℤ))).ncDet := by
  rw [← immaculate_eq_ncDet_immaculateMatrix, immaculateComp_def, immaculate_def]
  exact congrArg immaculateList (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)

private lemma coeffH_immaculateComp_perm_term (α β : List ℕ+) (σ : Equiv.Perm (Fin α.length)) :
    coeffH β (Equiv.Perm.sign σ • (List.ofFn fun i : Fin α.length ↦
      (immaculateMatrix (fun r : Fin α.length ↦ ((α.get r : ℕ+) : ℤ)) :
        Matrix (Fin α.length) (Fin α.length) (NSym R)) i (σ i)).prod) =
    (Equiv.Perm.sign σ : ℤ) •
      if (∀ i : Fin α.length, 0 ≤ ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (σ i : ℕ)) ∧
          flattenIntSeq (fun i : Fin α.length ↦
            ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (σ i : ℕ)) = β
      then (1 : R) else 0 := by
  rw [Units.smul_def, map_zsmul]
  have hHSeq : (List.ofFn fun i : Fin α.length ↦
      (immaculateMatrix (fun r : Fin α.length ↦ ((α.get r : ℕ+) : ℤ)) :
        Matrix (Fin α.length) (Fin α.length) (NSym R)) i (σ i)).prod =
      HSeq (fun i : Fin α.length ↦ ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (σ i : ℕ)) := by
    rw [HSeq_def, HList_def, List.map_ofFn]; rfl
  rw [hHSeq, coeffH_HSeq]

/-- Weight-homogeneity of the immaculate functions: if a strong composition $\beta$ appears with
nonzero coefficient in $\mathfrak{S}_\alpha$, then $|\beta| = |\alpha|$. -/
theorem coeffH_immaculateComp_eq_zero_of_weight_ne {α β : List ℕ+}
    (hne : compWeight β ≠ compWeight α) :
    coeffH β (immaculateComp α : NSym R) = 0 := by
  rw [immaculateComp_eq_ncDet, Matrix.ncDet_def, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [coeffH_immaculateComp_perm_term]
  split_ifs with h
  · exfalso; rcases h with ⟨hnonneg, hflat⟩
    have hw : (compWeight β : ℤ) =
        ∑ i : Fin α.length, (((α.get i : ℕ+) : ℤ) - (i : ℕ) + (σ i : ℕ)) := by
      rw [← hflat, compWeight_flattenIntSeq hnonneg]
    have hperm : ∑ i : Fin α.length, ((σ i : ℕ) : ℤ) = ∑ i : Fin α.length, ((i : ℕ) : ℤ) :=
      Equiv.sum_comp σ (fun i : Fin α.length ↦ ((i : ℕ) : ℤ))
    have hsum_α : ∑ i : Fin α.length, (((α.get i : ℕ+) : ℤ)) = (compWeight α : ℤ) := by
      rw [compWeight_def, Nat.cast_list_sum, List.map_map, ← List.sum_ofFn]
      exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm, hsum_α, sub_add_cancel] at hw
    exact hne (Int.ofNat.inj hw)
  · rw [smul_zero]

private lemma lex_lt_flattenIntSeq_of_first_gt {k : ℕ} (a : Fin k → ℕ+) (v : Fin k → ℤ)
    (hv : ∀ i, 0 ≤ v i) (i₀ : Fin k) (hpref : ∀ j < i₀, v j = (a j : ℤ))
    (hgt : (a i₀ : ℤ) < v i₀) :
    List.Lex (· < ·) (List.ofFn a) (flattenIntSeq v) := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
      refine Fin.cases ?_ (fun i' ↦ ?_) i₀ hpref hgt
      · intro _ hgt0
        have hpos : 0 < v 0 := lt_trans (Int.natCast_pos.mpr (a 0).pos) hgt0
        have hv0 : v = Fin.cons (v 0) (fun j : Fin k ↦ v j.succ) := by
          ext x; refine Fin.cases rfl (fun _ ↦ rfl) x
        rw [hv0, flattenIntSeq_cons_pos hpos, List.ofFn_succ]
        refine List.Lex.rel ?_
        change (a 0).val < (Nat.toPNat (v 0).toNat (by omega)).val
        simp only [Nat.toPNat, PNat.mk_coe]; omega
      · intro hpref' hgt'
        have heq0 : v 0 = (a 0 : ℤ) := hpref' 0 (Fin.succ_pos i')
        have hpos0 : 0 < v 0 := by rw [heq0]; exact Int.natCast_pos.mpr (a 0).pos
        have hv0 : v = Fin.cons (v 0) (fun j : Fin k ↦ v j.succ) := by
          ext x; refine Fin.cases rfl (fun _ ↦ rfl) x
        rw [hv0, flattenIntSeq_cons_pos hpos0, List.ofFn_succ]
        rw [show Nat.toPNat (v 0).toNat (by omega) = a 0 from
          PNat.eq (by simp only [Nat.toPNat, PNat.mk_coe]; omega)]
        exact List.Lex.cons (ih (fun j ↦ a j.succ) (fun j ↦ v j.succ) (fun j ↦ hv j.succ) i'
          (fun j hj ↦ hpref' j.succ (Fin.succ_lt_succ_iff.mpr hj)) hgt')

private lemma exists_first_moved_lt {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1) :
    ∃ i₀ : Fin k, (∀ j < i₀, σ j = j) ∧ i₀ < σ i₀ := by
  have hne : (univ.filter fun i : Fin k ↦ σ i ≠ i).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hσ; apply Equiv.ext; intro i; by_contra hi
    have hmem : i ∈ univ.filter fun j : Fin k ↦ σ j ≠ j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
    rw [hempty] at hmem; exact Finset.notMem_empty i hmem
  let i₀ := (univ.filter fun i : Fin k ↦ σ i ≠ i).min' hne
  have hne₀ : σ i₀ ≠ i₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hpref : ∀ j < i₀, σ j = j := fun j hj ↦ by
    by_contra hne_j
    exact not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
  have hlt : i₀ < σ i₀ := by
    rcases lt_trichotomy (σ i₀) i₀ with hsmall | heq | hbig
    · exact absurd (σ.injective (hpref (σ i₀) hsmall)) hne₀
    · exact absurd heq hne₀
    · exact hbig
  exact ⟨i₀, hpref, hlt⟩

private lemma lex_lt_of_perm_ne_one {α : List ℕ+} {σ : Equiv.Perm (Fin α.length)} (hσ : σ ≠ 1)
    (hnonneg : ∀ i : Fin α.length, 0 ≤ ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (σ i : ℕ)) :
    List.Lex (· < ·) α
      (flattenIntSeq fun i : Fin α.length ↦ ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (σ i : ℕ)) := by
  obtain ⟨i₀, hpref, hlt⟩ := exists_first_moved_lt hσ
  have h1 := lex_lt_flattenIntSeq_of_first_gt α.get _ hnonneg i₀
    (fun j hj ↦ by simp [hpref j hj])
    (by have hlt' : (i₀ : ℕ) < (σ i₀ : ℕ) := hlt; omega)
  rwa [List.ofFn_get] at h1

private lemma flattenIntSeq_id_comp (α : List ℕ+) :
    flattenIntSeq (fun i : Fin α.length ↦
      ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (((1 : Equiv.Perm (Fin α.length)) i : ℕ) : ℤ)) = α := by
  have hfun : (fun i : Fin α.length ↦
      ((α.get i : ℕ+) : ℤ) - (i : ℕ) + (((1 : Equiv.Perm (Fin α.length)) i : ℕ) : ℤ)) =
      fun i : Fin α.length ↦ ((α.get i : ℕ+) : ℤ) := by ext i; simp
  rw [hfun, flattenIntSeq_def,
    show List.ofFn (fun i : Fin α.length ↦ ((α.get i : ℕ+) : ℤ)) =
      α.map fun x ↦ (x.val : ℤ) from List.ext_getElem (by simp) fun _ _ _ ↦ by simp,
    flattenIntList_map_pnat]

/-- **Lexicographic upper-triangularity of immaculate functions**: every strong composition $\beta$
with $\beta <_{\mathrm{lex}} \alpha$ has coefficient $0$ in $\mathfrak{S}_\alpha$. -/
theorem coeffH_immaculateComp_eq_zero_of_lt_lex {α β : List ℕ+}
    (hβ : List.Lex (· < ·) β α) :
    coeffH β (immaculateComp α : NSym R) = 0 := by
  rw [immaculateComp_eq_ncDet, Matrix.ncDet_def, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [coeffH_immaculateComp_perm_term]
  split_ifs with h
  · exfalso; rcases h with ⟨hnonneg, hflat⟩
    by_cases hσ : σ = 1
    · subst hσ; rw [flattenIntSeq_id_comp] at hflat; subst hflat; exact asymm hβ hβ
    · have hlex := lex_lt_of_perm_ne_one hσ hnonneg
      rw [hflat] at hlex; exact asymm hβ hlex
  · rw [smul_zero]

/-- **Unitriangularity diagonal coefficient**: the coefficient of $H_\alpha$ in the immaculate
function $\mathfrak{S}_\alpha$ is identically $1$. -/
@[simp] theorem coeffH_immaculateComp_self (α : List ℕ+) :
    coeffH α (immaculateComp α : NSym R) = 1 := by
  rw [immaculateComp_eq_ncDet, Matrix.ncDet_def, map_sum,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin α.length))]
  · rw [coeffH_immaculateComp_perm_term, map_one, Units.val_one, one_smul]
    exact ite_eq_left ⟨fun i ↦ by simp, flattenIntSeq_id_comp α⟩
  · intro σ _ hσ
    rw [coeffH_immaculateComp_perm_term]
    split_ifs with h
    · exfalso; have hlex := lex_lt_of_perm_ne_one hσ h.1; rw [h.2] at hlex; exact asymm hlex hlex
    · rw [smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end ImmaculateFunctions

/-! ### Skew Immaculate Functions, Straightening, and Forgetful Projection -/

section SkewImmaculate

variable {R : Type*} [CommRing R]

/-- The $k \times k$ skew Jacobi–Trudi matrix $M_{\mu/\nu}$ over `NSym R` with entries
$(M_{\mu/\nu})_{i,j} = H_{(\mu_i - i) - (\nu_j - j)}$ for integer sequences
$\mu, \nu : \mathrm{Fin}\,k \to \mathbb{Z}$. -/
noncomputable def skewImmaculateMatrix {k : ℕ} (μ ν : Fin k → ℤ) :
    Matrix (Fin k) (Fin k) (NSym R) :=
  Matrix.of fun i j ↦ HGen ((μ i - (i : ℕ)) - (ν j - (j : ℕ)))

/-- Definitional expansion of `NSym.skewImmaculateMatrix`. -/
theorem skewImmaculateMatrix_apply {k : ℕ} (μ ν : Fin k → ℤ) (i j : Fin k) :
    (skewImmaculateMatrix μ ν : Matrix (Fin k) (Fin k) (NSym R)) i j =
      HGen ((μ i - (i : ℕ)) - (ν j - (j : ℕ))) := rfl

/-- The skew immaculate noncommutative symmetric function
$\mathfrak{S}_{\mu/\nu} = \mathrm{ncDet}(M_{\mu/\nu}) \in \mathrm{NSym}(R)$ for arbitrary
integer sequences $\mu, \nu : \mathrm{Fin}\,k \to \mathbb{Z}$. -/
noncomputable def skewImmaculate {k : ℕ} (μ ν : Fin k → ℤ) : NSym R :=
  (skewImmaculateMatrix μ ν).ncDet

/-- Definitional expansion of `NSym.skewImmaculate`. -/
theorem skewImmaculate_def {k : ℕ} (μ ν : Fin k → ℤ) :
    (skewImmaculate μ ν : NSym R) = (skewImmaculateMatrix μ ν).ncDet := rfl

/-- When the inner sequence is identically zero, the skew immaculate function $\mathfrak{S}_{\mu/0}$
coincides with the straight immaculate function $\mathfrak{S}_\mu$. -/
@[simp] theorem skewImmaculate_zero_right {k : ℕ} (μ : Fin k → ℤ) :
    (skewImmaculate μ 0 : NSym R) = immaculate μ := by
  rw [skewImmaculate_def, immaculate_eq_ncDet_immaculateMatrix]
  congr 1; apply Matrix.ext; intro i j
  simp only [skewImmaculateMatrix_apply, immaculateMatrix_apply, Pi.zero_apply, zero_sub,
    sub_neg_eq_add]

/-- Base change along any ring homomorphism $\varphi : R \to+* S$ preserves skew immaculate
functions. -/
@[simp] theorem map_skewImmaculate {S : Type*} [CommRing S] (φ : R →+* S) {k : ℕ}
    (μ ν : Fin k → ℤ) :
    map φ (skewImmaculate μ ν) = skewImmaculate μ ν := by
  rw [skewImmaculate_def, skewImmaculate_def, Matrix.map_ncDet]
  congr 1; apply Matrix.ext; intro i j; simp [skewImmaculateMatrix_apply]

/-- Adding a uniform integer constant $c$ to every entry of both $\mu$ and $\nu$ leaves the skew
immaculate function $\mathfrak{S}_{\mu/\nu}$ unchanged. -/
theorem skewImmaculate_add_const {k : ℕ} (μ ν : Fin k → ℤ) (c : ℤ) :
    (skewImmaculate (fun i ↦ μ i + c) (fun j ↦ ν j + c) : NSym R) = skewImmaculate μ ν := by
  rw [skewImmaculate_def, skewImmaculate_def]
  congr 1; apply Matrix.ext; intro i j
  simp only [skewImmaculateMatrix_apply]
  exact congrArg (HGen (R := R)) (by ring)

/-- Shifted column-permutation symmetry on the inner sequence $\nu$: replacing $\nu$ by
$j \mapsto \nu(\tau j) - (\tau j) + j$ for any permutation $\tau \in \mathfrak{S}_k$ multiplies
$\mathfrak{S}_{\mu/\nu}$ by $\mathrm{sgn}(\tau)$. -/
theorem skewImmaculate_perm_nu {k : ℕ} (μ ν : Fin k → ℤ) (τ : Equiv.Perm (Fin k)) :
    (skewImmaculate μ (fun j ↦ ν (τ j) - (τ j : ℕ) + (j : ℕ)) : NSym R) =
      Equiv.Perm.sign τ • skewImmaculate μ ν := by
  rw [skewImmaculate_def, skewImmaculate_def, ← Matrix.ncDet_submatrix_col_perm]
  congr 1; apply Matrix.ext; intro i j
  simp only [skewImmaculateMatrix_apply, Matrix.submatrix_apply, id_eq]
  exact congrArg (HGen (R := R)) (by ring)

/-- Adjacent straightening swap on the inner sequence $\nu$: swapping positions $p$ and $p + 1$ via
$(\nu_p, \nu_{p+1}) \mapsto (\nu_{p+1} - 1, \nu_p + 1)$ negates $\mathfrak{S}_{\mu/\nu}$. -/
theorem skewImmaculate_straighten_swap {k : ℕ} (μ ν : Fin k → ℤ) (p : ℕ) (hp : p + 1 < k) :
    let j₁ : Fin k := ⟨p, by omega⟩
    let j₂ : Fin k := ⟨p + 1, hp⟩
    let ν' : Fin k → ℤ :=
      Function.update (Function.update ν j₁ (ν j₂ - 1)) j₂ (ν j₁ + 1)
    (skewImmaculate μ ν' : NSym R) = -skewImmaculate μ ν := by
  intro j₁ j₂ ν'
  have hne : j₁ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁, j₂] at hv; omega
  have hν' : ν' = fun j ↦ ν (Equiv.swap j₁ j₂ j) - (Equiv.swap j₁ j₂ j : ℕ) + (j : ℕ) := by
    ext j
    by_cases h2 : j = j₂
    · subst h2; simp only [ν', Function.update_self, Equiv.swap_apply_right, j₁, j₂]; omega
    · by_cases h1 : j = j₁
      · subst h1
        simp only [ν', Function.update_of_ne hne, Function.update_self, Equiv.swap_apply_left,
          j₁, j₂]; omega
      · simp only [ν', Function.update_of_ne h2, Function.update_of_ne h1,
          Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
  rw [hν', skewImmaculate_perm_nu, Equiv.Perm.sign_swap hne]; simp

/-- Vanishing under a unit step-up in the inner sequence $\nu$: if $\nu_{p+1} = \nu_p + 1$, then
columns $p$ and $p + 1$ of $M_{\mu/\nu}$ coincide and $\mathfrak{S}_{\mu/\nu} = 0$ over any
commutative ring $R$ (including characteristic $2$). -/
theorem skewImmaculate_eq_zero_of_step_one {k : ℕ} (μ ν : Fin k → ℤ) (p : ℕ) (hp : p + 1 < k)
    (hstep : ν ⟨p + 1, hp⟩ = ν ⟨p, by omega⟩ + 1) :
    (skewImmaculate μ ν : NSym R) = 0 := by
  let j₁ : Fin k := ⟨p, by omega⟩
  let j₂ : Fin k := ⟨p + 1, hp⟩
  have hne : j₁ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁, j₂] at hv; omega
  rw [skewImmaculate_def]
  refine Matrix.ncDet_eq_zero_of_col_eq _ hne fun i ↦ ?_
  simp only [skewImmaculateMatrix_apply]
  exact congrArg (HGen (R := R)) (by
    have hs : ν j₂ = ν j₁ + 1 := hstep; dsimp [j₁, j₂] at hs ⊢; omega)

/-- **Forgetful projection of skew immaculate functions to classical skew Schur polynomials**:
for any Young diagrams `inner` and `outer` with at most `r` rows, applying `forgetToMvPoly (Fin N)`
to the skew immaculate function indexed by the row-length sequences of `outer` and `inner` yields
`TauCeti.skewSchurPoly N R inner outer`. -/
theorem forgetToMvPoly_skewImmaculate_eq_skewSchurPoly (N : ℕ) (inner outer : YoungDiagram)
    {r : ℕ} (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    forgetToMvPoly (Fin N)
      (skewImmaculate (fun i : Fin r ↦ (outer.rowLen i : ℤ))
        (fun j : Fin r ↦ (inner.rowLen j : ℤ)) : NSym R) =
      TauCeti.skewSchurPoly N R inner outer := by
  rw [TauCeti.skewSchurPoly_eq_det_hsymmInt N R inner outer hinner houter, skewImmaculate_def,
    ← AlgHom.coe_toRingHom, Matrix.map_ncDet, Matrix.ncDet_eq_det]
  congr 1; apply Matrix.ext; intro i j; simp [skewImmaculateMatrix_apply]

/-- **Forgetful projection of straight immaculate functions to classical Schur polynomials**:
for any Young diagram `μ` with at most `r` rows, applying `forgetToMvPoly (Fin N)` to the
immaculate function indexed by the row-length sequence of `μ` yields
`TauCeti.diagramSchurPoly N R μ`. -/
theorem forgetToMvPoly_immaculate_eq_diagramSchurPoly (N : ℕ) (μ : YoungDiagram)
    {r : ℕ} (hμ : μ.colLen 0 ≤ r) :
    forgetToMvPoly (Fin N) (immaculate (fun i : Fin r ↦ (μ.rowLen i : ℤ)) : NSym R) =
      TauCeti.diagramSchurPoly N R μ := by
  rw [TauCeti.diagramSchurPoly_eq_det_hsymmInt N μ hμ, immaculate_eq_ncDet_immaculateMatrix,
    ← AlgHom.coe_toRingHom, Matrix.map_ncDet, Matrix.ncDet_eq_det]
  congr 1; apply Matrix.ext; intro i j; simp [immaculateMatrix_apply]

end SkewImmaculate

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

variable {R : Type*} [CommRing R]

/-- Explicit $2 \times 2$ expansion of the immaculate function $\mathfrak{S}_{(2, 1)}$:
$\mathfrak{S}_{(2, 1)} = H_{[2, 1]} - H_{[3]}$. -/
theorem immaculate_two_one :
    (immaculateComp [(2 : ℕ+), 1] : NSym R) = HBasis [(2 : ℕ+), 1] - HBasis [(3 : ℕ+)] := by
  rw [immaculateComp_eq_ncDet]
  change (immaculateMatrix (fun i : Fin 2 ↦ (([(2 : ℕ+), 1].get i : ℕ+) : ℤ)) :
    Matrix (Fin 2) (Fin 2) (NSym R)).ncDet = _
  rw [Matrix.ncDet_fin_two]
  simp only [immaculateMatrix_apply, Fin.val_zero, Fin.val_one]
  rw [show (([(2 : ℕ+), 1].get (0 : Fin 2) : ℕ+) : ℤ) - (0 : ℕ) + (0 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
    show (([(2 : ℕ+), 1].get (1 : Fin 2) : ℕ+) : ℤ) - (1 : ℕ) + (1 : ℕ) = ((1 : ℕ+) : ℤ) from rfl,
    show (([(2 : ℕ+), 1].get (0 : Fin 2) : ℕ+) : ℤ) - (0 : ℕ) + (1 : ℕ) = ((3 : ℕ+) : ℤ) from rfl,
    show (([(2 : ℕ+), 1].get (1 : Fin 2) : ℕ+) : ℤ) - (1 : ℕ) + (0 : ℕ) = 0 from rfl,
    HGen_pnat, HGen_pnat, HGen_pnat, HGen_zero, mul_one, HBasis_mul]; rfl

/-- Noncommutativity separation witness on the outer sequence $\mu$: over any nontrivial commutative
ring $R$, row straightening fails for immaculate functions, as
$\mathfrak{S}_{(1, 3)} \neq -\mathfrak{S}_{(2, 2)}$ (whereas in $\mathrm{Sym}$,
$s_{(1, 3)} = -s_{(2, 2)}$). -/
theorem immaculate_fin_two_swap_ne [Nontrivial R] :
    (immaculate (![1, 3] : Fin 2 → ℤ) : NSym R) ≠
      -(immaculate (![2, 2] : Fin 2 → ℤ) : NSym R) := by
  rw [immaculate_eq_ncDet_immaculateMatrix, immaculate_eq_ncDet_immaculateMatrix,
    Matrix.ncDet_fin_two, Matrix.ncDet_fin_two]
  intro heq
  have hcoeff := congrArg (coeffH [(1 : ℕ+), 3]) heq
  have hprod : ∀ a b : ℕ+, (HGen (a.val : ℤ) : NSym R) * HGen (b.val : ℤ) = HBasis [a, b] :=
    fun a b ↦ by rw [HGen_pnat, HGen_pnat, HBasis_mul]; rfl
  simp only [immaculateMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one] at hcoeff
  rw [show (1 : ℤ) - (0 : ℕ) + (0 : ℕ) = ((1 : ℕ+) : ℤ) from rfl,
    show (3 : ℤ) - (1 : ℕ) + (1 : ℕ) = ((3 : ℕ+) : ℤ) from rfl,
    show (1 : ℤ) - (0 : ℕ) + (1 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
    show (3 : ℤ) - (1 : ℕ) + (0 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
    show (2 : ℤ) - (0 : ℕ) + (0 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
    show (2 : ℤ) - (1 : ℕ) + (1 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
    show (2 : ℤ) - (0 : ℕ) + (1 : ℕ) = ((3 : ℕ+) : ℤ) from rfl,
    show (2 : ℤ) - (1 : ℕ) + (0 : ℕ) = ((1 : ℕ+) : ℤ) from rfl,
    hprod 1 3, hprod 2 2, hprod 3 1, map_sub, map_neg, map_sub,
    coeffH_HBasis, coeffH_HBasis, coeffH_HBasis] at hcoeff
  have hne22 : ([(2 : ℕ+), 2] : List ℕ+) ≠ [(1 : ℕ+), 3] := by decide
  have hne31 : ([(3 : ℕ+), 1] : List ℕ+) ≠ [(1 : ℕ+), 3] := by decide
  simp [hne22, hne31] at hcoeff

end Witnesses

end NSym
