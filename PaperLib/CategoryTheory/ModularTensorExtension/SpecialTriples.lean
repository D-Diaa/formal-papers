module

public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.OrderTwoAlgebra

/-!
# Bulk Invariance and Boundary Special Triples in Modular Fusion Rings

Develops conjugation and Frobenius reciprocity symmetries, bulk invariant pairs, four-point unit
multiplicities, boundary special triples, and the simple-current construction in modular Verlinde
fusion rings (`ModularFusionRing`), together with concrete positive and sharpness witnesses on
$\mathrm{SU}(2)_4$, Kitaev's $\mathbb{Z}_2$ quantum double, and the Fibonacci fusion ring.

## Main declarations

- Conjugation and Frobenius reciprocity: `ModularFusionRing.sMatrix_dual_left'`,
  `ModularFusionRing.sMatrix_dual_right`, `ModularFusionRing.sMatrix_dual_dual`,
  `ModularFusionRing.fusion_unit_right`, `ModularFusionRing.fusion_dual_left`,
  `ModularFusionRing.fusion_frobenius_left`, `ModularFusionRing.fusion_frobenius_right`,
  `ModularFusionRing.fusion_dual_right`, `ModularFusionRing.fusion_dual_dual`,
  `ModularFusionRing.fusion_frobenius_left_iff`,
  `ModularFusionRing.fusion_frobenius_right_iff`,
  `ModularFusionRing.fusion_dual_right_iff`,
  `ModularFusionRing.fusion_selfDual_eq_right`,
  `ModularFusionRing.fusion_selfDual_eq_right_dual`.
- Bulk invariant pairs: `ModularFusionRing.IsBulkInvariantPair`,
  `ModularFusionRing.isBulkInvariantPair_def`, `ModularFusionRing.IsBulkInvariantPair.symm`,
  `ModularFusionRing.isBulkInvariantPair_comm`,
  `ModularFusionRing.sum_fusion_selfDual_eq_sum_fusion_sq`,
  `ModularFusionRing.isBulkInvariantPair_iff_unique_common_selfDual`,
  `ModularFusionRing.isBulkInvariantPair_iff_existsUnique_common_selfDual`,
  `ModularFusionRing.isBulkInvariantPair_iff_exists_common_selfDual`,
  `ModularFusionRing.isBulkInvariantPair_iff_existsUnique_fusion`,
  `ModularFusionRing.isBulkInvariantPair_iff_tfae`,
  `ModularFusionRing.isBulkInvariantPair_unit_left`,
  `ModularFusionRing.isBulkInvariantPair_unit_left_iff`,
  `ModularFusionRing.isBulkInvariantPair_unit_right`,
  `ModularFusionRing.isBulkInvariantPair_unit_right_iff`,
  `ModularFusionRing.IsSimpleCurrent.isBulkInvariantPair_left`,
  `ModularFusionRing.IsSimpleCurrent.isBulkInvariantPair_right`.
- Four-point unit multiplicities and special triples: `ModularFusionRing.hom4`,
  `ModularFusionRing.hom4_def`, `ModularFusionRing.hom4_apply`, `ModularFusionRing.hom4_eq_sum`,
  `ModularFusionRing.hom4_comm_left`, `ModularFusionRing.hom4_swap_right`,
  `ModularFusionRing.hom4_selfDual_eq_sum`, `ModularFusionRing.IsSpecialTriple`,
  `ModularFusionRing.isSpecialTriple_def`, `ModularFusionRing.isSpecialTriple_iff`,
  `ModularFusionRing.isSpecialTriple_iff_exists`,
  `ModularFusionRing.isSpecialTriple_iff_existsUnique`, `ModularFusionRing.IsSpecialTriple.symm`,
  `ModularFusionRing.isSpecialTriple_comm`.
- Simple-current construction and characterization:
  `ModularFusionRing.isSimpleCurrent_iff_fusion_selfDual`,
  `ModularFusionRing.isSimpleCurrent_unit`, `ModularFusionRing.IsSimpleCurrent.dual`,
  `ModularFusionRing.fusion_self_eq_one_iff`,
  `ModularFusionRing.IsSimpleCurrent.isSpecialTriple`,
  `ModularFusionRing.IsSimpleCurrent.isSpecialTriple_symm`,
  `ModularFusionRing.IsSimpleCurrent.isSpecialTriple_pair`,
  `ModularFusionRing.IsSimpleCurrent.isSpecialTriple_of_fusion_self`,
  `ModularFusionRing.isSpecialTriple_unit_right`,
  `ModularFusionRing.isSpecialTriple_unit_right_iff`,
  `ModularFusionRing.IsSimpleCurrent.isSpecialTriple_iff_unit`,
  `ModularFusionRing.isSpecialTriple_unit_left_iff`.
- Concrete non-vacuity and sharpness witnesses on `sl2ModularFusionRing 4`,
  `kitaevQuantumDouble 2`, and `fibonacci`.
-/

@[expose] public section

namespace CategoryTheory.ModularFusionRing

noncomputable section

section ConjugationAndFrobenius

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- Duality conjugates rows of the modular $S$-matrix: `S_{i*, x} = star (S_{i, x})`. -/
theorem sMatrix_dual_left' (i x : I) : M.sMatrix (M.dual i) x = star (M.sMatrix i x) :=
  M.sMatrix_dual_left i x

/-- Duality conjugates columns of the modular $S$-matrix: `S_{x, i*} = star (S_{x, i})`. -/
theorem sMatrix_dual_right (x i : I) : M.sMatrix x (M.dual i) = star (M.sMatrix x i) := by
  rw [M.sMatrix_symm x (M.dual i), M.sMatrix_dual_left i x, M.sMatrix_symm i x]

/-- Dualizing both indices leaves the modular $S$-matrix unchanged: `S_{i*, j*} = S_{i, j}`. -/
theorem sMatrix_dual_dual (i j : I) : M.sMatrix (M.dual i) (M.dual j) = M.sMatrix i j := by
  rw [M.sMatrix_dual_left, M.sMatrix_dual_right, star_star]

/-- Right multiplication by the tensor unit is the Kronecker delta. -/
theorem fusion_unit_right (i j : I) : M.fusion i M.unit j = if i = j then 1 else 0 := by
  rw [M.fusion_comm, M.fusion_unit_left]

/-- Left-dual unit fusion: `N_{i*, j}^0 = δ_{j, i}`. -/
theorem fusion_dual_left (i j : I) : M.fusion (M.dual i) j M.unit = if j = i then 1 else 0 := by
  rw [M.fusion_dual, M.dual_dual]

/-- Left Frobenius reciprocity for fusion multiplicities: `N_{a, b}^c = N_{a*, c}^b`. -/
theorem fusion_frobenius_left (a b c : I) : M.fusion a b c = M.fusion (M.dual a) c b :=
  M.fusion_dual_adj a b c

/-- Right Frobenius reciprocity for fusion multiplicities: `N_{a, b}^c = N_{a, c*}^{b*}`. -/
theorem fusion_frobenius_right (a b c : I) :
    M.fusion a b c = M.fusion a (M.dual c) (M.dual b) := by
  rw [M.fusion_comm a b c, M.fusion_dual_adj b a c, M.fusion_comm (M.dual b) c a,
    M.fusion_dual_adj c (M.dual b) a, M.fusion_comm (M.dual c) a (M.dual b)]

/-- Right-dual Frobenius reciprocity: `N_{a, b*}^c = N_{b, c}^a`. -/
theorem fusion_dual_right (a b c : I) : M.fusion a (M.dual b) c = M.fusion b c a := by
  rw [M.fusion_comm a (M.dual b) c, M.fusion_dual_adj b c a]

/-- Dualizing all three indices preserves fusion multiplicities: `N_{a*, b*}^{c*} = N_{a, b}^c`. -/
theorem fusion_dual_dual (a b c : I) :
    M.fusion (M.dual a) (M.dual b) (M.dual c) = M.fusion a b c := by
  have h := M.fusion_frobenius_right (M.dual a) (M.dual b) (M.dual c)
  rw [M.dual_dual, M.dual_dual, ← M.fusion_frobenius_left a b c] at h
  exact h

/-- Equivalence form of left Frobenius reciprocity. -/
theorem fusion_frobenius_left_iff (a b c : I) (k : ℕ) :
    M.fusion a b c = k ↔ M.fusion (M.dual a) c b = k := by
  rw [M.fusion_frobenius_left]

/-- Equivalence form of right Frobenius reciprocity. -/
theorem fusion_frobenius_right_iff (a b c : I) (k : ℕ) :
    M.fusion a b c = k ↔ M.fusion a (M.dual c) (M.dual b) = k := by
  rw [M.fusion_frobenius_right]

/-- Equivalence form of right-dual Frobenius reciprocity. -/
theorem fusion_dual_right_iff (a b c : I) (k : ℕ) :
    M.fusion a (M.dual b) c = k ↔ M.fusion b c a = k := by
  rw [M.fusion_dual_right]

/-- Self-dual channel reciprocity: `N_{a, a*}^b = N_{a, b}^a`. -/
theorem fusion_selfDual_eq_right (a b : I) : M.fusion a (M.dual a) b = M.fusion a b a := by
  rw [M.fusion_comm a (M.dual a) b, M.fusion_dual_adj (M.dual a) a b, M.dual_dual]

/-- Self-dual channel conjugate reciprocity: `N_{a, a*}^b = N_{a, b*}^a`. -/
theorem fusion_selfDual_eq_right_dual (a b : I) :
    M.fusion a (M.dual a) b = M.fusion a (M.dual b) a := by
  have h := M.fusion_frobenius_right a (M.dual a) b
  rwa [M.dual_dual] at h

end ConjugationAndFrobenius

private lemma nat_one_add_eq_one_iff (n : ℕ) : 1 + n = 1 ↔ n = 0 := by omega

private lemma sum_sq_eq_one_iff {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℕ) :
    (∑ m : I, f m ^ 2 = 1) ↔ ∃ y : I, ∀ z : I, f z = if z = y then 1 else 0 := by
  constructor
  · intro hsum
    obtain ⟨y, _, hyne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ m : I, f m ^ 2 ≠ 0)
    have hle : f y ^ 2 ≤ 1 :=
      hsum ▸ Finset.single_le_sum (f := fun m ↦ f m ^ 2) (fun m _ ↦ Nat.zero_le _)
        (Finset.mem_univ y)
    have hy0 : f y ≠ 0 := fun h ↦ hyne (by simp [h])
    have hy1 : f y = 1 := by
      rcases Nat.lt_trichotomy (f y) 1 with hlt | heq | hgt
      · omega
      · exact heq
      · have hsq : 2 ^ 2 ≤ f y ^ 2 := Nat.pow_le_pow_left hgt 2
        omega
    have herase := hsum
    rw [← Finset.add_sum_erase Finset.univ (fun m ↦ f m ^ 2) (Finset.mem_univ y), hy1, one_pow,
      nat_one_add_eq_one_iff, Finset.sum_eq_zero_iff] at herase
    refine ⟨y, fun z ↦ ?_⟩
    by_cases hzy : z = y
    · subst hzy; simp [hy1]
    · simp only [hzy, ↓reduceIte]
      exact sq_eq_zero_iff.mp (herase z (Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ z⟩))
  · rintro ⟨y, hy⟩
    simp_rw [hy]
    simp

section BulkInvariantPairs

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A pair `(i, d)` of simple labels in a modular fusion ring `M` is a *bulk invariant pair* if
`∑ e, N_{i, i*}^e N_{d, d*}^e = 1`. -/
def IsBulkInvariantPair (M : ModularFusionRing I) (i d : I) : Prop :=
  ∑ e : I, M.fusion i (M.dual i) e * M.fusion d (M.dual d) e = 1

/-- Definitional unfolding of `ModularFusionRing.IsBulkInvariantPair`. -/
lemma isBulkInvariantPair_def (M : ModularFusionRing I) (i d : I) :
    M.IsBulkInvariantPair i d ↔
      ∑ e : I, M.fusion i (M.dual i) e * M.fusion d (M.dual d) e = 1 :=
  Iff.rfl

/-- Symmetry of bulk invariant pairs: if `(i, d)` is bulk invariant, then so is `(d, i)`. -/
theorem IsBulkInvariantPair.symm {M : ModularFusionRing I} {i d : I}
    (h : M.IsBulkInvariantPair i d) : M.IsBulkInvariantPair d i := by
  rw [isBulkInvariantPair_def] at h ⊢
  simpa only [mul_comm] using h

/-- Commutativity equivalence for bulk invariant pairs. -/
theorem isBulkInvariantPair_comm (M : ModularFusionRing I) (i d : I) :
    M.IsBulkInvariantPair i d ↔ M.IsBulkInvariantPair d i :=
  ⟨IsBulkInvariantPair.symm, IsBulkInvariantPair.symm⟩

/-- Associativity-reciprocity identity equating the inner product of self-dual fusion channels
with the sum of squared fusion multiplicities:
`∑ e, N_{i, i*}^e N_{d, d*}^e = ∑ c, (N_{i, d}^c)^2`. -/
theorem sum_fusion_selfDual_eq_sum_fusion_sq (M : ModularFusionRing I) (i d : I) :
    (∑ e : I, M.fusion i (M.dual i) e * M.fusion d (M.dual d) e) =
      ∑ c : I, M.fusion i d c ^ 2 := by
  have hassoc := M.fusion_assoc i d (M.dual d) i
  have hlhs :
      (∑ c : I, M.fusion i d c * M.fusion c (M.dual d) i) = ∑ c : I, M.fusion i d c ^ 2 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [M.fusion_dual_right c d i, M.fusion_comm d i c, sq]
  have hrhs :
      (∑ e : I, M.fusion i e i * M.fusion d (M.dual d) e) =
        ∑ e : I, M.fusion i (M.dual i) e * M.fusion d (M.dual d) e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [M.fusion_selfDual_eq_right i e]
  rw [← hlhs, hassoc, hrhs]

/-- A pair `(i, d)` is bulk invariant if and only if no non-unit object `e ≠ M.unit` appears in
both `i ⊗ i*` and `d ⊗ d*`. -/
theorem isBulkInvariantPair_iff_unique_common_selfDual (M : ModularFusionRing I) (i d : I) :
    M.IsBulkInvariantPair i d ↔
      ∀ e : I, e ≠ M.unit → M.fusion i (M.dual i) e = 0 ∨ M.fusion d (M.dual d) e = 0 := by
  rw [isBulkInvariantPair_def,
    ← Finset.add_sum_erase Finset.univ
      (fun e ↦ M.fusion i (M.dual i) e * M.fusion d (M.dual d) e) (Finset.mem_univ M.unit)]
  have hunit : M.fusion i (M.dual i) M.unit * M.fusion d (M.dual d) M.unit = 1 := by
    simp [M.fusion_dual]
  rw [hunit, nat_one_add_eq_one_iff, Finset.sum_eq_zero_iff]
  constructor
  · intro h e he
    exact mul_eq_zero.mp (h e (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩))
  · intro h e he
    rcases Finset.mem_erase.mp he with ⟨hne, _⟩
    exact mul_eq_zero.mpr (h e hne)

/-- A pair `(i, d)` is bulk invariant if and only if there exists a unique index `e` appearing in
both `i ⊗ i*` and `d ⊗ d*`. -/
theorem isBulkInvariantPair_iff_existsUnique_common_selfDual (M : ModularFusionRing I) (i d : I) :
    M.IsBulkInvariantPair i d ↔
      ∃! e : I, M.fusion i (M.dual i) e ≠ 0 ∧ M.fusion d (M.dual d) e ≠ 0 := by
  rw [M.isBulkInvariantPair_iff_unique_common_selfDual i d]
  have hu1 : M.fusion i (M.dual i) M.unit ≠ 0 := by simp [M.fusion_dual]
  have hu2 : M.fusion d (M.dual d) M.unit ≠ 0 := by simp [M.fusion_dual]
  constructor
  · intro h
    refine ⟨M.unit, ⟨hu1, hu2⟩, fun e he ↦ ?_⟩
    by_contra hne
    rcases h e hne with h1 | h2
    · exact he.1 h1
    · exact he.2 h2
  · rintro ⟨u, _, hun⟩ e hne
    by_contra hboth
    push Not at hboth
    have heu : e = u := hun e hboth
    have huu : M.unit = u := hun M.unit ⟨hu1, hu2⟩
    exact hne (heu.trans huu.symm)

/-- Explicit witness form of `isBulkInvariantPair_iff_existsUnique_common_selfDual` displaying
`e = M.unit`. -/
theorem isBulkInvariantPair_iff_exists_common_selfDual (M : ModularFusionRing I) (i d : I) :
    M.IsBulkInvariantPair i d ↔
      ∃ e : I, e = M.unit ∧ M.fusion i (M.dual i) e ≠ 0 ∧ M.fusion d (M.dual d) e ≠ 0 ∧
        ∀ e' : I, e' ≠ e → M.fusion i (M.dual i) e' = 0 ∨ M.fusion d (M.dual d) e' = 0 := by
  rw [M.isBulkInvariantPair_iff_unique_common_selfDual i d]
  have hu1 : M.fusion i (M.dual i) M.unit ≠ 0 := by simp [M.fusion_dual]
  have hu2 : M.fusion d (M.dual d) M.unit ≠ 0 := by simp [M.fusion_dual]
  constructor
  · intro h
    exact ⟨M.unit, rfl, hu1, hu2, h⟩
  · rintro ⟨e, rfl, _, _, h⟩
    exact h

/-- A pair `(i, d)` is bulk invariant if and only if `i ⊗ d` has a unique simple constituent
`c` appearing with multiplicity `1`. -/
theorem isBulkInvariantPair_iff_existsUnique_fusion (M : ModularFusionRing I) (i d : I) :
    M.IsBulkInvariantPair i d ↔
      ∃ c : I, M.fusion i d c = 1 ∧ ∀ c' : I, c' ≠ c → M.fusion i d c' = 0 := by
  rw [isBulkInvariantPair_def, M.sum_fusion_selfDual_eq_sum_fusion_sq i d,
    sum_sq_eq_one_iff (M.fusion i d)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, by simp [hc], fun c' hc' ↦ by simp [hc, hc']⟩
  · rintro ⟨c, hc, hc'⟩
    refine ⟨c, fun z ↦ ?_⟩
    by_cases hzc : z = c
    · subst hzc; simp [hc]
    · simp [hzc, hc' z hzc]

/-- Four-way equivalence characterizing bulk invariant pairs in a modular fusion ring. -/
theorem isBulkInvariantPair_iff_tfae (M : ModularFusionRing I) (i d : I) :
    List.TFAE
      [M.IsBulkInvariantPair i d,
       ∀ e : I, e ≠ M.unit → M.fusion i (M.dual i) e = 0 ∨ M.fusion d (M.dual d) e = 0,
       ∃! e : I, M.fusion i (M.dual i) e ≠ 0 ∧ M.fusion d (M.dual d) e ≠ 0,
       ∃ c : I, M.fusion i d c = 1 ∧ ∀ c' : I, c' ≠ c → M.fusion i d c' = 0] := by
  tfae_have 1 ↔ 2 := M.isBulkInvariantPair_iff_unique_common_selfDual i d
  tfae_have 1 ↔ 3 := M.isBulkInvariantPair_iff_existsUnique_common_selfDual i d
  tfae_have 1 ↔ 4 := M.isBulkInvariantPair_iff_existsUnique_fusion i d
  tfae_finish

/-- Pairing the tensor unit on the left with any object yields a bulk invariant pair. -/
theorem isBulkInvariantPair_unit_left (M : ModularFusionRing I) (d : I) :
    M.IsBulkInvariantPair M.unit d := by
  rw [M.isBulkInvariantPair_iff_existsUnique_fusion]
  exact ⟨d, by simp [M.fusion_unit_left], fun c' hc' ↦ by simp [M.fusion_unit_left, Ne.symm hc']⟩

/-- Simp/grind equivalence for `M.IsBulkInvariantPair M.unit d`. -/
@[simp, grind =]
theorem isBulkInvariantPair_unit_left_iff (M : ModularFusionRing I) (d : I) :
    M.IsBulkInvariantPair M.unit d ↔ True :=
  iff_true_intro (M.isBulkInvariantPair_unit_left d)

/-- Pairing any object with the tensor unit on the right yields a bulk invariant pair. -/
theorem isBulkInvariantPair_unit_right (M : ModularFusionRing I) (i : I) :
    M.IsBulkInvariantPair i M.unit :=
  (M.isBulkInvariantPair_unit_left i).symm

/-- Simp/grind equivalence for `M.IsBulkInvariantPair i M.unit`. -/
@[simp, grind =]
theorem isBulkInvariantPair_unit_right_iff (M : ModularFusionRing I) (i : I) :
    M.IsBulkInvariantPair i M.unit ↔ True :=
  iff_true_intro (M.isBulkInvariantPair_unit_right i)

/-- Any simple current paired on the left with an arbitrary object forms a bulk invariant pair. -/
theorem IsSimpleCurrent.isBulkInvariantPair_left {M : ModularFusionRing I} {i : I}
    (hi : M.IsSimpleCurrent i) (d : I) : M.IsBulkInvariantPair i d := by
  rw [M.isBulkInvariantPair_iff_existsUnique_fusion]
  obtain ⟨c, hc, _⟩ := hi.2 d
  exact ⟨c, by simp [hc], fun c' hc' ↦ by simp [hc, hc']⟩

/-- Any simple current paired on the right with an arbitrary object forms a bulk invariant pair. -/
theorem IsSimpleCurrent.isBulkInvariantPair_right {M : ModularFusionRing I} {d : I}
    (hd : M.IsSimpleCurrent d) (i : I) : M.IsBulkInvariantPair i d :=
  (hd.isBulkInvariantPair_left i).symm

end BulkInvariantPairs

section SpecialTriples

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Four-point unit multiplicity `Hom_4(a, b, c, d) = ∑ m, N_{a, b}^m ∑ n, N_{m, c}^n N_{n, d}^0`
in a modular fusion ring `M`. -/
def hom4 (M : ModularFusionRing I) (a b c d : I) : ℕ :=
  ∑ m : I, M.fusion a b m * ∑ n : I, M.fusion m c n * M.fusion n d M.unit

/-- Function-level definitional unfolding of `ModularFusionRing.hom4`. -/
lemma hom4_def (M : ModularFusionRing I) :
    M.hom4 = fun a b c d ↦
      ∑ m : I, M.fusion a b m * ∑ n : I, M.fusion m c n * M.fusion n d M.unit :=
  rfl

/-- Applied definitional unfolding of `ModularFusionRing.hom4`. -/
@[simp, grind =]
lemma hom4_apply (M : ModularFusionRing I) (a b c d : I) :
    M.hom4 a b c d =
      ∑ m : I, M.fusion a b m * ∑ n : I, M.fusion m c n * M.fusion n d M.unit :=
  rfl

/-- Collapsing the unit channel expresses `hom4 a b c d` as `∑ m, N_{a, b}^m N_{m, c}^{d*}`. -/
theorem hom4_eq_sum (M : ModularFusionRing I) (a b c d : I) :
    M.hom4 a b c d = ∑ m : I, M.fusion a b m * M.fusion m c (M.dual d) := by
  rw [hom4_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single (M.dual d)]
  · rw [M.fusion_dual (M.dual d) d, M.dual_dual]
    simp
  · intro n _ hnd
    have hne : d ≠ M.dual n := fun h ↦ hnd (by rw [h, M.dual_dual])
    rw [M.fusion_dual n d, ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (M.dual d)) h

/-- Symmetry of `hom4` in its first two arguments. -/
theorem hom4_comm_left (M : ModularFusionRing I) (a b c d : I) :
    M.hom4 a b c d = M.hom4 b a c d := by
  simp only [M.hom4_eq_sum, M.fusion_comm a b]

/-- Symmetry of `hom4` in its last two arguments. -/
theorem hom4_swap_right (M : ModularFusionRing I) (a b c d : I) :
    M.hom4 a b c d = M.hom4 a b d c := by
  rw [M.hom4_eq_sum, M.hom4_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h := M.fusion_frobenius_right m c (M.dual d)
  rw [M.dual_dual] at h
  rw [h]

/-- Associativity-reciprocity identity for `hom4(a, a*, i, x)`:
`Hom_4(a, a*, i, x) = ∑ d, N_{a, i}^d N_{a, x*}^d`. -/
theorem hom4_selfDual_eq_sum (M : ModularFusionRing I) (a x i : I) :
    M.hom4 a (M.dual a) i x = ∑ d : I, M.fusion a i d * M.fusion a (M.dual x) d := by
  rw [M.hom4_eq_sum]
  have hcomm :
      (∑ m : I, M.fusion a (M.dual a) m * M.fusion m i (M.dual x)) =
        ∑ m : I, M.fusion (M.dual a) a m * M.fusion m i (M.dual x) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [M.fusion_comm a (M.dual a) m]
  rw [hcomm, M.fusion_assoc (M.dual a) a i (M.dual x)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← M.fusion_frobenius_left a (M.dual x) d, mul_comm]

/-- A triple `(a, x, i)` of simple labels in a modular fusion ring `M` is a *special triple* if
`N_{a, a*}^i = 1`, `N_{a, a*}^x = 1`, and `Hom_4(a, a*, i, x) = 1`. -/
def IsSpecialTriple (M : ModularFusionRing I) (a x i : I) : Prop :=
  M.fusion a (M.dual a) i = 1 ∧
    M.fusion a (M.dual a) x = 1 ∧
    M.hom4 a (M.dual a) i x = 1

/-- Definitional unfolding of `ModularFusionRing.IsSpecialTriple`. -/
lemma isSpecialTriple_def (M : ModularFusionRing I) (a x i : I) :
    M.IsSpecialTriple a x i ↔
      M.fusion a (M.dual a) i = 1 ∧
        M.fusion a (M.dual a) x = 1 ∧
        M.hom4 a (M.dual a) i x = 1 :=
  Iff.rfl

/-- Characterization of special triples via common fusion constituents of `a ⊗ i` and
`a ⊗ x*`: `a` appears with multiplicity `1` in both, and no `d ≠ a` appears in both. -/
theorem isSpecialTriple_iff (M : ModularFusionRing I) (a x i : I) :
    M.IsSpecialTriple a x i ↔
      M.fusion a (M.dual a) i = 1 ∧
        M.fusion a (M.dual a) x = 1 ∧
        (M.fusion a i a = 1 ∧ M.fusion a (M.dual x) a = 1 ∧
          ∀ d : I, d ≠ a → M.fusion a i d * M.fusion a (M.dual x) d = 0) := by
  rw [isSpecialTriple_def, M.hom4_selfDual_eq_sum a x i]
  constructor
  · rintro ⟨hai, hax, hsum⟩
    have haia : M.fusion a i a = 1 := by rw [← M.fusion_selfDual_eq_right, hai]
    have haxa : M.fusion a (M.dual x) a = 1 := by
      rw [← M.fusion_selfDual_eq_right_dual, hax]
    have herase := hsum
    rw [← Finset.add_sum_erase Finset.univ
        (fun d ↦ M.fusion a i d * M.fusion a (M.dual x) d) (Finset.mem_univ a),
      haia, haxa, one_mul, nat_one_add_eq_one_iff, Finset.sum_eq_zero_iff] at herase
    refine ⟨hai, hax, haia, haxa, fun d hda ↦ ?_⟩
    exact herase d (Finset.mem_erase.mpr ⟨hda, Finset.mem_univ d⟩)
  · rintro ⟨hai, hax, haia, haxa, hzero⟩
    refine ⟨hai, hax, ?_⟩
    rw [← Finset.add_sum_erase Finset.univ
        (fun d ↦ M.fusion a i d * M.fusion a (M.dual x) d) (Finset.mem_univ a),
      haia, haxa, one_mul, nat_one_add_eq_one_iff, Finset.sum_eq_zero_iff]
    intro d hd
    rcases Finset.mem_erase.mp hd with ⟨hda, _⟩
    exact hzero d hda

/-- Explicit existential constituent characterization of special triples. -/
theorem isSpecialTriple_iff_exists (M : ModularFusionRing I) (a x i : I) :
    M.IsSpecialTriple a x i ↔
      M.fusion a (M.dual a) i = 1 ∧
        M.fusion a (M.dual a) x = 1 ∧
        ∃ d : I, d = a ∧ M.fusion a i d = 1 ∧ M.fusion a (M.dual x) d = 1 ∧
          ∀ d' : I, d' ≠ d → M.fusion a i d' * M.fusion a (M.dual x) d' = 0 := by
  rw [M.isSpecialTriple_iff a x i]
  constructor
  · rintro ⟨hai, hax, haia, haxa, hzero⟩
    exact ⟨hai, hax, a, rfl, haia, haxa, hzero⟩
  · rintro ⟨hai, hax, d, rfl, h1, h2, hzero⟩
    exact ⟨hai, hax, h1, h2, hzero⟩

/-- Unique-constituent characterization of special triples: `N_{a, a*}^i = 1`, `N_{a, a*}^x = 1`,
and there exists a unique `d : I` appearing in both `a ⊗ i` and `a ⊗ x*`. -/
theorem isSpecialTriple_iff_existsUnique (M : ModularFusionRing I) (a x i : I) :
    M.IsSpecialTriple a x i ↔
      M.fusion a (M.dual a) i = 1 ∧
        M.fusion a (M.dual a) x = 1 ∧
        ∃! d : I, M.fusion a i d ≠ 0 ∧ M.fusion a (M.dual x) d ≠ 0 := by
  rw [M.isSpecialTriple_iff a x i]
  constructor
  · rintro ⟨hai, hax, haia, haxa, hzero⟩
    refine ⟨hai, hax, a, ⟨by simp [haia], by simp [haxa]⟩, fun d hd ↦ ?_⟩
    by_contra hda
    exact mul_ne_zero hd.1 hd.2 (hzero d hda)
  · rintro ⟨hai, hax, ⟨d, _, huniq⟩⟩
    have haia : M.fusion a i a = 1 := by rw [← M.fusion_selfDual_eq_right, hai]
    have haxa : M.fusion a (M.dual x) a = 1 := by
      rw [← M.fusion_selfDual_eq_right_dual, hax]
    refine ⟨hai, hax, haia, haxa, fun d' hd'a ↦ ?_⟩
    by_contra hmul
    rcases mul_ne_zero_iff.mp hmul with ⟨h1, h2⟩
    have hd'd : d' = d := huniq d' ⟨h1, h2⟩
    have had : a = d := huniq a ⟨by simp [haia], by simp [haxa]⟩
    exact hd'a (hd'd.trans had.symm)

/-- Symmetry of special triples in `(x, i)`: if `(a, x, i)` is special, then `(a, i, x)` is
special. -/
theorem IsSpecialTriple.symm {M : ModularFusionRing I} {a x i : I}
    (h : M.IsSpecialTriple a x i) : M.IsSpecialTriple a i x :=
  ⟨h.2.1, h.1, (M.hom4_swap_right a (M.dual a) i x).symm.trans h.2.2⟩

/-- Commutativity equivalence in `(x, i)` for special triples. -/
theorem isSpecialTriple_comm (M : ModularFusionRing I) (a x i : I) :
    M.IsSpecialTriple a x i ↔ M.IsSpecialTriple a i x :=
  ⟨IsSpecialTriple.symm, IsSpecialTriple.symm⟩

end SpecialTriples

section SimpleCurrentConstruction

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Characterization of simple currents via self-dual fusion: `j` is a simple current if and
only if `j ⊗ j*` has `M.unit` as its sole constituent (with multiplicity `1`). -/
theorem isSimpleCurrent_iff_fusion_selfDual (M : ModularFusionRing I) (j : I) :
    M.IsSimpleCurrent j ↔
      ∀ i : I, M.fusion j (M.dual j) i = if i = M.unit then 1 else 0 := by
  rw [M.isSimpleCurrent_iff j]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨y, hy, _⟩ := h (M.dual j)
    have hunit : M.fusion j (M.dual j) M.unit = 1 := by simp [M.fusion_dual]
    have hyu : y = M.unit := by
      have h1 := hy M.unit
      rw [hunit] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    subst hyu
    exact hy
  · intro hself
    have hq : M.qdim j = 1 := by
      have hmul := M.qdim_mul j (M.dual j)
      rw [M.qdim_dual j] at hmul
      simp_rw [hself] at hmul
      simp only [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, M.qdim_unit] at hmul
      nlinarith [M.qdim_pos j]
    refine ⟨hq, fun x ↦ ?_⟩
    have hassoc := M.fusion_assoc x j (M.dual j) x
    have hrhs : ∑ m : I, M.fusion x m x * M.fusion j (M.dual j) m = 1 := by
      simp_rw [hself]
      simp [M.fusion_unit_right]
    have hlhs :
        ∑ m : I, M.fusion x j m * M.fusion m (M.dual j) x = ∑ m : I, M.fusion j x m ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [M.fusion_comm x j m, M.fusion_dual_right m j x, M.fusion_comm j x m, sq]
    have hsum1 : ∑ m : I, M.fusion j x m ^ 2 = 1 := by rw [← hlhs, hassoc, hrhs]
    obtain ⟨y, hy⟩ := (sum_sq_eq_one_iff (M.fusion j x)).mp hsum1
    refine ⟨y, hy, fun y' hy' ↦ ?_⟩
    have h1 := hy' y'
    rw [hy y', ite_eq_left rfl] at h1
    by_contra hne
    simp [hne] at h1

/-- The tensor unit is always a simple current. -/
theorem isSimpleCurrent_unit (M : ModularFusionRing I) : M.IsSimpleCurrent M.unit := by
  rw [M.isSimpleCurrent_iff_fusion_selfDual]
  intro i
  rw [M.fusion_unit_left, M.dual_unit]
  simp only [eq_comm]

/-- The dual of a simple current is a simple current. -/
theorem IsSimpleCurrent.dual {M : ModularFusionRing I} {j : I} (hj : M.IsSimpleCurrent j) :
    M.IsSimpleCurrent (M.dual j) := by
  rw [M.isSimpleCurrent_iff_fusion_selfDual] at hj ⊢
  intro i
  rw [M.dual_dual, M.fusion_comm (M.dual j) j i]
  exact hj i

/-- For any simple labels `a, i`, `N_{a, a*}^i = 1` holds if and only if `N_{i, a}^a = 1`. -/
theorem fusion_self_eq_one_iff (M : ModularFusionRing I) (a i : I) :
    M.fusion a (M.dual a) i = 1 ↔ M.fusion i a a = 1 := by
  rw [M.fusion_selfDual_eq_right a i, M.fusion_comm a i a]

/-- **Simple-current construction of special triples**: if `i` is a simple current with
`N_{a, a*}^i = 1` and `x` satisfies `N_{a, a*}^x = 1`, then `(a, x, i)` is a special triple. -/
theorem IsSimpleCurrent.isSpecialTriple {M : ModularFusionRing I} {i : I}
    (hi : M.IsSimpleCurrent i) {a x : I}
    (hai : M.fusion a (M.dual a) i = 1) (hax : M.fusion a (M.dual a) x = 1) :
    M.IsSpecialTriple a x i := by
  rw [M.isSpecialTriple_iff a x i]
  have haia : M.fusion a i a = 1 := by rw [← M.fusion_selfDual_eq_right, hai]
  have haxa : M.fusion a (M.dual x) a = 1 := by
    rw [← M.fusion_selfDual_eq_right_dual, hax]
  obtain ⟨y, hy, _⟩ := hi.2 a
  have hay : a = y := by
    simpa [M.fusion_comm i a a, haia] using (hy a).symm
  subst hay
  refine ⟨hai, hax, haia, haxa, fun d hda ↦ ?_⟩
  rw [M.fusion_comm a i d, hy d, ite_eq_right hda, zero_mul]

/-- Symmetric simple-current construction: under the same hypotheses, `(a, i, x)` is also a
special triple. -/
theorem IsSimpleCurrent.isSpecialTriple_symm {M : ModularFusionRing I} {i : I}
    (hi : M.IsSimpleCurrent i) {a x : I}
    (hai : M.fusion a (M.dual a) i = 1) (hax : M.fusion a (M.dual a) x = 1) :
    M.IsSpecialTriple a i x :=
  (hi.isSpecialTriple hai hax).symm

/-- Paired simple-current construction yielding both `M.IsSpecialTriple a x i` and
`M.IsSpecialTriple a i x`. -/
theorem IsSimpleCurrent.isSpecialTriple_pair {M : ModularFusionRing I} {i : I}
    (hi : M.IsSimpleCurrent i) {a x : I}
    (hai : M.fusion a (M.dual a) i = 1) (hax : M.fusion a (M.dual a) x = 1) :
    M.IsSpecialTriple a x i ∧ M.IsSpecialTriple a i x :=
  ⟨hi.isSpecialTriple hai hax, hi.isSpecialTriple_symm hai hax⟩

/-- Simple-current construction stated in terms of `N_{i, a}^a = 1`. -/
theorem IsSimpleCurrent.isSpecialTriple_of_fusion_self {M : ModularFusionRing I} {i : I}
    (hi : M.IsSimpleCurrent i) {a x : I}
    (hia : M.fusion i a a = 1) (hax : M.fusion a (M.dual a) x = 1) :
    M.IsSpecialTriple a x i ∧ M.IsSpecialTriple a i x :=
  hi.isSpecialTriple_pair ((M.fusion_self_eq_one_iff a i).mpr hia) hax

/-- For any simple label `a`, `(a, M.unit, M.unit)` is a special triple. -/
theorem isSpecialTriple_unit_right (M : ModularFusionRing I) (a : I) :
    M.IsSpecialTriple a M.unit M.unit :=
  M.isSimpleCurrent_unit.isSpecialTriple (by simp [M.fusion_dual]) (by simp [M.fusion_dual])

/-- Simp/grind equivalence for `M.IsSpecialTriple a M.unit M.unit`. -/
@[simp, grind =]
theorem isSpecialTriple_unit_right_iff (M : ModularFusionRing I) (a : I) :
    M.IsSpecialTriple a M.unit M.unit ↔ True :=
  iff_true_intro (M.isSpecialTriple_unit_right a)

/-- **Exhaustive characterization when `a` is a simple current**: if `a` is a simple current,
then `(a, x, i)` is a special triple if and only if `x = M.unit` and `i = M.unit`. -/
theorem IsSimpleCurrent.isSpecialTriple_iff_unit {M : ModularFusionRing I} {a : I}
    (ha : M.IsSimpleCurrent a) (x i : I) :
    M.IsSpecialTriple a x i ↔ x = M.unit ∧ i = M.unit := by
  have hself := (M.isSimpleCurrent_iff_fusion_selfDual a).mp ha
  constructor
  · intro h
    rw [isSpecialTriple_def] at h
    have hi : i = M.unit := by
      have h1 := h.1
      rw [hself i] at h1
      by_contra hne
      simp [hne] at h1
    have hx : x = M.unit := by
      have h2 := h.2.1
      rw [hself x] at h2
      by_contra hne
      simp [hne] at h2
    exact ⟨hx, hi⟩
  · rintro ⟨rfl, rfl⟩
    exact M.isSpecialTriple_unit_right a

/-- Specialization of `IsSimpleCurrent.isSpecialTriple_iff_unit` to `a = M.unit`. -/
@[simp, grind =]
theorem isSpecialTriple_unit_left_iff (M : ModularFusionRing I) (x i : I) :
    M.IsSpecialTriple M.unit x i ↔ x = M.unit ∧ i = M.unit :=
  M.isSimpleCurrent_unit.isSpecialTriple_iff_unit x i

end SimpleCurrentConstruction

section ConcreteWitnesses

private lemma sl2_dual_eq (k : ℕ) (j : sl2Alcove k) : (sl2ModularFusionRing k).dual j = j := rfl

private lemma sl2Four_fusion_eq (a b c : sl2Alcove 4) :
    (sl2ModularFusionRing 4).fusion a b c =
      if a.1 + b.1 + c.1 ≤ 8 ∧ Even (a.1 + b.1 + c.1) ∧
          a.1 ≤ b.1 + c.1 ∧ b.1 ≤ a.1 + c.1 ∧ c.1 ≤ a.1 + b.1 then 1 else 0 :=
  rfl

private lemma sl2Four_fusion_four_four (i : sl2Alcove 4) :
    (sl2ModularFusionRing 4).fusion 4 4 i = if i = 0 then 1 else 0 := by
  rw [sl2Four_fusion_eq]
  fin_cases i
  · simp [show Even (4 + 4 + 0) from ⟨4, rfl⟩]
  · simp
  · simp
  · simp
  · simp

private lemma sl2Four_fusion_two_two_two :
    (sl2ModularFusionRing 4).fusion 2 2 2 = 1 := by
  rw [sl2Four_fusion_eq]
  simp [show Even (2 + 2 + 2) from ⟨3, rfl⟩]

private lemma sl2Four_fusion_two_two_four :
    (sl2ModularFusionRing 4).fusion 2 2 4 = 1 := by
  rw [sl2Four_fusion_eq]
  simp [show Even (2 + 2 + 4) from ⟨4, rfl⟩]

/-- In `sl2ModularFusionRing 4` ($\mathrm{SU}(2)_4$), label `4` is a non-unit simple current. -/
theorem sl2Four_isSimpleCurrent_four :
    (sl2ModularFusionRing 4).IsSimpleCurrent (4 : sl2Alcove 4) := by
  rw [(sl2ModularFusionRing 4).isSimpleCurrent_iff_fusion_selfDual 4]
  intro i
  rw [sl2_dual_eq, sl2ModularFusionRing_unit]
  exact sl2Four_fusion_four_four i

/-- In `sl2ModularFusionRing 4` ($\mathrm{SU}(2)_4$), label `2` is not a simple current. -/
theorem sl2Four_not_isSimpleCurrent_two :
    ¬ (sl2ModularFusionRing 4).IsSimpleCurrent (2 : sl2Alcove 4) := by
  rw [(sl2ModularFusionRing 4).isSimpleCurrent_iff_fusion_selfDual 2]
  intro h
  have h2 := h 2
  rw [sl2_dual_eq, sl2ModularFusionRing_unit, sl2Four_fusion_two_two_two] at h2
  have hne : (2 : sl2Alcove 4) ≠ 0 := by decide
  simp [hne] at h2

/-- Positive non-simple-current witness on `sl2ModularFusionRing 4`: `(2, 2, 4)` is a special
triple where `4` is a non-unit simple current and `2` is not a simple current. -/
theorem sl2Four_isSpecialTriple_two_two_four :
    (sl2ModularFusionRing 4).IsSpecialTriple 2 2 4 :=
  sl2Four_isSimpleCurrent_four.isSpecialTriple
    (by rw [sl2_dual_eq]; exact sl2Four_fusion_two_two_four)
    (by rw [sl2_dual_eq]; exact sl2Four_fusion_two_two_two)

/-- Symmetric positive witness on `sl2ModularFusionRing 4`: `(2, 4, 2)` is a special triple. -/
theorem sl2Four_isSpecialTriple_two_four_two :
    (sl2ModularFusionRing 4).IsSpecialTriple 2 4 2 :=
  sl2Four_isSpecialTriple_two_two_four.symm

/-- Sharpness witness on `sl2ModularFusionRing 4`: although `N_{2, 2}^2 = 1`, `(2, 2, 2)` is not
a special triple (`Hom_4(2, 2, 2, 2) = 3 ≠ 1`). -/
theorem sl2Four_not_isSpecialTriple_two_two_two :
    ¬ (sl2ModularFusionRing 4).IsSpecialTriple 2 2 2 := by
  rw [(sl2ModularFusionRing 4).isSpecialTriple_iff 2 2 2]
  rintro ⟨_, _, _, _, hzero⟩
  have h4 := hzero 4 (by decide)
  rw [sl2_dual_eq, sl2Four_fusion_two_two_four] at h4
  norm_num at h4

/-- Positive bulk-invariant pair witness on `sl2ModularFusionRing 4`: `(4, 2)` is bulk invariant
despite `2` not being a simple current. -/
theorem sl2Four_isBulkInvariantPair_four_two :
    (sl2ModularFusionRing 4).IsBulkInvariantPair 4 2 :=
  sl2Four_isSimpleCurrent_four.isBulkInvariantPair_left 2

/-- Negative bulk-invariant pair witness on `sl2ModularFusionRing 4`: `(2, 2)` is not bulk
invariant. -/
theorem sl2Four_not_isBulkInvariantPair_two_two :
    ¬ (sl2ModularFusionRing 4).IsBulkInvariantPair 2 2 := by
  rw [(sl2ModularFusionRing 4).isBulkInvariantPair_iff_unique_common_selfDual 2 2]
  intro h
  have h2 := h 2 (by rw [sl2ModularFusionRing_unit]; decide)
  rw [sl2_dual_eq, sl2Four_fusion_two_two_two] at h2
  omega

private lemma kqd2_unit_eq : (kitaevQuantumDouble 2).unit = (0, 0) := rfl

private lemma kqd2_dual_eq (p : ZMod 2 × ZMod 2) : (kitaevQuantumDouble 2).dual p = -p := rfl

private lemma kqd2_fusion_eq (a b c : ZMod 2 × ZMod 2) :
    (kitaevQuantumDouble 2).fusion a b c = if a + b = c then 1 else 0 := rfl

/-- Every simple object of Kitaev's $\mathbb{Z}_2$ quantum double `kitaevQuantumDouble 2` is a
simple current. -/
theorem kitaevQuantumDouble_two_isSimpleCurrent (g : ZMod 2 × ZMod 2) :
    (kitaevQuantumDouble 2).IsSimpleCurrent g := by
  rw [(kitaevQuantumDouble 2).isSimpleCurrent_iff_fusion_selfDual g]
  intro i
  rw [kqd2_dual_eq, kqd2_fusion_eq, kqd2_unit_eq, add_neg_cancel, Prod.zero_eq_mk]
  simp only [eq_comm]

/-- Every pair of simple objects in `kitaevQuantumDouble 2` is a bulk invariant pair. -/
theorem kitaevQuantumDouble_two_isBulkInvariantPair (a d : ZMod 2 × ZMod 2) :
    (kitaevQuantumDouble 2).IsBulkInvariantPair a d :=
  (kitaevQuantumDouble_two_isSimpleCurrent a).isBulkInvariantPair_left d

/-- Exhaustive characterization of special triples in `kitaevQuantumDouble 2`: `(a, x, i)` is
special if and only if `x = (0, 0)` and `i = (0, 0)`. -/
theorem kitaevQuantumDouble_two_isSpecialTriple_iff (a x i : ZMod 2 × ZMod 2) :
    (kitaevQuantumDouble 2).IsSpecialTriple a x i ↔ x = (0, 0) ∧ i = (0, 0) :=
  (kitaevQuantumDouble_two_isSimpleCurrent a).isSpecialTriple_iff_unit x i

/-- Positive special triple witness on `kitaevQuantumDouble 2`: `((1, 0), (0, 0), (0, 0))` is a
special triple. -/
theorem kitaevQuantumDouble_two_isSpecialTriple_witness :
    (kitaevQuantumDouble 2).IsSpecialTriple (1, 0) (0, 0) (0, 0) :=
  (kitaevQuantumDouble_two_isSpecialTriple_iff (1, 0) (0, 0) (0, 0)).mpr ⟨rfl, rfl⟩

/-- Negative special triple witness on `kitaevQuantumDouble 2`: `((1, 0), (1, 0), (0, 0))` is not
a special triple. -/
theorem kitaevQuantumDouble_two_not_isSpecialTriple_witness :
    ¬ (kitaevQuantumDouble 2).IsSpecialTriple (1, 0) (1, 0) (0, 0) := by
  rw [kitaevQuantumDouble_two_isSpecialTriple_iff]
  decide

private lemma fib_unit_eq : fibonacci.unit = false := rfl

private lemma fib_dual_eq (b : Bool) : fibonacci.dual b = b := rfl

private lemma fib_fusion_eq (a b c : Bool) :
    fibonacci.fusion a b c = match a, b, c with
      | false, false, false | false, true, true | true, false, true
      | true, true, false | true, true, true => 1
      | _, _, _ => 0 := rfl

/-- In `ModularFusionRing.fibonacci`, the non-trivial object `true` (`τ`) is not a simple current.
-/
theorem fibonacci_not_isSimpleCurrent_true : ¬ fibonacci.IsSimpleCurrent true := by
  rw [fibonacci.isSimpleCurrent_iff_fusion_selfDual true]
  intro h
  have h1 := h true
  rw [fib_dual_eq, fib_fusion_eq, fib_unit_eq] at h1
  simp at h1

/-- Positive witness on `ModularFusionRing.fibonacci`: `(true, true, false)` is a special triple
with non-simple-current entries `a = true` and `x = true`. -/
theorem fibonacci_isSpecialTriple_true_true_false :
    fibonacci.IsSpecialTriple true true false := by
  rw [← fib_unit_eq]
  exact fibonacci.isSimpleCurrent_unit.isSpecialTriple
    (by rw [fib_dual_eq, fib_unit_eq, fib_fusion_eq])
    (by rw [fib_dual_eq, fib_fusion_eq])

/-- Sharpness witness on `ModularFusionRing.fibonacci`: although `N_{τ, τ}^τ = 1`, `(true, true,
true)` is not a special triple (`Hom_4(τ, τ, τ, τ) = 2 ≠ 1`). -/
theorem fibonacci_not_isSpecialTriple_true_true_true :
    ¬ fibonacci.IsSpecialTriple true true true := by
  rw [fibonacci.isSpecialTriple_iff true true true]
  rintro ⟨_, _, _, _, hzero⟩
  have h0 := hzero false (by decide)
  rw [fib_dual_eq, fib_fusion_eq] at h0
  simp at h0

/-- Negative bulk-invariant pair witness on `ModularFusionRing.fibonacci`: `(true, true)` is not
bulk invariant. -/
theorem fibonacci_not_isBulkInvariantPair_true_true :
    ¬ fibonacci.IsBulkInvariantPair true true := by
  rw [fibonacci.isBulkInvariantPair_iff_unique_common_selfDual true true]
  intro h
  have h1 := h true (by rw [fib_unit_eq]; decide)
  rw [fib_dual_eq, fib_fusion_eq] at h1
  simp at h1

end ConcreteWitnesses

end

end CategoryTheory.ModularFusionRing
