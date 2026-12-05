module

public import PaperLib.GroupTheory.BoundedCohomology.CommutatorLength
public import PaperLib.GroupTheory.BoundedCohomology.Comparison

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Bavard's Duality Theorem, Comparison Kernel Vanishing, and Free-Group Extremals

Bavard's 1991 Hahn–Banach duality theorem equating stable commutator length on `[G, G]` with the
normalized supremum over homogeneous quasimorphisms, extremal attainment, equivalence of
`scl_G ≡ 0` with bijectivity of `addHomToHQM G` and (for `G : Type`) `ker(comp^2) = ⊥`, vanishing
on discrete amenable groups, and exact extremal computation `scl_{F(α)}([a, b]) = 1 / 2` on
non-abelian free groups.

## Main declarations

- `Group.exists_extremal_homogeneousQuasimorphism_of_pos`,
  `Group.stableCommutatorLength_eq_sSup_defect_pos`,
  `Group.stableCommutatorLength_eq_half_sSup_defect_le_one`.
- `Group.IsHomogeneousQuasimorphism.forall_map_mul_iff_forall_commutator_eq_zero`,
  `Group.mem_range_addHomToHQM_iff_forall_commutator_eq_zero`,
  `Group.forall_stableCommutatorLength_eq_zero_iff`,
  `Group.forall_stableCommutatorLength_eq_zero_iff_bijective_addHomToHQM`,
  `Group.tfae_forall_stableCommutatorLength_eq_zero`,
  `Group.stableCommutatorLength_eq_zero_of_amenable`.
- `FreeGroup.isExtremal_quarter_homogenize_brooksCyclic`,
  `FreeGroup.stableCommutatorLength_commutatorElementSubgroup_of_ne`,
  `Group.exists_nontrivial_stableCommutatorLength_witnesses`.
-/

@[expose] public section

open Filter
open scoped commutatorElement

namespace Group

section BavardHelpers

private lemma exists_int_approx_of_real_rel {ι α : Type*} (gen : ι → α →₀ ℤ) (v₀ : α →₀ ℤ)
    (c : ι →₀ ℝ) {ε : ℝ} (hε : 0 < ε) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hrel : ∀ a : α, ∑ i ∈ c.support, c i * (gen i a : ℝ) = v₀ a) :
    ∃ (N : ℕ) (z : ι → ℤ), 1 ≤ N ∧
      (∑ i ∈ c.support, w i * ((z i).natAbs : ℝ)) ≤
        (N : ℝ) * ((∑ i ∈ c.support, w i * |c i|) + ε) ∧
      ∑ i ∈ c.support, z i • gen i = (N : ℤ) • v₀ := by
  classical
  let s := c.support
  let U : Submodule ℚ ℝ := Submodule.span ℚ (insert (1 : ℝ) ((s.image c) : Set ℝ))
  have : FiniteDimensional ℚ U := Module.Finite.span_of_finite ℚ ((s.image c).finite_toSet.insert 1)
  let u1 : U := ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩
  have hli : LinearIndepOn ℚ id ({u1} : Set U) := by
    rw [linearIndepOn_singleton_iff]; exact fun h ↦ one_ne_zero (congrArg Subtype.val h)
  let B := Module.Basis.extend hli
  let : Fintype (hli.extend (Set.subset_univ _)) := FiniteDimensional.fintypeBasisIndex B
  let uc : ι → U := fun i ↦ ⟨c i, if hi : i ∈ s then Submodule.subset_span
    (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
    else by rw [Finsupp.notMem_support_iff.mp hi]; exact U.zero_mem⟩
  let M : ℝ := 1 + ∑ i ∈ s, ∑ b, |(B.repr (uc i) b : ℝ)|
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hδ : 0 < ε / M := div_pos hε hM
  choose f hf1 hf2 using fun b : hli.extend (Set.subset_univ _) ↦
    show ∃ q : ℚ, (b.1 = u1 → q = 1) ∧ |(q : ℝ) - (b.1 : ℝ)| ≤ ε / M by
      by_cases hb : b.1 = u1
      · exact ⟨1, fun _ ↦ rfl, by rw [hb]; change |((1 : ℚ) : ℝ) - 1| ≤ ε / M; simp [hδ.le]⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (show (b.1 : ℝ) - ε / M < (b.1 : ℝ) + ε / M by linarith)
        exact ⟨q, fun h ↦ (hb h).elim, (abs_lt.mpr ⟨by linarith, by linarith⟩).le⟩
  let L : U →ₗ[ℚ] ℚ := B.constr ℚ f
  have hL1 : L u1 = 1 := by
    let idx1 : hli.extend (Set.subset_univ _) := ⟨u1, hli.subset_extend _ (Set.mem_singleton u1)⟩
    rw [show u1 = B idx1 from (Module.Basis.extend_apply_self hli idx1).symm,
      Module.Basis.constr_basis]; exact hf1 idx1 rfl
  let q : ι → ℚ := fun i ↦ L (uc i)
  let N : ℕ := ∏ i ∈ s, (q i).den
  have hN : 0 < N := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let z : ι → ℤ := fun i ↦ ((N : ℚ) * q i).num
  have hz : ∀ i ∈ s, (z i : ℚ) = (N : ℚ) * q i := fun i hi ↦ by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) hi
    have hmul : (N : ℚ) * q i = ((k : ℤ) * (q i).num : ℤ) := by
      rw [show N = (q i).den * k from hk, Nat.cast_mul, mul_comm ((q i).den : ℚ),
        mul_assoc, Rat.den_mul_eq_num]; push_cast; ring
    dsimp only [z]; rw [hmul, Rat.num_intCast]
  refine ⟨N, z, hN, ?_, Finsupp.ext fun a ↦ ?_⟩
  · have hterm : ∀ i ∈ s, w i * ((z i).natAbs : ℝ) ≤
        (N : ℝ) * (w i * |c i| + (∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M)) := fun i hi ↦ by
      have hrepr : uc i = ∑ b, B.repr (uc i) b • B b := (B.sum_repr (uc i)).symm
      have hq_err : |(q i : ℝ) - c i| ≤ (∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M) := by
        have hL_eq : q i = ∑ b, B.repr (uc i) b * f b := by
          change L (uc i) = _; conv_lhs => rw [hrepr]
          simp [L, smul_eq_mul]
        have hx_eq : c i = ∑ b, (B.repr (uc i) b : ℝ) * ((B b : U) : ℝ) :=
          (congrArg U.subtype hrepr).trans ((map_sum U.subtype _ _).trans
            (Finset.sum_congr rfl fun b _ ↦ by simp [Rat.smul_def]))
        rw [hL_eq, hx_eq, Rat.cast_sum]
        simp only [Rat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub]
        refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_eq (Finset.sum_mul _ _ _).symm
        exact Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, Module.Basis.extend_apply_self]
          exact mul_le_mul_of_nonneg_left (hf2 b) (abs_nonneg _)
      have hq_le : |(q i : ℝ)| ≤ |c i| + (∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M) := by
        have htri := abs_add_le ((q i : ℝ) - c i) (c i); rw [sub_add_cancel] at htri; linarith
      have hw_err : w i * ((∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M)) ≤
          1 * ((∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M)) :=
        mul_le_mul_of_nonneg_right (hw i).2
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hδ.le)
      have hcr : ((z i : ℤ) : ℝ) = (N : ℝ) * (q i : ℝ) := by exact_mod_cast hz i hi
      rw [show ((z i).natAbs : ℝ) = |((z i : ℤ) : ℝ)| by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], hcr, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg N), mul_left_comm (w i) (N : ℝ)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hq_le (hw i).1).trans (by linarith)) (Nat.cast_nonneg N)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hδ.le).trans_eq
        (mul_div_cancel₀ ε hM.ne'))) (Nat.cast_nonneg N)
  · simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    apply Int.cast_injective (α := ℚ)
    have hU : (∑ i ∈ s, gen i a • uc i) = v₀ a • u1 := Subtype.ext (by
      change U.subtype (∑ i ∈ s, gen i a • uc i) = U.subtype (v₀ a • u1)
      rw [map_sum, map_zsmul, show U.subtype u1 = 1 from rfl, zsmul_eq_mul, mul_one, ← hrel a]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [uc, mul_comm])
    have hN_eq := congrArg ((N : ℚ) * L ·) hU
    simp only [map_sum, map_zsmul, zsmul_eq_mul, hL1, mul_one, Finset.mul_sum] at hN_eq
    push_cast; exact (Finset.sum_congr rfl fun i hi ↦ by rw [hz i hi]; ring).trans hN_eq

private noncomputable def wordAb {α : Type*} : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun x ↦ Multiplicative.ofAdd (Finsupp.single x 1)

private lemma mem_commutator_freeGroup_of_wordAb_eq_one {α : Type*} {w : FreeGroup α}
    (hw : Multiplicative.toAdd (wordAb w) = 0) : w ∈ commutator (FreeGroup α) := by
  let f : (α →₀ ℤ) →+ Additive (Group.Abelianization (FreeGroup α)) :=
    Finsupp.liftAddHom fun x ↦
      zmultiplesHom _ (Additive.ofMul (Group.Abelianization.of (FreeGroup.of x)))
  have hcomp : ∀ v : FreeGroup α,
      Additive.toMul (f (Multiplicative.toAdd (wordAb v))) = Group.Abelianization.of v := fun v ↦ by
    induction v using FreeGroup.induction_on with
    | one => simp [wordAb]
    | of x => simp [f, wordAb]
    | inv_of x ih => rw [map_inv, toAdd_inv, map_neg, toMul_neg, ih, map_inv]
    | mul u v ihu ihv => rw [map_mul, toAdd_mul, map_add, toMul_add, ihu, ihv, map_mul]
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← hcomp w, hw]; simp

private lemma toAdd_wordAb_list_prod {α ι : Type*} (l : List ι) (f : ι → FreeGroup α) :
    Multiplicative.toAdd (wordAb (l.map f).prod) =
      (l.map fun i ↦ Multiplicative.toAdd (wordAb (f i))).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, ih, List.map_cons, List.sum_cons]

private lemma cast_single_eq {α : Type*} (a z : α) (c : ℤ) :
    (Finsupp.single a c z : ℝ) = Finsupp.single a (c : ℝ) z := by by_cases h : a = z <;> simp [h]

private noncomputable def chainBarNorm {α β : Type*} (ξ : (α ⊕ β) →₀ ℝ) : ℝ :=
  ξ.sum fun i v ↦ if i.isLeft then |v| else 0

private lemma chainBarNorm_nonneg {α β : Type*} (ξ : (α ⊕ β) →₀ ℝ) : 0 ≤ chainBarNorm ξ :=
  Finset.sum_nonneg fun i _ ↦ by cases i <;> simp [abs_nonneg]

private lemma chainBarNorm_add_le {α β : Type*} (ξ₁ ξ₂ : (α ⊕ β) →₀ ℝ) :
    chainBarNorm (ξ₁ + ξ₂) ≤ chainBarNorm ξ₁ + chainBarNorm ξ₂ := by
  classical
  let s := ξ₁.support ∪ ξ₂.support
  have hsub : ∀ ξ : (α ⊕ β) →₀ ℝ, ξ.support ⊆ s →
      chainBarNorm ξ = ∑ i ∈ s, if i.isLeft then |ξ i| else 0 := fun ξ hs ↦
    Finsupp.sum_of_support_subset ξ hs _ fun i _ ↦ by simp
  rw [hsub _ Finsupp.support_add, hsub _ Finset.subset_union_left, hsub _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by cases i <;> simp [abs_add_le]

private lemma chainBarNorm_smul {α β : Type*} (c : ℝ) (ξ : (α ⊕ β) →₀ ℝ) :
    chainBarNorm (c • ξ) = |c| * chainBarNorm ξ := by
  classical
  rw [chainBarNorm, Finsupp.sum_of_support_subset (c • ξ) Finsupp.support_smul _ (by simp),
    chainBarNorm, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [abs_mul]

private lemma chainBarNorm_neg {α β : Type*} (ξ : (α ⊕ β) →₀ ℝ) :
    chainBarNorm (-ξ) = chainBarNorm ξ := by simpa using chainBarNorm_smul (-1) ξ

private lemma chainBarNorm_single {α β : Type*} (i : α ⊕ β) (c : ℝ) :
    chainBarNorm (Finsupp.single i c) = if i.isLeft then |c| else 0 :=
  Finsupp.sum_single_index (by simp)

end BavardHelpers

section BavardDuality
variable {G : Type*} [Group G]

private noncomputable def chainGenInt : (G × G) ⊕ (G × ℤ) → G →₀ ℤ
  | Sum.inl p => Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1
  | Sum.inr (u, k) => k • Finsupp.single u 1 - Finsupp.single (u ^ k) 1

private noncomputable def chainGenReal (i : (G × G) ⊕ (G × ℤ)) : G →₀ ℝ :=
  (chainGenInt i).mapRange Int.cast Int.cast_zero

private noncomputable def chainLin : (((G × G) ⊕ (G × ℤ)) →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) :=
  Finsupp.linearCombination ℝ chainGenReal

private lemma chainGenReal_inl (x y : G) : chainGenReal (Sum.inl (x, y)) =
    Finsupp.single y (1 : ℝ) - Finsupp.single (x * y) 1 + Finsupp.single x 1 := by
  ext z; simp [chainGenReal, chainGenInt, cast_single_eq]

private lemma chainGenReal_pow (u : G) (k : ℤ) :
    chainGenReal (Sum.inr (u, k)) = (k : ℝ) • Finsupp.single u 1 - Finsupp.single (u ^ k) 1 := by
  ext z; simp [chainGenReal, chainGenInt, cast_single_eq]

private lemma single_commutator_mem_range_chainLin (g : commutator G) :
    Finsupp.single (g : G) (1 : ℝ) ∈ LinearMap.range (chainLin (G := G)) := by
  let R := LinearMap.range (chainLin (G := G))
  have hgen : ∀ i, chainGenReal i ∈ R := fun i ↦ ⟨Finsupp.single i 1, by simp [chainLin]⟩
  have h1 : ∀ w ∈ commutator G, Finsupp.single w (1 : ℝ) ∈ R := fun w hw ↦ by
    rw [commutator_eq_closure] at hw
    induction hw using Subgroup.closure_induction with
    | one => simpa [chainGenReal_pow] using R.neg_mem (hgen (Sum.inr (1, 0)))
    | mul u v _ _ ihu ihv =>
      rw [show Finsupp.single (u * v) (1 : ℝ) =
          Finsupp.single u 1 + Finsupp.single v 1 - chainGenReal (Sum.inl (u, v)) by
        rw [chainGenReal_inl]; ext; simp; ring]
      exact R.sub_mem (R.add_mem ihu ihv) (hgen _)
    | inv u _ ihu =>
      simpa [chainGenReal_pow] using R.sub_mem (R.neg_mem ihu) (hgen (Sum.inr (u, -1)))
    | mem _ hx =>
      rcases hx with ⟨x, y, rfl⟩
      have hxy : (x * y) * (x⁻¹ * y⁻¹) = ⁅x, y⁆ := by rw [commutatorElement_def]; group
      rw [show Finsupp.single ⁅x, y⁆ (1 : ℝ) = -(chainGenReal (Sum.inl (x * y, x⁻¹ * y⁻¹)) +
          chainGenReal (Sum.inl (x, y)) + chainGenReal (Sum.inl (x⁻¹, y⁻¹)) +
          chainGenReal (Sum.inr (x, -1)) + chainGenReal (Sum.inr (y, -1))) by
        simp only [chainGenReal_inl, chainGenReal_pow, hxy, zpow_neg_one, Int.cast_neg,
          Int.cast_one, neg_smul, one_smul]; ext; simp; ring]
      exact R.neg_mem (R.add_mem (R.add_mem (R.add_mem (R.add_mem (hgen _) (hgen _)) (hgen _))
        (hgen _)) (hgen _))
  exact h1 g.1 g.2

private def chainGenWord : (G × G) ⊕ (G × ℤ) → FreeGroup G
  | Sum.inl p => FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
  | Sum.inr (u, k) => FreeGroup.of u ^ k * (FreeGroup.of (u ^ k))⁻¹

private lemma toAdd_wordAb_chainGenWord (i : (G × G) ⊕ (G × ℤ)) :
    Multiplicative.toAdd (wordAb (chainGenWord i)) = chainGenInt i := by
  rcases i with p | ⟨u, k⟩
  · simp only [chainGenWord, map_mul, map_inv, wordAb, FreeGroup.lift_apply_of, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, chainGenInt]; abel
  · simp only [chainGenWord, map_mul, map_zpow, map_inv, wordAb, FreeGroup.lift_apply_of,
      toAdd_mul, toAdd_zpow, toAdd_inv, chainGenInt, sub_eq_add_neg]; rfl

private lemma commutatorLength_zpow_le (u : commutator G) (c : ℤ) :
    commutatorLength (u ^ c) ≤ c.natAbs * commutatorLength u := by
  have hnat : ∀ n : ℕ, commutatorLength (u ^ n) ≤ n * commutatorLength u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul, Nat.add_comm]
      exact (commutatorLength_mul_le _ _).trans (Nat.add_le_add le_rfl ih)
  cases c with
  | ofNat n => simpa using hnat n
  | negSucc n => rw [zpow_negSucc, commutatorLength_inv]; exact hnat (n + 1)

private lemma exists_comm_of_chainGenWord_list (m : ℕ) (l : List ((G × G) ⊕ (G × ℤ)))
    (z : (G × G) ⊕ (G × ℤ) → ℤ) :
    ∃ w : commutator G, commutatorLength w ≤
        (l.map fun i ↦ if i.isLeft then (z i).natAbs else 0).sum * (m + 1) ∧
      FreeGroup.lift (fun x : G ↦ x ^ (2 * m + 1))
        (l.map fun i ↦ chainGenWord i ^ z i).prod = (w : G) := by
  let P := 2 * m + 1
  let ev : FreeGroup G →* G := FreeGroup.lift fun x ↦ x ^ P
  have hsingle : ∀ i : (G × G) ⊕ (G × ℤ), ∃ w : commutator G,
      commutatorLength w ≤ (if i.isLeft then (z i).natAbs else 0) * (m + 1) ∧
      ev (chainGenWord i ^ z i) = (w : G) := fun i ↦ by
    rcases i with p | ⟨u, k⟩
    · have hcol := mul_odd_pow_eq_oddPowCollect p.1 p.2 m; rw [zpow_neg, zpow_natCast] at hcol
      let u_comm : commutator G := conjCommutator (p.1 ^ P)
        (commutatorElementSubgroup (p.2 ^ P) ((p.1 ^ m)⁻¹)) * (oddPowCollect p.1 p.2 m)⁻¹
      have hu_coe : ev (chainGenWord (Sum.inl p)) = (u_comm : G) := by
        simp only [ev, chainGenWord, map_mul, map_inv, FreeGroup.lift_apply_of, u_comm,
          Subgroup.coe_mul, Subgroup.coe_inv, coe_conjCommutator, coe_commutatorElementSubgroup]
        rw [show P = 2 * m + 1 from rfl, hcol, commutatorElement_def]; group
      have hu_le : commutatorLength u_comm ≤ m + 1 := (commutatorLength_mul_le _ _).trans (by
        rw [commutatorLength_conj, commutatorLength_inv, Nat.add_comm m 1]
        exact Nat.add_le_add (commutatorLength_commutatorElementSubgroup_le _ _)
          (commutatorLength_oddPowCollect_le _ _ m))
      exact ⟨u_comm ^ z (Sum.inl p), (commutatorLength_zpow_le u_comm _).trans
        (Nat.mul_le_mul_left _ hu_le), by rw [map_zpow, hu_coe, Subgroup.coe_zpow]⟩
    · refine ⟨1, by simp, ?_⟩
      simp only [ev, chainGenWord, map_zpow, map_mul, map_inv, FreeGroup.lift_apply_of,
        Subgroup.coe_one, ← zpow_natCast]; group
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨w₁, hw₁_len, hw₁_eq⟩ := hsingle i; obtain ⟨w₂, hw₂_len, hw₂_eq⟩ := ih
    exact ⟨w₁ * w₂, by simp only [List.map_cons, List.sum_cons, Nat.add_mul]; exact
      (commutatorLength_mul_le w₁ w₂).trans (Nat.add_le_add hw₁_len hw₂_len),
      by rw [List.map_cons, List.prod_cons, map_mul, hw₁_eq, hw₂_eq, Subgroup.coe_mul]⟩

private lemma two_mul_stableCommutatorLength_le_chainBarNorm (g : commutator G)
    (ξ : ((G × G) ⊕ (G × ℤ)) →₀ ℝ) (hξ : chainLin ξ = Finsupp.single (g : G) 1) :
    2 * stableCommutatorLength g ≤ chainBarNorm ξ := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hrel : ∀ x : G, ∑ i ∈ ξ.support, ξ i * (chainGenInt i x : ℝ) =
      Finsupp.single (g : G) (1 : ℤ) x := fun x ↦ by
    have hpt := DFunLike.congr_fun hξ x
    rw [chainLin, Finsupp.linearCombination_apply, Finsupp.sum_apply] at hpt
    rw [cast_single_eq, Int.cast_one, ← hpt]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [chainGenReal]
  let w_ind : (G × G) ⊕ (G × ℤ) → ℝ := fun i ↦ if i.isLeft then 1 else 0
  obtain ⟨N, z, hN1, hT_le, hcoeff⟩ := exists_int_approx_of_real_rel
    chainGenInt (Finsupp.single (g : G) 1) ξ hε w_ind (fun i ↦ by cases i <;> simp [w_ind]) hrel
  let l := ξ.support.toList
  let T : ℕ := (l.map fun i ↦ if i.isLeft then (z i).natAbs else 0).sum
  have hT_eq : (T : ℝ) = ∑ i ∈ ξ.support, w_ind i * ((z i).natAbs : ℝ) := by
    rw [show T = ∑ i ∈ ξ.support, (if i.isLeft then (z i).natAbs else 0) by
      dsimp only [T, l]; rw [← Finset.sum_map_toList], Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [w_ind]
  have hw_norm : ∑ i ∈ ξ.support, w_ind i * |ξ i| = chainBarNorm ξ :=
    Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [w_ind]
  let W_tot : FreeGroup G :=
    (l.map fun i ↦ chainGenWord i ^ z i).prod * (FreeGroup.of (g : G) ^ N)⁻¹
  have hW_mem : W_tot ∈ commutator (FreeGroup G) := mem_commutator_freeGroup_of_wordAb_eq_one (by
    simp only [W_tot, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow,
      toAdd_wordAb_list_prod, map_zpow, toAdd_zpow, toAdd_wordAb_chainGenWord, l,
      Finset.sum_map_toList, hcoeff]; simp [wordAb])
  let w_free : commutator (FreeGroup G) := ⟨W_tot, hW_mem⟩
  let C₀ : ℕ := T + commutatorLength w_free
  have hcl_bound : ∀ m : ℕ, commutatorLength (g ^ (N * (2 * m + 1))) ≤ T * m + C₀ := fun m ↦ by
    let P := 2 * m + 1
    let ev : FreeGroup G →* G := FreeGroup.lift fun x ↦ x ^ P
    obtain ⟨w_gen, hw_len, hw_eval⟩ := exists_comm_of_chainGenWord_list m l z
    have hev : ev (l.map fun i ↦ chainGenWord i ^ z i).prod = (w_gen : G) := hw_eval
    have hfac_g : g ^ (N * P) = (mapCommutator ev w_free)⁻¹ * w_gen := by
      ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_mapCommutator, w_free, W_tot,
        map_mul, map_inv, map_pow, hev, ev, FreeGroup.lift_apply_of, Subgroup.coe_pow, ← pow_mul,
        mul_comm N P]; group
    have hsum_le : commutatorLength ((mapCommutator ev w_free)⁻¹ * w_gen) ≤
        commutatorLength w_free + T * (m + 1) :=
      (commutatorLength_mul_le _ _).trans (by
        rw [commutatorLength_inv]
        exact Nat.add_le_add (commutatorLength_mapCommutator_le ev w_free) hw_len)
    rw [hfac_g]; rw [Nat.mul_add, Nat.mul_one] at hsum_le; dsimp only [C₀]; omega
  have hN_pos : 0 < (N : ℝ) := by positivity
  have h2scl_le : 2 * stableCommutatorLength g ≤ (T : ℝ) / (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (stableCommutatorLength_le_of_odd_pow_bound hN1 hcl_bound)
      zero_le_two).trans_eq (by field_simp [hN_pos.ne'])
  exact h2scl_le.trans (by rw [div_le_iff₀ hN_pos, mul_comm, hT_eq, ← hw_norm]; exact hT_le)

/-- Extremal attainment in Bavard's duality theorem: whenever `0 < stableCommutatorLength g`,
some `φ ∈ HQM(G)` has `quasimorphismDefect φ = 1` and `φ g = 2 * stableCommutatorLength g`. -/
theorem exists_extremal_homogeneousQuasimorphism_of_pos {g : commutator G}
    (hpos : 0 < stableCommutatorLength g) :
    ∃ φ : G → ℝ, IsHomogeneousQuasimorphism φ ∧
      quasimorphismDefect φ = 1 ∧ φ g = 2 * stableCommutatorLength g := by
  let v : ℝ := 2 * stableCommutatorLength g
  have hv_pos : 0 < v := by positivity
  let eg : G →₀ ℝ := Finsupp.single (g : G) 1
  let f₀ : (((G × G) ⊕ (G × ℤ)) →₀ ℝ) →ₗ.[ℝ] ℝ :=
    { domain := Submodule.comap (chainLin (G := G)) (ℝ ∙ eg)
      toFun := (Finsupp.lapply (g : G) ∘ₗ (v • LinearMap.id)).comp
        ((chainLin (G := G)).comp (Submodule.subtype _)) }
  have hf₀_apply : ∀ (ξ) (h : ξ ∈ f₀.domain), f₀ ⟨ξ, h⟩ = v * chainLin ξ (g : G) := fun _ _ ↦ rfl
  have hf₀_le : ∀ x : f₀.domain, f₀ x ≤ chainBarNorm x.1 := by
    rintro ⟨ξ, hx⟩; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    rw [hf₀_apply, show v * chainLin ξ (g : G) = c * v by rw [← hc]; simp [eg, mul_comm]]
    rcases lt_or_ge 0 c with hc_pos | hc_nonpos
    · have h2 := two_mul_stableCommutatorLength_le_chainBarNorm g (c⁻¹ • ξ)
        (by rw [map_smul, ← hc, inv_smul_smul₀ hc_pos.ne'])
      rw [chainBarNorm_smul, abs_of_pos (inv_pos.mpr hc_pos)] at h2
      exact (mul_le_mul_of_nonneg_left h2 hc_pos.le).trans_eq (mul_inv_cancel_left₀ hc_pos.ne' _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hc_nonpos hv_pos.le).trans (chainBarNorm_nonneg ξ)
  obtain ⟨Λ, hΛ_eq, hΛ_le⟩ := exists_extension_of_le_sublinear f₀ chainBarNorm
    (fun c hc ξ ↦ (chainBarNorm_smul c ξ).trans (by rw [abs_of_pos hc])) chainBarNorm_add_le hf₀_le
  have hker : ∀ ξ, chainLin ξ = 0 → Λ ξ = 0 := fun ξ h0 ↦ by
    have hdom : ξ ∈ f₀.domain := Submodule.mem_comap.mpr (h0.symm ▸ Submodule.zero_mem _)
    rw [hΛ_eq ⟨ξ, hdom⟩, hf₀_apply, h0]; simp
  let Λ_range : LinearMap.range (chainLin (G := G)) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ Λ w.2.choose
      map_add' := fun x y ↦ by
        have hz : chainLin ((x + y).2.choose - (x.2.choose + y.2.choose)) = 0 := by
          rw [map_sub, map_add, (x + y).2.choose_spec, x.2.choose_spec, y.2.choose_spec,
            Submodule.coe_add, sub_self]
        linarith [hker _ hz, map_sub Λ (x + y).2.choose (x.2.choose + y.2.choose),
          map_add Λ x.2.choose y.2.choose]
      map_smul' := fun c x ↦ by
        have hz : chainLin ((c • x).2.choose - c • x.2.choose) = 0 := by
          rw [map_sub, map_smul, (c • x).2.choose_spec, x.2.choose_spec, SetLike.val_smul, sub_self]
        have hsm := map_smul Λ c x.2.choose; rw [smul_eq_mul] at hsm
        simp only [RingHom.id_apply, smul_eq_mul]
        linarith [hker _ hz, map_sub Λ (c • x).2.choose (c • x.2.choose), hsm] }
  obtain ⟨Λ_ext, hΛ_ext⟩ := Λ_range.exists_extend
  have heval_chain : ∀ ξ, Λ_ext (chainLin ξ) = Λ ξ := fun ξ ↦ by
    let w : LinearMap.range (chainLin (G := G)) := ⟨chainLin ξ, ⟨ξ, rfl⟩⟩
    have h1 : Λ_ext (chainLin ξ) = Λ w.2.choose := DFunLike.congr_fun hΛ_ext w
    have h2 : chainLin (w.2.choose - ξ) = 0 := by rw [map_sub, w.2.choose_spec, sub_self]
    linarith [h1, hker _ h2, map_sub Λ w.2.choose ξ]
  have hΛ_abs : ∀ ξ, |Λ ξ| ≤ chainBarNorm ξ := fun ξ ↦
    abs_le.mpr ⟨by have h := hΛ_le (-ξ); rw [map_neg, chainBarNorm_neg] at h; linarith, hΛ_le ξ⟩
  let φ : G → ℝ := fun u ↦ Λ_ext (Finsupp.single u 1)
  have hqm1 : IsQuasimorphismWith 1 φ := ⟨zero_le_one, fun x y ↦ by
    let ξxy : ((G × G) ⊕ (G × ℤ)) →₀ ℝ := Finsupp.single (Sum.inl (x, y)) 1
    have hb : |Λ ξxy| ≤ 1 := (hΛ_abs ξxy).trans_eq (by simp [ξxy, chainBarNorm_single])
    rw [← heval_chain ξxy,
      show chainLin ξxy = chainGenReal (Sum.inl (x, y)) by simp [ξxy, chainLin],
      chainGenReal_inl, map_add, map_sub] at hb; dsimp only [φ]
    rwa [show |Λ_ext (Finsupp.single (x * y) 1) - Λ_ext (Finsupp.single x 1) -
        Λ_ext (Finsupp.single y 1)| = |Λ_ext (Finsupp.single y 1) -
        Λ_ext (Finsupp.single (x * y) 1) + Λ_ext (Finsupp.single x 1)| by
      rw [← abs_neg]; congr 1; ring]⟩
  have hhomog : IsPowerHomogeneous φ := isPowerHomogeneous_iff.mpr fun u k ↦ by
    let ξuk : ((G × G) ⊕ (G × ℤ)) →₀ ℝ := Finsupp.single (Sum.inr (u, k)) 1
    have hb : Λ ξuk = 0 := abs_nonpos_iff.mp
      ((hΛ_abs ξuk).trans_eq (by simp [ξuk, chainBarNorm_single]))
    rw [← heval_chain ξuk,
      show chainLin ξuk = chainGenReal (Sum.inr (u, k)) by simp [ξuk, chainLin],
      chainGenReal_pow, map_sub, map_smul, smul_eq_mul] at hb; dsimp only [φ]; linarith
  have hφ : IsHomogeneousQuasimorphism φ :=
    isHomogeneousQuasimorphism_iff.mpr ⟨hqm1.isQuasimorphism, hhomog⟩
  obtain ⟨ξ₀, hξ₀⟩ := single_commutator_mem_range_chainLin g
  have hdom : ξ₀ ∈ f₀.domain :=
    Submodule.mem_comap.mpr (hξ₀.symm ▸ Submodule.mem_span_singleton_self eg)
  have hφg : φ g = v := by
    dsimp only [φ]; rw [← hξ₀, heval_chain, hΛ_eq ⟨ξ₀, hdom⟩, hf₀_apply, hξ₀]; simp
  have hD_le : quasimorphismDefect φ ≤ 1 :=
    (hqm1.isQuasimorphism.quasimorphismDefect_le_iff zero_le_one).mpr hqm1
  have hb := hφ.abs_map_le_two_mul_stableCommutatorLength g; rw [hφg, abs_of_pos hv_pos] at hb
  exact ⟨φ, hφ, le_antisymm hD_le (by dsimp [v] at hb; nlinarith), hφg⟩

private lemma zero_mem_hqm_defect_le_one :
    (0 : G → ℝ) ∈ {φ | IsHomogeneousQuasimorphism φ ∧ quasimorphismDefect φ ≤ 1} :=
  ⟨(homogeneousQuasimorphismSubmodule G).zero_mem,
    ((quasimorphismSubmodule G).zero_mem.quasimorphismDefect_eq_zero_iff.mpr
      fun _ _ ↦ by simp).le.trans zero_le_one⟩

/-- Bavard's duality theorem (homogeneous defect-normalized form):
`stableCommutatorLength g = sup_{φ ∈ HQM(G), def(φ) > 0} |φ g| / (2 * def(φ))`. -/
theorem stableCommutatorLength_eq_sSup_defect_pos (g : commutator G) :
    stableCommutatorLength g =
      sSup ((fun φ : G → ℝ ↦ |φ g| / (2 * quasimorphismDefect φ)) ''
        {φ | IsHomogeneousQuasimorphism φ ∧ 0 < quasimorphismDefect φ}) := by
  let S := (fun φ : G → ℝ ↦ |φ g| / (2 * quasimorphismDefect φ)) ''
    {φ | IsHomogeneousQuasimorphism φ ∧ 0 < quasimorphismDefect φ}
  change stableCommutatorLength g = sSup S
  have hup : ∀ x ∈ S, x ≤ stableCommutatorLength g := by
    rintro _ ⟨φ, ⟨hφ, hD⟩, rfl⟩
    rw [div_le_iff₀ (by positivity), mul_comm]; exact hφ.abs_map_le_two_mul_stableCommutatorLength g
  have hbdd : BddAbove S := ⟨stableCommutatorLength g, hup⟩
  rcases eq_or_lt_of_le (stableCommutatorLength_nonneg g) with h0 | hpos
  · rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [← h0, hemp, Real.sSup_empty]
    · rcases hne with ⟨_, ⟨φ, ⟨hφ, hD⟩, rfl⟩⟩
      refine le_antisymm ?_ (csSup_le ⟨_, ⟨φ, ⟨hφ, hD⟩, rfl⟩⟩ hup); rw [← h0]
      exact (show 0 ≤ |φ g| / (2 * quasimorphismDefect φ) by positivity).trans
        (le_csSup hbdd ⟨φ, ⟨hφ, hD⟩, rfl⟩)
  · obtain ⟨φ, hφ, hD1, hval⟩ := exists_extremal_homogeneousQuasimorphism_of_pos hpos
    refine le_antisymm ?_ (csSup_le ⟨_, ⟨φ, ⟨hφ, by linarith⟩, rfl⟩⟩ hup)
    refine (le_csSup hbdd ⟨φ, ⟨hφ, by linarith⟩, rfl⟩).trans' (le_of_eq ?_)
    dsimp only; rw [hval, abs_of_pos (by positivity), hD1]; ring

/-- Bavard's duality theorem (unit-defect ball form):
`stableCommutatorLength g = (1 / 2) * sup_{φ ∈ HQM(G), def(φ) ≤ 1} |φ g|`. -/
theorem stableCommutatorLength_eq_half_sSup_defect_le_one (g : commutator G) :
    stableCommutatorLength g =
      (1 / 2 : ℝ) * sSup ((fun φ : G → ℝ ↦ |φ g|) ''
        {φ | IsHomogeneousQuasimorphism φ ∧ quasimorphismDefect φ ≤ 1}) := by
  let S := (fun φ : G → ℝ ↦ |φ g|) '' {φ | IsHomogeneousQuasimorphism φ ∧ quasimorphismDefect φ ≤ 1}
  change stableCommutatorLength g = (1 / 2 : ℝ) * sSup S
  have hne : S.Nonempty := ⟨0, 0, zero_mem_hqm_defect_le_one, by simp⟩
  have hup : ∀ x ∈ S, x ≤ 2 * stableCommutatorLength g := by
    rintro _ ⟨ψ, ⟨hψ, hD⟩, rfl⟩
    exact (hψ.abs_map_le_two_mul_stableCommutatorLength g).trans
      ((mul_le_mul_of_nonneg_right (c := 2 * 1) (by linarith)
        (stableCommutatorLength_nonneg g)).trans_eq (by ring))
  have hbdd : BddAbove S := ⟨2 * stableCommutatorLength g, hup⟩
  rcases eq_or_lt_of_le (stableCommutatorLength_nonneg g) with h0 | hpos
  · have hs0 : sSup S = 0 := le_antisymm ((csSup_le hne hup).trans_eq (by rw [← h0, mul_zero]))
      (le_csSup hbdd ⟨0, zero_mem_hqm_defect_le_one, by simp⟩)
    rw [← h0, hs0, mul_zero]
  · obtain ⟨φ, hφ, hD1, hval⟩ := exists_extremal_homogeneousQuasimorphism_of_pos hpos
    have hs : sSup S = 2 * stableCommutatorLength g := le_antisymm (csSup_le hne hup)
      (le_csSup hbdd ⟨φ, ⟨hφ, hD1.le⟩, by dsimp only; rw [hval, abs_of_pos (by positivity)]⟩)
    rw [hs]; ring

private lemma mul_pow_inv_pow_mem_commutator (x y : G) (n : ℕ) :
    (x * y) ^ n * (y ^ n)⁻¹ * (x ^ n)⁻¹ ∈ commutator G := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (x * y) ^ (n + 1) * (y ^ (n + 1))⁻¹ * (x ^ (n + 1))⁻¹ =
        ((x * y) ^ n * (y ^ n)⁻¹ * (x ^ n)⁻¹) * (x ^ n * ⁅y ^ n, x⁆ * (x ^ n)⁻¹) by
      rw [pow_succ, pow_succ, pow_succ, commutatorElement_def]; group]
    exact Subgroup.mul_mem _ ih ((inferInstance : (commutator G).Normal).conj_mem _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) _)

/-- A homogeneous quasimorphism `φ ∈ HQM(G)` is an additive group homomorphism (`φ (x * y) =
φ x + φ y` for all `x, y : G`) if and only if `φ` vanishes identically on `commutator G`. -/
theorem IsHomogeneousQuasimorphism.forall_map_mul_iff_forall_commutator_eq_zero {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) :
    (∀ x y : G, φ (x * y) = φ x + φ y) ↔ ∀ g : commutator G, φ g = 0 := by
  refine ⟨fun hhom g ↦ ?_, fun hzero x y ↦ ?_⟩
  · obtain ⟨L, hL⟩ := mem_commutator_iff_exists_list_commutator.mp g.2
    have hlist : ∀ K : List (G × G), φ (K.map fun p ↦ ⁅p.1, p.2⁆).prod = 0 := fun K ↦ by
      induction K with
      | nil => exact hφ.2.map_one
      | cons p K ih =>
        rw [List.map_cons, List.prod_cons, hhom, ih, add_zero]
        simp only [commutatorElement_def, hhom, hφ.2.map_inv]; ring
    rw [← hL]; exact hlist L
  · suffices φ (x * y) - φ x - φ y = 0 by linarith
    have hbound : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * |φ (x * y) - φ x - φ y| ≤ 2 * quasimorphismDefect φ := fun n _ ↦ by
      let gn : G := (x * y) ^ n * (y ^ n)⁻¹ * (x ^ n)⁻¹
      have hgn_zero : φ gn = 0 := hzero ⟨gn, mul_pow_inv_pow_mem_commutator x y n⟩
      have hlist := hφ.1.isQuasimorphismWith_quasimorphismDefect.abs_map_list_prod_sub_sum_le
        (l := [gn, x ^ n, y ^ n]) (by simp)
      rw [show [gn, x ^ n, y ^ n].prod = (x * y) ^ n by
        simp only [gn, List.prod_cons, List.prod_nil, mul_one]; group] at hlist
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil, Nat.add_sub_cancel, hgn_zero, zero_add,
        hφ.2.map_pow] at hlist
      rwa [show (n : ℝ) * φ (x * y) - ((n : ℝ) * φ x + (n : ℝ) * φ y) =
          (n : ℝ) * (φ (x * y) - φ x - φ y) by ring,
        show ((2 : ℕ) : ℝ) * quasimorphismDefect φ = 2 * quasimorphismDefect φ by norm_num,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hlist
    exact tendsto_nhds_unique tendsto_const_nhds (squeeze_zero_norm'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        rw [Real.norm_eq_abs, le_div_iff₀ (by positivity), mul_comm]; exact hbound n hn)
      ((tendsto_const_nhds (x := 2 * quasimorphismDefect φ)).div_atTop tendsto_natCast_atTop_atTop))

/-- Stable commutator length vanishes identically on `commutator G` if and only if every
homogeneous quasimorphism on `G` is an additive homomorphism `G → ℝ`. -/
theorem forall_stableCommutatorLength_eq_zero_iff :
    (∀ g : commutator G, stableCommutatorLength g = 0) ↔
      ∀ φ : G → ℝ, IsHomogeneousQuasimorphism φ → ∀ x y : G, φ (x * y) = φ x + φ y := by
  refine ⟨fun hscl φ hφ ↦ hφ.forall_map_mul_iff_forall_commutator_eq_zero.mpr fun g ↦ ?_,
    fun hhom g ↦ le_antisymm ?_ (stableCommutatorLength_nonneg g)⟩
  · have hb := hφ.abs_map_le_two_mul_stableCommutatorLength g
    rw [hscl g, mul_zero] at hb; exact abs_nonpos_iff.mp hb
  · rw [stableCommutatorLength_eq_half_sSup_defect_le_one]
    have hs : sSup ((fun φ : G → ℝ ↦ |φ g|) ''
        {φ | IsHomogeneousQuasimorphism φ ∧ quasimorphismDefect φ ≤ 1}) ≤ 0 := by
      refine csSup_le ⟨0, 0, zero_mem_hqm_defect_le_one, by simp⟩ ?_
      rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩; dsimp only
      rw [(hφ.forall_map_mul_iff_forall_commutator_eq_zero.mp (hhom φ hφ)) g, abs_zero]
    linarith


/-- A homogeneous quasimorphism `φ : homogeneousQuasimorphismSubmodule G` lies in the image of
`groupCohomology.addHomToHQM G : Hom(G, ℝ) →ₗ[ℝ] HQM(G)` iff `φ` vanishes on `commutator G`. -/
theorem mem_range_addHomToHQM_iff_forall_commutator_eq_zero
    (φ : homogeneousQuasimorphismSubmodule G) :
    φ ∈ LinearMap.range (groupCohomology.addHomToHQM G) ↔ ∀ g : commutator G, φ.1 g = 0 := by
  rw [← φ.2.forall_map_mul_iff_forall_commutator_eq_zero, LinearMap.mem_range]
  refine ⟨fun ⟨ψ, hψ⟩ x y ↦ ?_, fun hmul ↦ ⟨addMonoidHomOfMapMul φ.1 hmul, ?_⟩⟩
  · have hval : ∀ z : G, φ.1 z = ψ (Additive.ofMul z) := fun z ↦ by
      simpa [groupCohomology.coe_addHomToHQM_apply] using
        (congrArg (fun w : homogeneousQuasimorphismSubmodule G ↦ w.1 z) hψ).symm
    rw [hval (x * y), hval x, hval y, ofMul_mul, map_add]
  · ext g; simp [groupCohomology.coe_addHomToHQM_apply]

/-- Stable commutator length vanishes identically on `commutator G` if and only if the natural
inclusion `groupCohomology.addHomToHQM G : Hom(G, ℝ) → HQM(G)` is bijective. -/
theorem forall_stableCommutatorLength_eq_zero_iff_bijective_addHomToHQM :
    (∀ g : commutator G, stableCommutatorLength g = 0) ↔
      Function.Bijective (groupCohomology.addHomToHQM G) := by
  rw [forall_stableCommutatorLength_eq_zero_iff, Function.Bijective,
    and_iff_right groupCohomology.addHomToHQM_injective]
  refine ⟨fun hhom φ ↦ ⟨addMonoidHomOfMapMul φ.1 (hhom φ.1 φ.2), ?_⟩, fun hsurj φ hφ x y ↦ ?_⟩
  · ext g; simp [groupCohomology.coe_addHomToHQM_apply]
  · obtain ⟨ψ, hψ⟩ := hsurj ⟨φ, hφ⟩
    have hval : ∀ z : G, φ z = ψ (Additive.ofMul z) := fun z ↦ by
      simpa [groupCohomology.coe_addHomToHQM_apply] using
        (congrArg (fun w : homogeneousQuasimorphismSubmodule G ↦ w.1 z) hψ).symm
    rw [hval (x * y), hval x, hval y, ofMul_mul, map_add]

end BavardDuality

section BavardComparisonAndAmenable

/-- Four-way equivalence for vanishing of stable commutator length on `[G, G]` (`G : Type`),
linking `scl_G ≡ 0`, triviality of `HQM(G) / Hom(G, ℝ)`, and `ker(comp^2 : H_b^2(G; ℝ) → H^2(G, ℝ))
= ⊥`. -/
theorem tfae_forall_stableCommutatorLength_eq_zero (G : Type) [Group G] :
    [∀ g : commutator G, stableCommutatorLength g = 0,
     ∀ φ : G → ℝ, IsHomogeneousQuasimorphism φ → ∀ x y : G, φ (x * y) = φ x + φ y,
     Function.Bijective (groupCohomology.addHomToHQM G),
     LinearMap.ker (groupCohomology.comparisonMap (Representation.trivial ℝ G ℝ) 2) = ⊥].TFAE := by
  tfae_have 1 ↔ 2 := forall_stableCommutatorLength_eq_zero_iff
  tfae_have 1 ↔ 3 := forall_stableCommutatorLength_eq_zero_iff_bijective_addHomToHQM
  tfae_have 3 ↔ 4 := by
    rw [Function.Bijective, and_iff_right groupCohomology.addHomToHQM_injective,
      ← LinearMap.range_eq_top, groupCohomology.range_addHomToHQM_eq_ker_hqmDefectMap,
      LinearMap.ker_eq_top, ← LinearMap.range_eq_bot,
      groupCohomology.range_hqmDefectMap_eq_ker_comparisonMap G]
  tfae_finish

/-- On any discrete amenable group `G`, stable commutator length vanishes identically on
`commutator G`. -/
@[simp] theorem stableCommutatorLength_eq_zero_of_amenable {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] (g : commutator G) :
    stableCommutatorLength g = 0 :=
  forall_stableCommutatorLength_eq_zero_iff.mpr (fun _ hφ ↦ hφ.map_mul_of_amenable) g

end BavardComparisonAndAmenable

end Group

namespace FreeGroup

section ExtremalComputation
variable {α : Type*} {a b : α}

/-- For distinct generators `a ≠ b` in `FreeGroup α`, `(1 / 4) • H̄_{a, b}^{cyc}` is an extremal
homogeneous quasimorphism of defect `1` attaining value `1` on `⁅of a, of b⁆`. -/
theorem isExtremal_quarter_homogenize_brooksCyclic (hab : a ≠ b) :
    let φ : FreeGroup α → ℝ := (1 / 4 : ℝ) • Group.homogenizeQuasimorphism (brooksCyclic a b)
    Group.IsHomogeneousQuasimorphism φ ∧ Group.quasimorphismDefect φ = 1 ∧ φ ⁅of a, of b⁆ = 1 := by
  intro φ
  have hhqm := (isQuasimorphism_brooksCyclic a b).isHomogeneousQuasimorphism_homogenizeQuasimorphism
  refine ⟨(Group.homogeneousQuasimorphismSubmodule (FreeGroup α)).smul_mem (1 / 4 : ℝ) hhqm, ?_, ?_⟩
  · dsimp only [φ]
    rw [Group.quasimorphismDefect_smul, quasimorphismDefect_homogenize_brooksCyclic hab]; norm_num
  · dsimp only [φ, Pi.smul_apply, smul_eq_mul]
    rw [homogenize_brooksCyclic_commutator hab]; norm_num

/-- For distinct generators `a ≠ b` in `FreeGroup α`,
`stableCommutatorLength [of a, of b] = 1 / 2`. -/
theorem stableCommutatorLength_commutatorElementSubgroup_of_ne (hab : a ≠ b) :
    Group.stableCommutatorLength (Group.commutatorElementSubgroup (of a) (of b)) = 1 / 2 := by
  refine le_antisymm (Group.stableCommutatorLength_commutatorElementSubgroup_le (of a) (of b)) ?_
  obtain ⟨hφ, hD, heval⟩ := isExtremal_quarter_homogenize_brooksCyclic hab
  have hb := hφ.abs_map_le_two_mul_stableCommutatorLength
    (Group.commutatorElementSubgroup (of a) (of b))
  rw [Group.coe_commutatorElementSubgroup, heval, hD] at hb; norm_num at hb; linarith

end ExtremalComputation

end FreeGroup

namespace Group

section SeparationWitnesses

/-- Domain-authentic `[Nontrivial]` separation witnesses: `FreeGroup Bool` has an element with
`commutatorLength = 1` and `stableCommutatorLength > 0`, while `Equiv.Perm (Fin 3)` has a `3`-cycle
with `commutatorLength = 1` and `stableCommutatorLength = 0`. -/
theorem exists_nontrivial_stableCommutatorLength_witnesses :
    (Nontrivial (commutator (FreeGroup Bool)) ∧
      ∃ g : commutator (FreeGroup Bool),
        commutatorLength g = 1 ∧ 0 < stableCommutatorLength g) ∧
    (Nontrivial (commutator (Equiv.Perm (Fin 3))) ∧
      ∃ g : commutator (Equiv.Perm (Fin 3)),
        commutatorLength g = 1 ∧ stableCommutatorLength g = 0) := by
  refine ⟨?_, exists_nontrivial_commutatorLength_permFinThree⟩
  let g₁ := commutatorElementSubgroup (FreeGroup.of true) (FreeGroup.of false)
  have hcl₁ : commutatorLength g₁ = 1 :=
    FreeGroup.commutatorLength_commutatorElementSubgroup_of_ne (by decide)
  have hscl₁ : stableCommutatorLength g₁ = 1 / 2 :=
    FreeGroup.stableCommutatorLength_commutatorElementSubgroup_of_ne (by decide)
  have hne₁ : g₁ ≠ 1 := fun h ↦ by rw [h, commutatorLength_one] at hcl₁; norm_num at hcl₁
  exact ⟨⟨⟨g₁, 1, hne₁⟩⟩, g₁, hcl₁, by linarith⟩

end SeparationWitnesses

end Group
