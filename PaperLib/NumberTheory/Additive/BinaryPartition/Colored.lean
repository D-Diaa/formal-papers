module

public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Colored Binary Partitions, Thue–Morse Convolutions, and Cartier Polynomials

This module develops the combinatorial, generating-series, and Cartier-operator theory of
**$m$-colored binary partitions**: multisets of pairs `(k, c) : ℕ × Fin m` where every part `k`
is a power of two and the parts sum to `n`, counted by the $m$-colored binary partition function
$b_m(n) = \mathrm{coloredBinaryPartition}(m, n)$ with generating series $B_m(X) = B(X)^m$.

## Main declarations

- `PaperLib.Nat.ColoredBinaryPartition`, `PaperLib.Nat.coloredBinaryPartitionEquiv`,
  `PaperLib.Nat.instFintypeColoredBinaryPartition`, `PaperLib.Nat.coloredBinaryPartition`,
  `PaperLib.Nat.coloredBinaryPartition_def`: genuine combinatorial carrier for $m$-colored binary
  partitions of $n$, color-fiber decomposition equivalence, finiteness, and count $b_m(n)$.
- `PaperLib.Nat.coloredBinaryPartition_zero_left`, `PaperLib.Nat.coloredBinaryPartition_zero`,
  `PaperLib.Nat.coloredBinaryPartition_one`, `PaperLib.Nat.coloredBinaryPartition_eq_sum_pi`,
  `PaperLib.Nat.coloredBinaryPartition_add_eq_sum`,
  `PaperLib.Nat.coloredBinaryPartition_succ_eq_sum`, `PaperLib.Nat.coloredBinaryPartition_pos`,
  `PaperLib.Nat.coloredBinaryPartition_ne_zero`: base values, color-sum and Cauchy-convolution
  formulas, and positivity for $m > 0$.
- `PaperLib.Nat.coloredBinaryPartitionSeries`, `PaperLib.Nat.coloredBinaryPartitionSeries_def`,
  `PaperLib.Nat.coeff_coloredBinaryPartitionSeries`,
  `PaperLib.Nat.constantCoeff_coloredBinaryPartitionSeries`,
  `PaperLib.Nat.map_coloredBinaryPartitionSeries`,
  `PaperLib.Nat.coloredBinaryPartitionSeries_eq_pow`,
  `PaperLib.Nat.coloredBinaryPartitionSeries_add`,
  `PaperLib.Nat.one_sub_X_pow_mul_coloredBinaryPartitionSeries`: generating series
  $B_m(X) = B(X)^m$ and Mahler functional equation $(1 - X)^m B_m(X) = B_m(X^2)$.
- `PaperLib.Nat.coloredBinaryPartitionSeries_eq_mul_thueMorseSeries_pow`,
  `PaperLib.Nat.coeff_thueMorseSeries_pow`,
  `PaperLib.Nat.coloredBinaryPartition_eq_sum_succ_mul_thueMorseSign`,
  `PaperLib.Nat.coloredBinaryPartition_eq_sum_add_mul_thueMorseSeries_pow`,
  `PaperLib.Nat.coloredBinaryPartition_eq_sum_add_mul_thueMorse_pow`: Thue–Morse convolution
  identities expressing $b_m$ in terms of $b_{m+d}$ and powers of $T(X)$.
- `PaperLib.Nat.coloredBinaryPartition_three_two_mul_add_three`,
  `PaperLib.Nat.coloredBinaryPartition_three_two_mul_add_one`,
  `PaperLib.Nat.coloredBinaryPartition_three_two_mul_add_four`,
  `PaperLib.Nat.coloredBinaryPartition_three_two_mul`, and concrete values $b_3(0), \dots, b_3(4)$:
  exact integer Mahler recurrences and initial values for $3$-colored binary partitions.
- `PaperLib.Polynomial.cartierTwo`, `PaperLib.Polynomial.cartierTwo_def`,
  `PaperLib.Polynomial.coeff_cartierTwo`, `PaperLib.Polynomial.natDegree_cartierTwo_le`,
  `PaperLib.Polynomial.coe_cartierTwo`, `PaperLib.Polynomial.map_cartierTwo`: the $2$-Cartier
  operator on polynomials and its compatibility with `PowerSeries.cartier` and coefficient ring
  homomorphisms.
- `PaperLib.Nat.coloredBinPartCartierPoly`, `PaperLib.Nat.natDegree_coloredBinPartCartierPoly_le`,
  `PaperLib.Nat.one_sub_X_pow_mul_cartier_coloredBinaryPartitionSeries`: recursive Cartier
  polynomial identity $(1 - X)^{ma} \Lambda_{2^a}^{(b)} B_m(X) = P_{m,a,b}(X) B_m(X)$ for
  $b < 2^a$.
-/

public section

open PowerSeries (X)
open scoped PowerSeries

namespace PaperLib.Nat

open _root_.Nat

/-! ### Colored binary partitions and combinatorial decomposition -/

/-- An **$m$-colored binary partition** of `n`, represented as a multiset of pairs `(k, c)` where
`k : ℕ` is a power of two, `c : Fin m` is a color label, and the first projections sum to `n`. -/
@[ext]
structure ColoredBinaryPartition (m n : ℕ) where
  /-- Multiset of colored parts `(k, c)`. -/
  parts : Multiset (ℕ × Fin m)
  /-- Every part size is a power of two. -/
  isTwoPow_of_mem : ∀ x ∈ parts, IsTwoPow x.1
  /-- The part sizes sum to `n`. -/
  sum_parts : (parts.map Prod.fst).sum = n
  deriving DecidableEq

private lemma multiset_map_sum {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) : (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private lemma multiset_sum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.sum_add, ih]

private lemma multiset_filter_sum {α ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]

private lemma mem_finset_sum_multiset {α ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    {x : α} (hx : x ∈ ∑ i ∈ s, f i) : ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

private lemma sum_filter_color_eq {m : ℕ} (s : Multiset (ℕ × Fin m)) :
    ∑ c : Fin m, s.filter (fun x ↦ x.2 = c) = s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have hcons : ∀ c : Fin m, (a ::ₘ s).filter (fun x ↦ x.2 = c) =
        (if a.2 = c then ({a} : Multiset (ℕ × Fin m)) else 0) +
          s.filter (fun x ↦ x.2 = c) := fun c ↦ by
      by_cases hc : a.2 = c <;> simp [hc]
    simp only [hcons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Multiset.singleton_add]

private lemma filter_sum_map_color {m : ℕ} (g : Fin m → Multiset ℕ) (c : Fin m) :
    ((∑ c' : Fin m, (g c').map (fun k ↦ (k, c'))).filter (fun x ↦ x.2 = c)).map Prod.fst =
      g c := by
  rw [multiset_filter_sum]
  have hsingle :
      ∑ c' : Fin m, ((g c').map (fun k ↦ (k, c'))).filter (fun x ↦ x.2 = c) =
        (g c).map (fun k ↦ (k, c)) := by
    rw [Finset.sum_eq_single c]
    · rw [Multiset.filter_eq_self]
      intro x hx
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
      rfl
    · intro c' _ hne
      rw [Multiset.filter_eq_nil]
      intro x hx
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hne
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ c))
  rw [hsingle, Multiset.map_map]
  exact Multiset.map_id' _

private lemma sigma_pi_ext {m n : ℕ} {f₁ f₂ : {f : Fin m → ℕ // ∑ c, f c = n}}
    {g₁ : ∀ c : Fin m, ↥(binaryPartitions (f₁.1 c))}
    {g₂ : ∀ c : Fin m, ↥(binaryPartitions (f₂.1 c))}
    (hf : ∀ c, f₁.1 c = f₂.1 c) (hg : ∀ c, (g₁ c).1.parts = (g₂ c).1.parts) :
    (⟨f₁, g₁⟩ : Σ f : {f : Fin m → ℕ // ∑ c, f c = n},
      ∀ c : Fin m, ↥(binaryPartitions (f.1 c))) = ⟨f₂, g₂⟩ := by
  rcases f₁ with ⟨f₁, hf₁⟩
  rcases f₂ with ⟨f₂, hf₂⟩
  have hfun : f₁ = f₂ := funext hf
  subst hfun
  congr 1
  funext c
  exact Subtype.ext (Nat.Partition.ext (hg c))

/-- Explicit color-fiber equivalence identifying `ColoredBinaryPartition m n` with choices of
color-wise sums `f : Fin m → ℕ` summing to `n` together with an ordinary binary partition of
`f c` for each color `c : Fin m`. -/
def coloredBinaryPartitionEquiv (m n : ℕ) :
    ColoredBinaryPartition m n ≃
      Σ f : {f : Fin m → ℕ // ∑ c, f c = n}, ∀ c : Fin m, ↥(binaryPartitions (f.1 c)) where
  toFun p :=
    let partsc : Fin m → Multiset ℕ := fun c ↦ (p.parts.filter (fun x ↦ x.2 = c)).map Prod.fst
    have hsum : ∑ c : Fin m, (partsc c).sum = n := by
      rw [← multiset_sum_finset_sum]
      change (∑ c : Fin m, (p.parts.filter (fun x ↦ x.2 = c)).map Prod.fst).sum = n
      rw [← multiset_map_sum, sum_filter_color_eq, p.sum_parts]
    ⟨⟨fun c ↦ (partsc c).sum, hsum⟩, fun c ↦
      ⟨⟨partsc c, fun {k} hk ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hk
        exact (p.isTwoPow_of_mem x (Multiset.mem_filter.mp hx).1).pos, rfl⟩,
        mem_binaryPartitions_iff.mpr fun k hk ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hk
          exact p.isTwoPow_of_mem x (Multiset.mem_filter.mp hx).1⟩⟩
  invFun x :=
    { parts := ∑ c : Fin m, (x.2 c).1.parts.map (fun k ↦ (k, c))
      isTwoPow_of_mem := fun y hy ↦ by
        obtain ⟨c, _, hc⟩ := mem_finset_sum_multiset Finset.univ _ hy
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hc
        exact (mem_binaryPartitions_iff.mp (x.2 c).2) k hk
      sum_parts := by
        rw [multiset_map_sum, multiset_sum_finset_sum]
        have hterm : ∀ c : Fin m, (((x.2 c).1.parts.map (fun k ↦ (k, c))).map Prod.fst).sum =
            x.1.1 c := fun c ↦ by
          simp only [Multiset.map_map, Function.comp_def, Multiset.map_id', (x.2 c).1.parts_sum]
        simp_rw [hterm, x.1.2] }
  left_inv p := by
    apply ColoredBinaryPartition.ext
    dsimp
    have hcong : ∀ c : Fin m,
        (((p.parts.filter (fun x ↦ x.2 = c)).map Prod.fst).map (fun k ↦ (k, c))) =
          p.parts.filter (fun x ↦ x.2 = c) := fun c ↦ by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (p.parts.filter (fun x ↦ x.2 = c))]
      refine Multiset.map_congr rfl fun y hy ↦ ?_
      exact Prod.ext rfl (Multiset.mem_filter.mp hy).2.symm
    simp_rw [hcong]
    exact sum_filter_color_eq p.parts
  right_inv x := by
    dsimp
    refine sigma_pi_ext (fun c ↦ ?_) (fun c ↦ ?_)
    · dsimp only
      rw [filter_sum_map_color, (x.2 c).1.parts_sum]
    · exact filter_sum_map_color (fun c' ↦ (x.2 c').1.parts) c

/-- Part-multiset formula for the forward map of `PaperLib.Nat.coloredBinaryPartitionEquiv`. -/
@[simp]
theorem coloredBinaryPartitionEquiv_apply_parts (m n : ℕ) (p : ColoredBinaryPartition m n)
    (c : Fin m) :
    ((coloredBinaryPartitionEquiv m n p).2 c).1.parts =
      (p.parts.filter (fun x ↦ x.2 = c)).map Prod.fst := by
  rfl

/-- Part-multiset formula for the inverse map of `PaperLib.Nat.coloredBinaryPartitionEquiv`. -/
@[simp]
theorem coloredBinaryPartitionEquiv_symm_apply_parts (m n : ℕ)
    (x : Σ f : {f : Fin m → ℕ // ∑ c, f c = n}, ∀ c : Fin m, ↥(binaryPartitions (f.1 c))) :
    ((coloredBinaryPartitionEquiv m n).symm x).parts =
      ∑ c : Fin m, (x.2 c).1.parts.map (fun k ↦ (k, c)) := by
  rfl

/-- Finiteness instance for `PaperLib.Nat.ColoredBinaryPartition m n`, inherited from the bounded
color-sum representation via `PaperLib.Nat.coloredBinaryPartitionEquiv`. -/
noncomputable instance instFintypeColoredBinaryPartition (m n : ℕ) :
    Fintype (ColoredBinaryPartition m n) :=
  let eBounded :
      {f : Fin m → ℕ // ∑ c, f c = n} ≃ {f : Fin m → Fin (n + 1) // ∑ c, (f c : ℕ) = n} :=
    { toFun := fun f ↦
        ⟨fun c ↦ ⟨f.1 c, Nat.lt_succ_of_le <| by
          simpa only [f.2] using
            Finset.single_le_sum (f := f.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)⟩,
          f.2⟩
      invFun := fun g ↦ ⟨fun c ↦ (g.1 c : ℕ), g.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl) }
  let e :
      (Σ g : {f : Fin m → Fin (n + 1) // ∑ c, (f c : ℕ) = n},
        ∀ c : Fin m, ↥(binaryPartitions (g.1 c : ℕ))) ≃
      (Σ f : {f : Fin m → ℕ // ∑ c, f c = n}, ∀ c : Fin m, ↥(binaryPartitions (f.1 c))) :=
    Equiv.sigmaCongrLeft (β := fun f ↦ ∀ c : Fin m, ↥(binaryPartitions (f.1 c))) eBounded.symm
  Fintype.ofEquiv _ (e.trans (coloredBinaryPartitionEquiv m n).symm)

/-- The **$m$-colored binary partition function** $b_m(n)$, counting $m$-colored binary
partitions of `n`. -/
noncomputable def coloredBinaryPartition (m n : ℕ) : ℕ :=
  Fintype.card (ColoredBinaryPartition m n)

/-- Definitional unfolding of `PaperLib.Nat.coloredBinaryPartition`. -/
theorem coloredBinaryPartition_def (m n : ℕ) :
    coloredBinaryPartition m n = Fintype.card (ColoredBinaryPartition m n) := by
  rfl

/-- Product-sum formula for `coloredBinaryPartition m n` over all `m`-tuples summing to `n`. -/
theorem coloredBinaryPartition_eq_sum_pi (m n : ℕ) :
    coloredBinaryPartition m n =
      ∑ f ∈ Finset.finAntidiagonal m n, ∏ c : Fin m, binaryPartition (f c) := by
  let e₀ : ↥(Finset.finAntidiagonal m n) ≃ {f : Fin m → ℕ // ∑ c, f c = n} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_finAntidiagonal
  let e :
      (Σ f : ↥(Finset.finAntidiagonal m n), ∀ c : Fin m, ↥(binaryPartitions (f.1 c))) ≃
      ColoredBinaryPartition m n :=
    (Equiv.sigmaCongrLeft (β := fun f ↦ ∀ c : Fin m, ↥(binaryPartitions (f.1 c))) e₀).trans
      (coloredBinaryPartitionEquiv m n).symm
  rw [coloredBinaryPartition_def, ← Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_pi, Fintype.card_coe, ← binaryPartition_def]
  exact Finset.sum_coe_sort (Finset.finAntidiagonal m n)
    (fun f ↦ ∏ c : Fin m, binaryPartition (f c))

/-- Base value at zero colors: $b_0(n) = 1$ if $n = 0$, and $0$ otherwise. -/
@[simp]
theorem coloredBinaryPartition_zero_left (n : ℕ) :
    coloredBinaryPartition 0 n = if n = 0 then 1 else 0 := by
  rw [coloredBinaryPartition_eq_sum_pi]
  split_ifs with hn
  · subst hn
    have h0 : Finset.finAntidiagonal 0 0 = {0} := by
      ext f
      simp [Subsingleton.elim f 0]
    simp [h0]
  · have hemp : Finset.finAntidiagonal 0 n = ∅ := by
      ext f
      simp [Ne.symm hn]
    simp [hemp]

/-- Base value at one color: $b_1(n) = b(n)$. -/
@[simp]
theorem coloredBinaryPartition_one (n : ℕ) :
    coloredBinaryPartition 1 n = binaryPartition n := by
  let e : ColoredBinaryPartition 1 n ≃ ↥(binaryPartitions n) :=
    { toFun := fun p ↦
        ⟨⟨p.parts.map Prod.fst, fun hk ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hk
          exact (p.isTwoPow_of_mem x hx).pos, p.sum_parts⟩,
          mem_binaryPartitions_iff.mpr fun k hk ↦ by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hk
            exact p.isTwoPow_of_mem x hx⟩
      invFun := fun q ↦
        { parts := q.1.parts.map (fun k ↦ (k, 0))
          isTwoPow_of_mem := fun x hx ↦ by
            obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
            exact (mem_binaryPartitions_iff.mp q.2) k hk
          sum_parts := by
            simp only [Multiset.map_map, Function.comp_def, Multiset.map_id', q.1.parts_sum] }
      left_inv := fun p ↦ by
        apply ColoredBinaryPartition.ext
        dsimp
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id p.parts]
        exact Multiset.map_congr rfl fun x _ ↦ Prod.ext rfl (Fin.eq_zero x.2).symm
      right_inv := fun q ↦ by
        apply Subtype.ext; apply Nat.Partition.ext
        simp only [Multiset.map_map, Function.comp_def, Multiset.map_id'] }
  rw [coloredBinaryPartition_def, Fintype.card_congr e, Fintype.card_coe, binaryPartition_def]

/-- Base value at zero sum: $b_m(0) = 1$ for every $m : \mathbb{N}$. -/
@[simp]
theorem coloredBinaryPartition_zero (m : ℕ) : coloredBinaryPartition m 0 = 1 := by
  have huniq : Unique (ColoredBinaryPartition m 0) :=
    { default :=
        { parts := 0
          isTwoPow_of_mem := fun _ hx ↦ False.elim (Multiset.notMem_zero _ hx)
          sum_parts := by simp }
      uniq := fun p ↦ by
        apply ColoredBinaryPartition.ext
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        have hmem : x.1 ∈ p.parts.map Prod.fst := Multiset.mem_map.mpr ⟨x, hx, rfl⟩
        have hle : x.1 ≤ (p.parts.map Prod.fst).sum := Multiset.le_sum_of_mem hmem
        rw [p.sum_parts] at hle
        exact (p.isTwoPow_of_mem x hx).ne_zero (Nat.le_zero.mp hle) }
  rw [coloredBinaryPartition_def, Fintype.card_unique]

/-- Additive color convolution formula:
`coloredBinaryPartition (m₁ + m₂) n` equals
`∑ x ∈ Finset.antidiagonal n, coloredBinaryPartition m₁ x.1 * coloredBinaryPartition m₂ x.2`. -/
theorem coloredBinaryPartition_add_eq_sum (m₁ m₂ n : ℕ) :
    coloredBinaryPartition (m₁ + m₂) n =
      ∑ x ∈ Finset.antidiagonal n,
        coloredBinaryPartition m₁ x.1 * coloredBinaryPartition m₂ x.2 := by
  rw [coloredBinaryPartition_eq_sum_pi]
  have hrhs :
      ∑ x ∈ Finset.antidiagonal n,
          coloredBinaryPartition m₁ x.1 * coloredBinaryPartition m₂ x.2 =
        ∑ p ∈ (Finset.antidiagonal n).sigma
            (fun x ↦ Finset.finAntidiagonal m₁ x.1 ×ˢ Finset.finAntidiagonal m₂ x.2),
          (∏ i : Fin m₁, binaryPartition (p.2.1 i)) *
            (∏ j : Fin m₂, binaryPartition (p.2.2 j)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [coloredBinaryPartition_eq_sum_pi, Finset.sum_mul_sum, Finset.sum_product]
  rw [hrhs]
  refine Finset.sum_nbij'
    (fun f ↦
      ⟨(∑ i : Fin m₁, f (Fin.castAdd m₂ i), ∑ j : Fin m₂, f (Fin.natAdd m₁ j)),
        (fun i ↦ f (Fin.castAdd m₂ i), fun j ↦ f (Fin.natAdd m₁ j))⟩)
    (fun p c ↦ Sum.elim p.2.1 p.2.2 (finSumFinEquiv.symm c))
    ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_add] at hf
    simp [Finset.mem_sigma, Finset.mem_antidiagonal, hf]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_finAntidiagonal] at hp
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_add]
    simp [hp.1, hp.2.1, hp.2.2]
  · intro f _
    ext c
    conv_rhs => rw [← finSumFinEquiv.apply_symm_apply c]
    cases finSumFinEquiv.symm c <;> rfl
  · intro p hp
    rcases p with ⟨⟨x₁, x₂⟩, ⟨g₁, g₂⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_finAntidiagonal] at hp
    have h1 : ∑ i : Fin m₁, g₁ i = x₁ := hp.2.1
    have h2 : ∑ j : Fin m₂, g₂ j = x₂ := hp.2.2
    simp [h1, h2]
  · intro f _
    exact Fin.prod_univ_add (fun c ↦ binaryPartition (f c))

/-- Color-step convolution formula:
`coloredBinaryPartition (m + 1) n` equals
`∑ x ∈ Finset.antidiagonal n, binaryPartition x.1 * coloredBinaryPartition m x.2`. -/
theorem coloredBinaryPartition_succ_eq_sum (m n : ℕ) :
    coloredBinaryPartition (m + 1) n =
      ∑ x ∈ Finset.antidiagonal n, binaryPartition x.1 * coloredBinaryPartition m x.2 := by
  rw [Nat.add_comm m 1, coloredBinaryPartition_add_eq_sum 1 m n]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coloredBinaryPartition_one]

/-- Every positive number of colors `0 < m` yields at least one colored binary partition of `n`
(putting `n` copies of `1` in color `0`), so `0 < coloredBinaryPartition m n`. -/
theorem coloredBinaryPartition_pos {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 < coloredBinaryPartition m n := by
  rw [coloredBinaryPartition_def, Fintype.card_pos_iff]
  refine ⟨{
    parts := Multiset.replicate n (1, ⟨0, hm⟩)
    isTwoPow_of_mem := fun x hx ↦ by
      rw [Multiset.eq_of_mem_replicate hx]
      exact isTwoPow_one
    sum_parts := by simp }⟩

/-- For `0 < m` and every `n : ℕ`, `coloredBinaryPartition m n ≠ 0`. -/
theorem coloredBinaryPartition_ne_zero {m : ℕ} (hm : 0 < m) (n : ℕ) :
    coloredBinaryPartition m n ≠ 0 :=
  (coloredBinaryPartition_pos hm n).ne'

/-! ### Generating series, Thue–Morse convolutions, and `b_3` recurrences -/

/-- The ordinary generating series $\sum_{n=0}^{\infty} b_m(n) X^n \in R\llbracket X \rrbracket$
of the $m$-colored binary partition function over a semiring `R`. -/
noncomputable def coloredBinaryPartitionSeries (R : Type*) [Semiring R] (m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (coloredBinaryPartition m n : R)

/-- Definitional unfolding of `PaperLib.Nat.coloredBinaryPartitionSeries`. -/
theorem coloredBinaryPartitionSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    coloredBinaryPartitionSeries R m = PowerSeries.mk fun n ↦ (coloredBinaryPartition m n : R) := by
  rfl

/-- The `n`-th coefficient of `coloredBinaryPartitionSeries R m` is
`(coloredBinaryPartition m n : R)`. -/
@[simp, grind =]
theorem coeff_coloredBinaryPartitionSeries (R : Type*) [Semiring R] (m n : ℕ) :
    (coloredBinaryPartitionSeries R m).coeff n = (coloredBinaryPartition m n : R) := by
  exact PowerSeries.coeff_mk n _

/-- The constant coefficient of `coloredBinaryPartitionSeries R m` is `1` for every `m : ℕ`. -/
@[simp]
theorem constantCoeff_coloredBinaryPartitionSeries (R : Type*) [Semiring R] (m : ℕ) :
    (coloredBinaryPartitionSeries R m).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coloredBinaryPartitionSeries,
    coloredBinaryPartition_zero, Nat.cast_one]

/-- Mapping coefficients along a semiring homomorphism preserves `coloredBinaryPartitionSeries`. -/
@[simp]
theorem map_coloredBinaryPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (m : ℕ) :
    PowerSeries.map f (coloredBinaryPartitionSeries R m) = coloredBinaryPartitionSeries S m := by
  ext n
  simp

/-- At `m = 0`, `coloredBinaryPartitionSeries R 0 = 1`. -/
@[simp]
theorem coloredBinaryPartitionSeries_zero (R : Type*) [Semiring R] :
    coloredBinaryPartitionSeries R 0 = 1 := by
  ext n
  rw [coeff_coloredBinaryPartitionSeries, coloredBinaryPartition_zero_left, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- At `m = 1`, `coloredBinaryPartitionSeries R 1 = binaryPartitionSeries R`. -/
@[simp]
theorem coloredBinaryPartitionSeries_one (R : Type*) [Semiring R] :
    coloredBinaryPartitionSeries R 1 = binaryPartitionSeries R := by
  ext n
  simp

/-- Power representation $B_m(X) = B(X)^m$ in $R\llbracket X \rrbracket$ over any semiring `R`. -/
theorem coloredBinaryPartitionSeries_eq_pow (R : Type*) [Semiring R] (m : ℕ) :
    coloredBinaryPartitionSeries R m = binaryPartitionSeries R ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext n
    have hpow : binaryPartitionSeries R ^ (m + 1) =
        binaryPartitionSeries R * binaryPartitionSeries R ^ m := by
      rw [Nat.add_comm m 1, pow_add, pow_one]
    rw [hpow, PowerSeries.coeff_mul, coeff_coloredBinaryPartitionSeries,
      coloredBinaryPartition_succ_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ih, coeff_binaryPartitionSeries, coeff_coloredBinaryPartitionSeries, Nat.cast_mul]

/-- Multiplicative law $B_{m_1 + m_2}(X) = B_{m_1}(X) B_{m_2}(X)$ over any semiring `R`. -/
theorem coloredBinaryPartitionSeries_add (R : Type*) [Semiring R] (m₁ m₂ : ℕ) :
    coloredBinaryPartitionSeries R (m₁ + m₂) =
      coloredBinaryPartitionSeries R m₁ * coloredBinaryPartitionSeries R m₂ := by
  rw [coloredBinaryPartitionSeries_eq_pow, coloredBinaryPartitionSeries_eq_pow,
    coloredBinaryPartitionSeries_eq_pow, pow_add]

/-- Mahler functional equation for the $m$-colored binary partition series: over any commutative
ring `R`, `(1 - X) ^ m * coloredBinaryPartitionSeries R m` equals
`PowerSeries.expand 2 two_ne_zero (coloredBinaryPartitionSeries R m)`. -/
theorem one_sub_X_pow_mul_coloredBinaryPartitionSeries (R : Type*) [CommRing R] (m : ℕ) :
    (1 - X) ^ m * coloredBinaryPartitionSeries R m =
      PowerSeries.expand 2 two_ne_zero (coloredBinaryPartitionSeries R m) := by
  rw [coloredBinaryPartitionSeries_eq_pow, ← mul_pow, one_sub_X_mul_binaryPartitionSeries,
    ← map_pow]

/-- Thue–Morse shift identity: over any commutative ring `R`,
`coloredBinaryPartitionSeries R m` equals
`coloredBinaryPartitionSeries R (m + d) * (thueMorseSeries R) ^ d`. -/
theorem coloredBinaryPartitionSeries_eq_mul_thueMorseSeries_pow (R : Type*) [CommRing R]
    (m d : ℕ) :
    coloredBinaryPartitionSeries R m =
      coloredBinaryPartitionSeries R (m + d) * thueMorseSeries R ^ d := by
  rw [coloredBinaryPartitionSeries_add, coloredBinaryPartitionSeries_eq_pow R d, mul_assoc,
    ← mul_pow, binaryPartitionSeries_mul_thueMorseSeries, one_pow, mul_one]

/-- Coefficient formula for the `d`-th power of `thueMorseSeries R` over any commutative ring
`R`. -/
theorem coeff_thueMorseSeries_pow (R : Type*) [CommRing R] (d n : ℕ) :
    (thueMorseSeries R ^ d).coeff n =
      ∑ f ∈ (Finset.range d).finsuppAntidiag n,
        ∏ i ∈ Finset.range d, (TauCeti.thueMorseSign (f i) : R) := by
  rw [PowerSeries.coeff_pow]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coeff_thueMorseSeries]

/-- Single-step Thue–Morse convolution expressing `(coloredBinaryPartition m n : ℤ)` as
`∑ l ∈ Finset.range (n + 1), (coloredBinaryPartition (m + 1) l : ℤ) * thueMorseSign (n - l)`. -/
theorem coloredBinaryPartition_eq_sum_succ_mul_thueMorseSign (m n : ℕ) :
    (coloredBinaryPartition m n : ℤ) =
      ∑ l ∈ Finset.range (n + 1),
        (coloredBinaryPartition (m + 1) l : ℤ) * TauCeti.thueMorseSign (n - l) := by
  have h := congrArg (PowerSeries.coeff n)
    (coloredBinaryPartitionSeries_eq_mul_thueMorseSeries_pow ℤ m 1)
  rw [pow_one, coeff_coloredBinaryPartitionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [coeff_coloredBinaryPartitionSeries, coeff_thueMorseSeries] using h

/-- `d`-step Thue–Morse series convolution formula expressing `(coloredBinaryPartition m n : ℤ)` as
`∑ l ∈ Finset.range (n + 1), (coloredBinaryPartition (m + d) l : ℤ) * (T(X) ^ d).coeff (n - l)`.
-/
theorem coloredBinaryPartition_eq_sum_add_mul_thueMorseSeries_pow (m d n : ℕ) :
    (coloredBinaryPartition m n : ℤ) =
      ∑ l ∈ Finset.range (n + 1),
        (coloredBinaryPartition (m + d) l : ℤ) * (thueMorseSeries ℤ ^ d).coeff (n - l) := by
  have h := congrArg (PowerSeries.coeff n)
    (coloredBinaryPartitionSeries_eq_mul_thueMorseSeries_pow ℤ m d)
  rw [coeff_coloredBinaryPartitionSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [coeff_coloredBinaryPartitionSeries] using h

/-- Expanded `coeff_pow` form of the `d`-step Thue–Morse convolution formula for
`coloredBinaryPartition m n`. -/
theorem coloredBinaryPartition_eq_sum_add_mul_thueMorse_pow (m d n : ℕ) :
    (coloredBinaryPartition m n : ℤ) =
      ∑ l ∈ Finset.range (n + 1),
        (coloredBinaryPartition (m + d) l : ℤ) *
          ∑ f ∈ (Finset.range d).finsuppAntidiag (n - l),
            ∏ i ∈ Finset.range d, TauCeti.thueMorseSign (f i) := by
  rw [coloredBinaryPartition_eq_sum_add_mul_thueMorseSeries_pow m d n]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [coeff_thueMorseSeries_pow, Int.cast_id]

private lemma coeff_one_sub_X_cube_mul_add_three (F : PowerSeries ℤ) (k : ℕ) :
    ((1 - X) ^ 3 * F).coeff (k + 3) =
      F.coeff (k + 3) - 3 * F.coeff (k + 2) + 3 * F.coeff (k + 1) - F.coeff k := by
  have hcub : (1 - X : PowerSeries ℤ) ^ 3 * F =
      F - 3 * (X * F) + 3 * (X ^ 2 * F) - X ^ 3 * F := by ring
  rw [hcub, map_sub, map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    show k + 3 = (k + 2) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    show k + 2 + 1 = (k + 1) + 2 by omega, PowerSeries.coeff_X_pow_mul,
    show k + 1 + 2 = k + 3 by omega, PowerSeries.coeff_X_pow_mul]

private lemma coeff_one_sub_X_cube_mul_one (F : PowerSeries ℤ) :
    ((1 - X) ^ 3 * F).coeff 1 = F.coeff 1 - 3 * F.coeff 0 := by
  have hcub : (1 - X : PowerSeries ℤ) ^ 3 * F =
      F - 3 * (X * F) + 3 * (X ^ 2 * F) - X ^ 3 * F := by ring
  rw [hcub, map_sub, map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_one_sub_X_cube_mul_two (F : PowerSeries ℤ) :
    ((1 - X) ^ 3 * F).coeff 2 = F.coeff 2 - 3 * F.coeff 1 + 3 * F.coeff 0 := by
  have hcub : (1 - X : PowerSeries ℤ) ^ 3 * F =
      F - 3 * (X * F) + 3 * (X ^ 2 * F) - X ^ 3 * F := by ring
  rw [hcub, map_sub, map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp

/-- Concrete value $b_3(0) = 1$. -/
theorem coloredBinaryPartition_three_zero : coloredBinaryPartition 3 0 = 1 :=
  coloredBinaryPartition_zero 3

/-- Concrete value $b_3(1) = 3$. -/
theorem coloredBinaryPartition_three_one : coloredBinaryPartition 3 1 = 3 := by
  have h := congrArg (PowerSeries.coeff 1) (one_sub_X_pow_mul_coloredBinaryPartitionSeries ℤ 3)
  have hnot : ¬ 2 ∣ 1 := by omega
  rw [coeff_one_sub_X_cube_mul_one,
    PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hnot] at h
  simp only [coeff_coloredBinaryPartitionSeries, coloredBinaryPartition_three_zero] at h
  omega

/-- Concrete value $b_3(2) = 9$. -/
theorem coloredBinaryPartition_three_two : coloredBinaryPartition 3 2 = 9 := by
  have h := congrArg (PowerSeries.coeff 2) (one_sub_X_pow_mul_coloredBinaryPartitionSeries ℤ 3)
  have hexp :
      (PowerSeries.expand 2 two_ne_zero (coloredBinaryPartitionSeries ℤ 3)).coeff 2 =
        (coloredBinaryPartitionSeries ℤ 3).coeff 1 :=
    PowerSeries.coeff_expand_mul 2 two_ne_zero _ 1
  rw [coeff_one_sub_X_cube_mul_two, hexp] at h
  simp only [coeff_coloredBinaryPartitionSeries, coloredBinaryPartition_three_zero,
    coloredBinaryPartition_three_one] at h
  omega

/-- Odd-index Mahler recurrence (shifted form) for $3$-colored binary partitions:
`b_3(2n + 3) = 3 * b_3(2n + 2) - 3 * b_3(2n + 1) + b_3(2n)` in `ℤ`. -/
theorem coloredBinaryPartition_three_two_mul_add_three (n : ℕ) :
    (coloredBinaryPartition 3 (2 * n + 3) : ℤ) =
      3 * coloredBinaryPartition 3 (2 * n + 2) -
        3 * coloredBinaryPartition 3 (2 * n + 1) + coloredBinaryPartition 3 (2 * n) := by
  have h := congrArg (PowerSeries.coeff (2 * n + 3))
    (one_sub_X_pow_mul_coloredBinaryPartitionSeries ℤ 3)
  have hnot : ¬ 2 ∣ (2 * n + 3) := by omega
  rw [coeff_one_sub_X_cube_mul_add_three,
    PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hnot] at h
  simp only [coeff_coloredBinaryPartitionSeries] at h
  omega

/-- Positive odd-index Mahler recurrence for $3$-colored binary partitions: for `1 ≤ n`,
`b_3(2n + 1) = 3 * b_3(2n) - 3 * b_3(2n - 1) + b_3(2n - 2)` in `ℤ`. -/
theorem coloredBinaryPartition_three_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    (coloredBinaryPartition 3 (2 * n + 1) : ℤ) =
      3 * coloredBinaryPartition 3 (2 * n) -
        3 * coloredBinaryPartition 3 (2 * n - 1) + coloredBinaryPartition 3 (2 * n - 2) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ k =>
    have h := coloredBinaryPartition_three_two_mul_add_three k
    rwa [show 2 * k + 3 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 2 = 2 * (k + 1) by omega,
      show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
      show 2 * k = 2 * (k + 1) - 2 by omega] at h

/-- Even-index Mahler recurrence (shifted form) for $3$-colored binary partitions:
`b_3(2n + 4) = 3 * b_3(2n + 3) - 3 * b_3(2n + 2) + b_3(2n + 1) + b_3(n + 2)` in `ℤ`. -/
theorem coloredBinaryPartition_three_two_mul_add_four (n : ℕ) :
    (coloredBinaryPartition 3 (2 * n + 4) : ℤ) =
      3 * coloredBinaryPartition 3 (2 * n + 3) -
        3 * coloredBinaryPartition 3 (2 * n + 2) +
        coloredBinaryPartition 3 (2 * n + 1) + coloredBinaryPartition 3 (n + 2) := by
  have h := congrArg (PowerSeries.coeff (2 * n + 4))
    (one_sub_X_pow_mul_coloredBinaryPartitionSeries ℤ 3)
  have hlhs :
      ((1 - X : PowerSeries ℤ) ^ 3 * coloredBinaryPartitionSeries ℤ 3).coeff (2 * n + 4) =
        (coloredBinaryPartitionSeries ℤ 3).coeff (2 * n + 4) -
          3 * (coloredBinaryPartitionSeries ℤ 3).coeff (2 * n + 3) +
          3 * (coloredBinaryPartitionSeries ℤ 3).coeff (2 * n + 2) -
          (coloredBinaryPartitionSeries ℤ 3).coeff (2 * n + 1) := by
    rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega, coeff_one_sub_X_cube_mul_add_three]
  have hrhs :
      (PowerSeries.expand 2 two_ne_zero (coloredBinaryPartitionSeries ℤ 3)).coeff (2 * n + 4) =
        (coloredBinaryPartitionSeries ℤ 3).coeff (n + 2) := by
    rw [show 2 * n + 4 = 2 * (n + 2) by omega, PowerSeries.coeff_expand_mul]
  rw [hlhs, hrhs] at h
  simp only [coeff_coloredBinaryPartitionSeries] at h
  omega

/-- Positive even-index Mahler recurrence for $3$-colored binary partitions: for `2 ≤ n`,
`b_3(2n) = 3 * b_3(2n - 1) - 3 * b_3(2n - 2) + b_3(2n - 3) + b_3(n)` in `ℤ`. -/
theorem coloredBinaryPartition_three_two_mul {n : ℕ} (hn : 2 ≤ n) :
    (coloredBinaryPartition 3 (2 * n) : ℤ) =
      3 * coloredBinaryPartition 3 (2 * n - 1) -
        3 * coloredBinaryPartition 3 (2 * n - 2) +
        coloredBinaryPartition 3 (2 * n - 3) + coloredBinaryPartition 3 n := by
  rcases n with _ | _ | k
  · exact absurd hn (by omega)
  · exact absurd hn (by omega)
  · have h := coloredBinaryPartition_three_two_mul_add_four k
    rwa [show 2 * k + 4 = 2 * (k + 2) by omega,
      show 2 * k + 3 = 2 * (k + 2) - 1 by omega,
      show 2 * k + 2 = 2 * (k + 2) - 2 by omega,
      show 2 * k + 1 = 2 * (k + 2) - 3 by omega] at h

/-- Concrete value $b_3(3) = 19$. -/
theorem coloredBinaryPartition_three_three : coloredBinaryPartition 3 3 = 19 := by
  have h := coloredBinaryPartition_three_two_mul_add_three 0
  simp only [mul_zero, zero_add, coloredBinaryPartition_three_zero,
    coloredBinaryPartition_three_one, coloredBinaryPartition_three_two] at h
  omega

/-- Concrete value $b_3(4) = 42$. -/
theorem coloredBinaryPartition_three_four : coloredBinaryPartition 3 4 = 42 := by
  have h := coloredBinaryPartition_three_two_mul_add_four 0
  simp only [mul_zero, zero_add, coloredBinaryPartition_three_one,
    coloredBinaryPartition_three_two, coloredBinaryPartition_three_three] at h
  omega

end PaperLib.Nat

namespace PaperLib.Polynomial

/-! ### The `2`-Cartier operator on polynomials -/

/-- The `2`-Cartier operator at index `c : ℕ` on polynomials over a semiring `R`, mapping
`P` to the polynomial whose `n`-th coefficient is `P.coeff (2 * n + c)`. -/
noncomputable def cartierTwo {R : Type*} [Semiring R] (c : ℕ) (P : _root_.Polynomial R) :
    _root_.Polynomial R :=
  ∑ n ∈ Finset.range (P.natDegree / 2 + 1), _root_.Polynomial.monomial n (P.coeff (2 * n + c))

/-- Definitional unfolding of `PaperLib.Polynomial.cartierTwo`. -/
theorem cartierTwo_def {R : Type*} [Semiring R] (c : ℕ) (P : _root_.Polynomial R) :
    cartierTwo c P =
      ∑ n ∈ Finset.range (P.natDegree / 2 + 1),
        _root_.Polynomial.monomial n (P.coeff (2 * n + c)) := by
  rfl

/-- The `n`-th coefficient of `PaperLib.Polynomial.cartierTwo c P` is `P.coeff (2 * n + c)`. -/
@[simp, grind =]
theorem coeff_cartierTwo {R : Type*} [Semiring R] (c n : ℕ) (P : _root_.Polynomial R) :
    (cartierTwo c P).coeff n = P.coeff (2 * n + c) := by
  classical
  rw [cartierTwo_def, _root_.Polynomial.finsetSum_coeff]
  simp only [_root_.Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hn
  · rfl
  · refine (_root_.Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    have hlt : P.natDegree / 2 < n := by omega
    have hmul : P.natDegree < 2 * n := by
      have := (Nat.div_lt_iff_lt_mul two_pos).mp hlt
      linarith
    omega

/-- Degree bound for `PaperLib.Polynomial.cartierTwo`:
`(PaperLib.Polynomial.cartierTwo c P).natDegree ≤ P.natDegree / 2`. -/
theorem natDegree_cartierTwo_le {R : Type*} [Semiring R] (c : ℕ) (P : _root_.Polynomial R) :
    (cartierTwo c P).natDegree ≤ P.natDegree / 2 := by
  rw [cartierTwo_def]
  exact _root_.Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦
    (_root_.Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

/-- Compatibility of `PaperLib.Polynomial.cartierTwo` with the canonical embedding into
`PowerSeries R`. -/
theorem coe_cartierTwo {R : Type*} [Semiring R] (c : ℕ) (P : _root_.Polynomial R) :
    ((cartierTwo c P : _root_.Polynomial R) : PowerSeries R) =
      PowerSeries.cartier R 2 c (P : PowerSeries R) := by
  ext n
  simp

/-- Coefficient ring homomorphisms commute with `PaperLib.Polynomial.cartierTwo`. -/
theorem map_cartierTwo {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (c : ℕ)
    (P : _root_.Polynomial R) : (cartierTwo c P).map f = cartierTwo c (P.map f) := by
  ext n
  simp

end PaperLib.Polynomial

namespace PaperLib.Nat

open _root_.Nat

/-! ### Recursive Cartier polynomial identity for colored binary partitions -/

/-- Recursive sequence of integer polynomials `coloredBinPartCartierPoly m a b : Polynomial ℤ`
satisfying `(1 - X) ^ (m * a) * cartier R (2 ^ a) b (B_m) = P_{m,a,b}(X) * B_m` for
`b < 2 ^ a`. -/
noncomputable def coloredBinPartCartierPoly (m : ℕ) : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 1
  | a + 1, b =>
    PaperLib.Polynomial.cartierTwo (b / 2 ^ a)
      ((1 + Polynomial.X) ^ (m * (a + 1)) * coloredBinPartCartierPoly m a (b % 2 ^ a))

/-- Base value of `PaperLib.Nat.coloredBinPartCartierPoly` at level `a = 0`. -/
@[simp]
theorem coloredBinPartCartierPoly_zero (m b : ℕ) : coloredBinPartCartierPoly m 0 b = 1 := by
  rfl

/-- Inductive step of `PaperLib.Nat.coloredBinPartCartierPoly` at level `a + 1`. -/
@[simp]
theorem coloredBinPartCartierPoly_succ (m a b : ℕ) :
    coloredBinPartCartierPoly m (a + 1) b =
      PaperLib.Polynomial.cartierTwo (b / 2 ^ a)
        ((1 + Polynomial.X) ^ (m * (a + 1)) * coloredBinPartCartierPoly m a (b % 2 ^ a)) := by
  rfl

/-- Degree bound for `PaperLib.Nat.coloredBinPartCartierPoly`:
`(coloredBinPartCartierPoly m a b).natDegree ≤ m * a`. -/
theorem natDegree_coloredBinPartCartierPoly_le (m a b : ℕ) :
    (coloredBinPartCartierPoly m a b).natDegree ≤ m * a := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [coloredBinPartCartierPoly_succ]
    refine (PaperLib.Polynomial.natDegree_cartierTwo_le _ _).trans ?_
    have hmul :
        ((1 + Polynomial.X : Polynomial ℤ) ^ (m * (a + 1)) *
            coloredBinPartCartierPoly m a (b % 2 ^ a)).natDegree ≤
          m * (a + 1) + m * a := by
      refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (ih (b % 2 ^ a)))
      refine Polynomial.natDegree_pow_le.trans ?_
      have hx : (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      exact (Nat.mul_le_mul_left _ hx).trans (by simp)
    have hle : m * (a + 1) + m * a ≤ 2 * (m * (a + 1)) := by
      have : m * a ≤ m * (a + 1) := Nat.mul_le_mul_left m (Nat.le_succ a)
      omega
    exact (Nat.div_le_div_right (hmul.trans hle)).trans (by simp)

private lemma cartier_two_pow_succ {R : Type*} [Semiring R] (a b : ℕ) (F : PowerSeries R) :
    PowerSeries.cartier R (2 ^ (a + 1)) b F =
      PowerSeries.cartier R 2 (b / 2 ^ a) (PowerSeries.cartier R (2 ^ a) (b % 2 ^ a) F) := by
  ext n
  rw [PowerSeries.coeff_cartier, PowerSeries.coeff_cartier, PowerSeries.coeff_cartier]
  refine congrArg (fun k ↦ F.coeff k) ?_
  calc 2 ^ (a + 1) * n + b
      = (2 ^ a * 2) * n + (2 ^ a * (b / 2 ^ a) + b % 2 ^ a) := by
          rw [pow_succ, Nat.div_add_mod]
    _ = 2 ^ a * (2 * n + b / 2 ^ a) + b % 2 ^ a := by ring

/-- **Recursive Cartier polynomial identity** for $m$-colored binary partition series: over any
commutative ring `R`, for every `a : ℕ` and residue `b < 2 ^ a`,
`(1 - X) ^ (m * a) * PowerSeries.cartier R (2 ^ a) b (coloredBinaryPartitionSeries R m)` equals
`((coloredBinPartCartierPoly m a b).map (Int.castRingHom R) : PowerSeries R)` times
`coloredBinaryPartitionSeries R m`. -/
theorem one_sub_X_pow_mul_cartier_coloredBinaryPartitionSeries (R : Type*) [CommRing R]
    (m a b : ℕ) (hb : b < 2 ^ a) :
    (1 - X) ^ (m * a) * PowerSeries.cartier R (2 ^ a) b (coloredBinaryPartitionSeries R m) =
      ((coloredBinPartCartierPoly m a b).map (Int.castRingHom R) : PowerSeries R) *
        coloredBinaryPartitionSeries R m := by
  induction a generalizing b with
  | zero =>
    obtain rfl : b = 0 := by simpa using hb
    simp
  | succ a ih =>
    let c := b / 2 ^ a
    let r := b % 2 ^ a
    have hpos : 0 < 2 ^ a := pow_pos two_pos a
    have hr : r < 2 ^ a := Nat.mod_lt b hpos
    have hc : c < 2 := by
      dsimp [c]
      rw [pow_succ] at hb
      exact Nat.div_lt_of_lt_mul hb
    have hih := ih r hr
    have hmul := congrArg (fun F ↦ (1 + X) ^ (m * (a + 1)) * (1 - X) ^ m * F) hih
    have hlhs :
        (1 + X : PowerSeries R) ^ (m * (a + 1)) * (1 - X) ^ m *
            ((1 - X) ^ (m * a) *
              PowerSeries.cartier R (2 ^ a) r (coloredBinaryPartitionSeries R m)) =
          PowerSeries.expand 2 two_ne_zero ((1 - X) ^ (m * (a + 1))) *
            PowerSeries.cartier R (2 ^ a) r (coloredBinaryPartitionSeries R m) := by
      have hexp : PowerSeries.expand 2 two_ne_zero ((1 - X : PowerSeries R) ^ (m * (a + 1))) =
          ((1 + X) * (1 - X)) ^ (m * (a + 1)) := by
        rw [map_pow, map_sub, map_one, PowerSeries.expand_X]
        congr 1
        ring
      rw [hexp, mul_pow, ← show m + m * a = m * (a + 1) by ring, pow_add]
      ring
    have hrhs :
        (1 + X : PowerSeries R) ^ (m * (a + 1)) * (1 - X) ^ m *
            (((coloredBinPartCartierPoly m a r).map (Int.castRingHom R) : PowerSeries R) *
              coloredBinaryPartitionSeries R m) =
          PowerSeries.expand 2 two_ne_zero (coloredBinaryPartitionSeries R m) *
            ((((1 + Polynomial.X) ^ (m * (a + 1)) *
                coloredBinPartCartierPoly m a r).map (Int.castRingHom R) :
              Polynomial R) : PowerSeries R) := by
      rw [← one_sub_X_pow_mul_coloredBinaryPartitionSeries R m]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_X, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
        Polynomial.coe_one, Polynomial.coe_X]
      ring
    rw [hlhs, hrhs] at hmul
    have hcart := congrArg (PowerSeries.cartier R 2 c) hmul
    rw [PowerSeries.cartier_expand_mul 2 c two_ne_zero hc,
      PowerSeries.cartier_expand_mul 2 c two_ne_zero hc,
      ← cartier_two_pow_succ a b (coloredBinaryPartitionSeries R m),
      ← PaperLib.Polynomial.coe_cartierTwo, ← PaperLib.Polynomial.map_cartierTwo,
      ← coloredBinPartCartierPoly_succ] at hcart
    simpa only [mul_comm (coloredBinaryPartitionSeries R m)] using hcart

end PaperLib.Nat
