module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Unimodular Lattice Simplices and Open-Simplex Lattice Enumeration

This module defines unimodular lattice simplices in $\mathbb{R}^\iota$ and proves their basic
structural and enumerative properties: unimodularity passes to faces, integer points in the
$q$-fold dilation of the relative interior of a unimodular simplex correspond bijectively to
positive integer combinations of its vertices summing to $q$, and their count equals
$\binom{q - 1}{|\sigma| - 1}$.

## Main declarations

- `LatticePolytope.IsUnimodularLatticeSimplex`, `LatticePolytope.isUnimodularLatticeSimplex_def`,
  `LatticePolytope.isUnimodularLatticeSimplex_iff`,
  `LatticePolytope.IsUnimodularLatticeSimplex.subset`.
- `LatticePolytope.IsUnimodularLatticeSimplex.mem_smul_intrinsicInterior_iff`,
  `LatticePolytope.IsUnimodularLatticeSimplex.ncard_smul_intrinsicInterior`.
- `LatticePolytope.isUnimodularLatticeSimplex_singleton_zero`,
  `LatticePolytope.isUnimodularLatticeSimplex_stdBasis`,
  `LatticePolytope.not_isUnimodularLatticeSimplex_double_segment`.
-/

public section

open scoped Pointwise

namespace LatticePolytope

/-! ### Unimodular lattice simplices -/

section UnimodularSimplex

/-- A finite set $\sigma \subseteq \mathbb{R}^\iota$ is a *unimodular lattice simplex* if its
vertices are affinely independent over $\mathbb{R}$, lie in $\mathbb{Z}^\iota$, and have the
property that any integer-valued affine combination of the vertices with integer weight sum
has integer coefficients. -/
def IsUnimodularLatticeSimplex {ι : Type*} (σ : Finset (ι → ℝ)) : Prop :=
  AffineIndependent ℝ ((↑) : σ → (ι → ℝ)) ∧
    (∀ v ∈ σ, ∃ z : ι → ℤ, intCast z = v) ∧
    ∀ (z : ι → ℤ) (q : ℤ) (c : (ι → ℝ) → ℝ),
      (∑ v ∈ σ, c v = (q : ℝ)) →
      (∑ v ∈ σ, c v • v = intCast z) →
      ∀ v ∈ σ, ∃ a : ℤ, (a : ℝ) = c v

/-- Definitional characterization of `LatticePolytope.IsUnimodularLatticeSimplex`. -/
theorem isUnimodularLatticeSimplex_def {ι : Type*} (σ : Finset (ι → ℝ)) :
    IsUnimodularLatticeSimplex σ =
      (AffineIndependent ℝ ((↑) : σ → (ι → ℝ)) ∧
        (∀ v ∈ σ, ∃ z : ι → ℤ, intCast z = v) ∧
        ∀ (z : ι → ℤ) (q : ℤ) (c : (ι → ℝ) → ℝ),
          (∑ v ∈ σ, c v = (q : ℝ)) →
          (∑ v ∈ σ, c v • v = intCast z) →
          ∀ v ∈ σ, ∃ a : ℤ, (a : ℝ) = c v) := by rfl

/-- Characterization of `LatticePolytope.IsUnimodularLatticeSimplex`. -/
@[simp, grind =]
lemma isUnimodularLatticeSimplex_iff {ι : Type*} {σ : Finset (ι → ℝ)} :
    IsUnimodularLatticeSimplex σ ↔
      AffineIndependent ℝ ((↑) : σ → (ι → ℝ)) ∧
        (∀ v ∈ σ, ∃ z : ι → ℤ, intCast z = v) ∧
        ∀ (z : ι → ℤ) (q : ℤ) (c : (ι → ℝ) → ℝ),
          (∑ v ∈ σ, c v = (q : ℝ)) →
          (∑ v ∈ σ, c v • v = intCast z) →
          ∀ v ∈ σ, ∃ a : ℤ, (a : ℝ) = c v := Iff.rfl

/-- Every face of a unimodular lattice simplex is a unimodular lattice simplex. -/
theorem IsUnimodularLatticeSimplex.subset {ι : Type*} {σ τ : Finset (ι → ℝ)}
    (hτ : IsUnimodularLatticeSimplex τ) (hστ : σ ⊆ τ) :
    IsUnimodularLatticeSimplex σ := by
  classical
  rcases isUnimodularLatticeSimplex_iff.mp hτ with ⟨hind, hlat, huni⟩
  refine isUnimodularLatticeSimplex_iff.mpr ⟨hind.mono (Finset.coe_subset.mpr hστ),
    fun v hv ↦ hlat v (hστ hv), fun z q c hsum hcomb v hv ↦ ?_⟩
  let c' : (ι → ℝ) → ℝ := fun u ↦ if u ∈ σ then c u else 0
  have hsum' : ∑ u ∈ τ, c' u = (q : ℝ) := by
    rw [← Finset.sum_subset hστ (fun u _ hu ↦ ite_eq_right hu)]
    exact (Finset.sum_congr rfl fun u hu ↦ ite_eq_left hu).trans hsum
  have hcomb' : ∑ u ∈ τ, c' u • u = intCast z := by
    rw [← Finset.sum_subset hστ (fun u _ hu ↦ by simp [c', hu])]
    exact (Finset.sum_congr rfl fun u hu ↦ by simp [c', hu]).trans hcomb
  simpa [c', hv] using huni z q c' hsum' hcomb' v (hστ hv)

/-- For a unimodular lattice simplex $\sigma$ and a positive integer $q \ge 1$, an integer
vector $z$ lies in the $q$-fold dilation of the intrinsic interior of $\mathrm{conv}(\sigma)$
if and only if $z$ is a positive-integer combination of the vertices of $\sigma$ with
coefficient sum $q$. -/
theorem IsUnimodularLatticeSimplex.mem_smul_intrinsicInterior_iff {ι : Type*} [Finite ι]
    {σ : Finset (ι → ℝ)} (hσ : IsUnimodularLatticeSimplex σ) {q : ℕ} (hq : 1 ≤ q)
    (z : ι → ℤ) :
    intCast z ∈ (q : ℝ) • intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ))) ↔
      ∃ a : σ → ℕ+, ∑ v : σ, (a v : ℕ) = q ∧ intCast z = ∑ v : σ, (a v : ℝ) • v.1 := by
  have := Fintype.ofFinite ι
  rcases isUnimodularLatticeSimplex_iff.mp hσ with ⟨hind, _, huni⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hrange : (σ : Set (ι → ℝ)) = Set.range ((↑) : σ → (ι → ℝ)) := Subtype.range_coe.symm
  constructor
  · rintro ⟨x, hx, hqx⟩
    change (q : ℝ) • x = intCast z at hqx
    rw [hrange, hind.mem_intrinsicInterior_convexHull_iff] at hx
    rcases hx with ⟨w, hwpos, hwsum, rfl⟩
    let c : (ι → ℝ) → ℝ := fun v ↦ if hv : v ∈ σ then (q : ℝ) * w ⟨v, hv⟩ else 0
    have hcsum : ∑ v ∈ σ, c v = ((q : ℤ) : ℝ) := by
      rw [← Finset.sum_coe_sort σ c]
      simp only [c, Finset.coe_mem, ↓reduceDIte, ← Finset.mul_sum, hwsum, mul_one, Int.cast_natCast]
    have hccomb : ∑ v ∈ σ, c v • v = intCast z := by
      rw [← hqx, Finset.affineCombination_eq_linear_combination _ _ _ hwsum,
        ← Finset.sum_coe_sort σ (fun v ↦ c v • v), Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [c, v.2, smul_smul]
    have hint : ∀ v : σ, ∃ n : ℕ+, ((n : ℕ) : ℝ) = (q : ℝ) * w v := fun v ↦ by
      obtain ⟨a, ha⟩ := huni z (q : ℤ) c hcsum hccomb v.1 v.2
      have hcv : c v.1 = (q : ℝ) * w v := by simp [c, v.2]
      have haint : 0 < a := Int.cast_pos.mp (by rw [ha, hcv]; exact mul_pos hqpos (hwpos v))
      refine ⟨⟨a.toNat, Int.lt_toNat.mpr haint⟩, ?_⟩
      change ((a.toNat : ℕ) : ℝ) = (q : ℝ) * w v
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg haint.le, ha, hcv]
    choose a ha using hint
    refine ⟨a, Nat.cast_injective (R := ℝ) (by
        push_cast; simp_rw [ha, ← Finset.mul_sum, hwsum, mul_one]), ?_⟩
    rw [← hqx, Finset.affineCombination_eq_linear_combination _ _ _ hwsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [ha v, smul_smul]
  · rintro ⟨a, hasum, hz⟩
    let w : σ → ℝ := fun v ↦ ((a v : ℕ) : ℝ) / (q : ℝ)
    have hwsum : ∑ v : σ, w v = 1 := by
      simp only [w, ← Finset.sum_div]; rw [← Nat.cast_sum, hasum, div_self hqpos.ne']
    refine ⟨Finset.univ.affineCombination ℝ ((↑) : σ → (ι → ℝ)) w, ?_, ?_⟩
    · rw [hrange, hind.mem_intrinsicInterior_convexHull_iff]
      exact ⟨w, fun v ↦ div_pos (Nat.cast_pos.mpr (a v).pos) hqpos, hwsum, rfl⟩
    · change (q : ℝ) • Finset.univ.affineCombination ℝ ((↑) : σ → (ι → ℝ)) w = intCast z
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum, Finset.smul_sum, hz]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [smul_smul, show (q : ℝ) * w v = ((a v : ℕ) : ℝ) by
          simp [w, mul_div_cancel₀ _ hqpos.ne']]

private lemma finite_posTuple (m q : ℕ) :
    Finite {a : Fin (m + 1) → ℕ+ // ∑ i : Fin (m + 1), (a i : ℕ) = q} := by
  refine Finite.of_injective
    (fun a : {a : Fin (m + 1) → ℕ+ // ∑ i : Fin (m + 1), (a i : ℕ) = q} ↦
      fun i : Fin (m + 1) ↦ (⟨(a.1 i : ℕ), Nat.lt_succ_of_le <|
        (Finset.single_le_sum (f := fun j ↦ (a.1 j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans_eq a.2⟩ : Fin (q + 1)))
    fun a₁ a₂ h ↦ ?_
  ext i : 2; exact PNat.eq (congrArg Fin.val (congrFun h i))

private lemma natCard_posTuple_eq_choose : ∀ m q : ℕ, 1 ≤ q →
    Nat.card {a : Fin (m + 1) → ℕ+ // ∑ i : Fin (m + 1), (a i : ℕ) = q} = (q - 1).choose m
  | 0, q, hq => by
    have heq : {a : Fin 1 → ℕ+ // ∑ i : Fin 1, (a i : ℕ) = q} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨fun _ ↦ ⟨q, hq⟩, by simp⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          ext i : 2; rw [Fin.eq_zero i]; exact PNat.eq (by simpa using ha.symm)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_unique, Nat.choose_zero_right]
  | m + 1, 1, _ => by
    have : IsEmpty {a : Fin (m + 2) → ℕ+ // ∑ i : Fin (m + 2), (a i : ℕ) = 1} :=
      ⟨fun ⟨a, ha⟩ ↦ by
        rw [Fin.sum_univ_succ] at ha
        have h0 : 1 ≤ (a 0 : ℕ) := (a 0).pos
        have h1 : (a (Fin.succ 0) : ℕ) ≤ ∑ i : Fin (m + 1), (a i.succ : ℕ) :=
          Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ (a i.succ : ℕ))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        have h2 : 1 ≤ (a (Fin.succ 0) : ℕ) := (a (Fin.succ 0)).pos
        omega⟩
    rw [Nat.card_of_isEmpty, Nat.sub_self, Nat.choose_zero_succ]
  | m + 1, r + 2, _ => by
    let S := {a : Fin (m + 2) → ℕ+ // ∑ i : Fin (m + 2), (a i : ℕ) = r + 2}
    let A := {a : Fin (m + 1) → ℕ+ // ∑ i : Fin (m + 1), (a i : ℕ) = r + 1}
    let B := {a : Fin (m + 2) → ℕ+ // ∑ i : Fin (m + 2), (a i : ℕ) = r + 1}
    let mkB (a : Fin (m + 2) → ℕ+) (h1 : a 0 ≠ 1) : Fin (m + 2) → ℕ+ :=
      Fin.cons (⟨(a 0 : ℕ) - 1, by
        have := (a 0).pos; have hne : (a 0 : ℕ) ≠ 1 := fun h ↦ h1 (PNat.eq h); omega⟩ : ℕ+)
        (fun i ↦ a i.succ)
    let unB (c : Fin (m + 2) → ℕ+) : Fin (m + 2) → ℕ+ :=
      Fin.cons (⟨(c 0 : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) (fun i ↦ c i.succ)
    have heq : S ≃ A ⊕ B :=
      { toFun := fun ⟨a, ha⟩ ↦
          if h1 : a 0 = 1 then
            Sum.inl ⟨fun i ↦ a i.succ, by
              rw [Fin.sum_univ_succ, h1] at ha
              change 1 + ∑ i : Fin (m + 1), (a i.succ : ℕ) = r + 2 at ha
              dsimp only; omega⟩
          else
            Sum.inr ⟨mkB a h1, by
              rw [Fin.sum_univ_succ] at ha ⊢
              change (a 0 : ℕ) - 1 + ∑ i : Fin (m + 1), (a i.succ : ℕ) = r + 1
              have := (a 0).pos; omega⟩
        invFun := Sum.elim
          (fun ⟨b, hb⟩ ↦ ⟨Fin.cons 1 b, by
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            change 1 + ∑ i : Fin (m + 1), (b i : ℕ) = r + 2; omega⟩)
          (fun ⟨c, hc⟩ ↦ ⟨unB c, by
            rw [Fin.sum_univ_succ] at hc ⊢
            change ((c 0 : ℕ) + 1) + ∑ i : Fin (m + 1), (c i.succ : ℕ) = r + 2; omega⟩)
        left_inv := fun ⟨a, ha⟩ ↦ by
          by_cases h1 : a 0 = 1
          · simp only [h1, ↓reduceDIte, Sum.elim_inl]
            ext i : 2; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h1]
          · simp only [h1, ↓reduceDIte, Sum.elim_inr]
            ext i : 2
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · apply PNat.eq; change ((a 0 : ℕ) - 1) + 1 = (a 0 : ℕ); have := (a 0).pos; omega
            · rfl
        right_inv := by
          rintro (⟨b, hb⟩ | ⟨c, hc⟩)
          · simp
          · have hne : unB c 0 ≠ 1 := fun h ↦ by
              have hv : (c 0 : ℕ) + 1 = 1 := congrArg PNat.val h
              have := (c 0).pos; omega
            simp only [Sum.elim_inr, hne, ↓reduceDIte]
            congr 1; ext i : 2
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · apply PNat.eq; change ((c 0 : ℕ) + 1) - 1 = (c 0 : ℕ); omega
            · rfl }
    have := finite_posTuple m (r + 1)
    have := finite_posTuple (m + 1) (r + 1)
    change Nat.card S = (r + 1).choose (m + 1)
    rw [Nat.card_congr heq, Nat.card_sum,
      show Nat.card A = ((r + 1) - 1).choose m from natCard_posTuple_eq_choose m (r + 1) (by omega),
      show Nat.card B = ((r + 1) - 1).choose (m + 1) from
        natCard_posTuple_eq_choose (m + 1) (r + 1) (by omega),
      Nat.add_sub_cancel, Nat.choose_succ_succ]

/-- For a nonempty unimodular lattice simplex $\sigma$ and $q \ge 1$, the number of integer
lattice points in $q \cdot \mathrm{relint}(\mathrm{conv}(\sigma))$ equals
$\binom{q - 1}{|\sigma| - 1}$. -/
theorem IsUnimodularLatticeSimplex.ncard_smul_intrinsicInterior {ι : Type*} [Finite ι]
    {σ : Finset (ι → ℝ)} (hσ : IsUnimodularLatticeSimplex σ) (hσne : σ.Nonempty)
    {q : ℕ} (hq : 1 ≤ q) :
    Set.ncard {z : ι → ℤ |
        intCast z ∈ (q : ℝ) • intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ)))} =
      (q - 1).choose (σ.card - 1) := by
  let m := σ.card - 1
  have hcard : σ.card = m + 1 := (Nat.sub_add_cancel hσne.card_pos).symm
  choose zv hzv using fun v : σ ↦ hσ.2.1 v.1 v.2
  have hzv_sum (a : σ → ℕ+) :
      intCast (∑ v : σ, (a v : ℤ) • zv v) = ∑ v : σ, (a v : ℝ) • v.1 := by
    funext i
    simp only [intCast_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← hzv v, intCast_apply]
  let lift : {a : σ → ℕ+ // ∑ v : σ, (a v : ℕ) = q} →
      {z : ι → ℤ // intCast z ∈ (q : ℝ) • intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ)))} :=
    fun a ↦ ⟨∑ v : σ, (a.1 v : ℤ) • zv v,
      (hσ.mem_smul_intrinsicInterior_iff hq _).mpr ⟨a.1, a.2, hzv_sum a.1⟩⟩
  have heq1 : {z : ι → ℤ // intCast z ∈
      (q : ℝ) • intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ)))} ≃
      {a : σ → ℕ+ // ∑ v : σ, (a v : ℕ) = q} :=
    { toFun := fun z ↦ ⟨((hσ.mem_smul_intrinsicInterior_iff hq z.1).mp z.2).choose,
        ((hσ.mem_smul_intrinsicInterior_iff hq z.1).mp z.2).choose_spec.1⟩
      invFun := lift
      left_inv := fun z ↦ Subtype.ext <| intCast_injective <|
        (hzv_sum _).trans ((hσ.mem_smul_intrinsicInterior_iff hq z.1).mp z.2).choose_spec.2.symm
      right_inv := fun a ↦ by
        ext v : 2; apply Subtype.ext
        let z := lift a
        let a' : σ → ℕ+ := ((hσ.mem_smul_intrinsicInterior_iff hq z.1).mp z.2).choose
        have hspec := ((hσ.mem_smul_intrinsicInterior_iff hq z.1).mp z.2).choose_spec
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hsum1 : ∑ u : σ, ((a' u : ℕ) : ℝ) / (q : ℝ) = 1 := by
          rw [← Finset.sum_div, ← Nat.cast_sum, hspec.1, div_self hq0]
        have hsum2 : ∑ u : σ, ((a.1 u : ℕ) : ℝ) / (q : ℝ) = 1 := by
          rw [← Finset.sum_div, ← Nat.cast_sum, a.2, div_self hq0]
        have hdiv (b : σ → ℕ+) : (∑ u : σ, (((b u : ℕ) : ℝ) / (q : ℝ)) • u.1) =
            (q : ℝ)⁻¹ • ∑ u : σ, ((b u : ℕ) : ℝ) • u.1 := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, inv_mul_eq_div]
        have hcomb : Finset.univ.affineCombination ℝ ((↑) : σ → (ι → ℝ))
            (fun u ↦ ((a' u : ℕ) : ℝ) / (q : ℝ)) =
            Finset.univ.affineCombination ℝ ((↑) : σ → (ι → ℝ))
              (fun u ↦ ((a.1 u : ℕ) : ℝ) / (q : ℝ)) := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1,
            Finset.affineCombination_eq_linear_combination _ _ _ hsum2,
            hdiv a', hdiv a.1, ← hspec.2, ← hzv_sum a.1]
        have hv := (hσ.1.affineCombination_eq_iff_eq hsum1 hsum2).mp hcomb v (Finset.mem_univ v)
        exact Nat.cast_injective (R := ℝ) (by field_simp [hq0] at hv; exact hv) }
  have e : σ ≃ Fin (m + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
  have heq2 : {a : σ → ℕ+ // ∑ v : σ, (a v : ℕ) = q} ≃
      {a : Fin (m + 1) → ℕ+ // ∑ i : Fin (m + 1), (a i : ℕ) = q} :=
    { toFun := fun a ↦ ⟨fun i ↦ a.1 (e.symm i), by
        simpa only [e.symm.sum_comp (fun v ↦ (a.1 v : ℕ))] using a.2⟩
      invFun := fun a ↦ ⟨fun v ↦ a.1 (e v), by
        simpa only [e.sum_comp (fun i ↦ (a.1 i : ℕ))] using a.2⟩
      left_inv := fun a ↦ by ext v; simp
      right_inv := fun a ↦ by ext i; simp }
  rw [← Nat.card_coe_set_eq]
  change Nat.card {z : ι → ℤ //
    intCast z ∈ (q : ℝ) • intrinsicInterior ℝ (convexHull ℝ (σ : Set (ι → ℝ)))} = _
  rw [Nat.card_congr (heq1.trans heq2), natCard_posTuple_eq_choose m q hq]

end UnimodularSimplex

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The origin singleton $\{0\} \subseteq \mathbb{R}^\iota$ is a unimodular lattice $0$-simplex. -/
theorem isUnimodularLatticeSimplex_singleton_zero (ι : Type*) :
    IsUnimodularLatticeSimplex ({(0 : ι → ℝ)} : Finset (ι → ℝ)) := by
  rw [isUnimodularLatticeSimplex_iff]
  refine ⟨affineIndependent_of_subsingleton ℝ _, fun v hv ↦ ?_, fun z q c hsum _ v hv ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hv]; exact ⟨0, by simp⟩
  · rw [Finset.mem_singleton.mp hv]; exact ⟨q, by simpa using hsum.symm⟩

/-- The standard basis simplex $\{e_0, \dots, e_{d - 1}\} \subseteq \mathbb{R}^d$ is a unimodular
lattice simplex. -/
theorem isUnimodularLatticeSimplex_stdBasis (d : ℕ) :
    IsUnimodularLatticeSimplex
      (Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
  classical
  let σ : Finset (Fin d → ℝ) := Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℝ)
  have hrange : (σ : Set (Fin d → ℝ)) = Set.range (⇑(Pi.basisFun ℝ (Fin d))) := by
    ext v
    simp only [σ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Pi.basisFun_apply]
  have hind : AffineIndependent ℝ ((↑) : σ → (Fin d → ℝ)) := by
    have hli := (Pi.basisFun ℝ (Fin d)).linearIndependent.affineIndependent.range
    rwa [← hrange] at hli
  rw [isUnimodularLatticeSimplex_iff]
  refine ⟨hind, fun v hv ↦ ?_, fun z q c _ hcomb v hv ↦ ?_⟩
  · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact ⟨Pi.single i 1, by funext j; by_cases hij : j = i <;> simp [intCast_apply, hij]⟩
  · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    have hzi := congrFun hcomb i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intCast_apply] at hzi
    rw [Finset.sum_eq_single (Pi.single i (1 : ℝ))] at hzi
    · exact ⟨z i, by simpa using hzi.symm⟩
    · intro u hu hne
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      simp [show i ≠ j from fun h ↦ hne (h ▸ rfl)]
    · exact fun hmem ↦ absurd hv hmem

/-- The lattice segment $\{0, 2\} \subseteq \mathbb{R}^1$ is not a unimodular lattice simplex,
since $1 = \frac{1}{2} \cdot 0 + \frac{1}{2} \cdot 2$ is an integer point with non-integer
barycentric coordinates. -/
theorem not_isUnimodularLatticeSimplex_double_segment :
    ¬ IsUnimodularLatticeSimplex ({(0 : Fin 1 → ℝ), fun _ ↦ 2} : Finset (Fin 1 → ℝ)) := by
  classical
  intro huni
  let v0 : Fin 1 → ℝ := 0
  let v2 : Fin 1 → ℝ := fun _ ↦ 2
  have hne : v0 ≠ v2 := fun h ↦ by have := congrFun h 0; norm_num [v0, v2] at this
  have hsum : ∑ v ∈ ({v0, v2} : Finset (Fin 1 → ℝ)), (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) := by
    rw [Finset.sum_pair hne]; norm_num
  have hcomb : ∑ v ∈ ({v0, v2} : Finset (Fin 1 → ℝ)), (1 / 2 : ℝ) • v =
      intCast (fun _ : Fin 1 ↦ (1 : ℤ)) := by
    rw [Finset.sum_pair hne]
    funext i; simp [v0, v2, intCast_apply]
  obtain ⟨a, ha⟩ := (isUnimodularLatticeSimplex_iff.mp huni).2.2
    (fun _ ↦ 1) 1 (fun _ ↦ 1 / 2) hsum hcomb v0 (Finset.mem_insert_self v0 {v2})
  have h2a : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h2aZ : 2 * a = 1 := Int.cast_injective (α := ℝ) (by simpa using h2a)
  omega

end Witnesses

end LatticePolytope
