module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
public import Mathlib.Analysis.Complex.Polynomial.Basic

import PaperLib.Combinatorics.LatticePolytope.Triangulation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rational Polytope Ehrhart Rationality and Pole-Order Bounds

Ehrhart rationality and lowest-terms denominator and pole-order bounds for nonempty convex
polytopes $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) with rational extreme points
(`ratPoints ι`): least integer denominators (`LatticePolytope.ratDenom`), clearing by
$\prod_{\gamma \in \mathrm{ext}(P)} (1 - X^{q(\gamma)})$, unique coprime presentation $(M, Q)$
with $Q(0) = 1$, strict degree bound $\deg M < \deg Q$, positivity $M(1) > 0$, complex
root-multiplicity bounds $\le d + 1$ with equality at $z = 1$, integral-polytope specialization,
and 1D witnesses.

## Main declarations

- `LatticePolytope.ratDenom`, `LatticePolytope.ratDenom_pos`,
  `LatticePolytope.smul_mem_intPoints_ratDenom`, `LatticePolytope.ratDenom_dvd_iff`,
  `LatticePolytope.ratDenom_eq_one_iff_mem_intPoints`,
  `LatticePolytope.finite_extremePoints_of_isPolytope`.
- `LatticePolytope.exists_ehrhartSeries_prod_ratDenom`,
  `LatticePolytope.existsUnique_ehrhartSeries_lowest_terms`,
  `LatticePolytope.ehrhartSeries_lowest_terms_spec`.
- `LatticePolytope.hasEhrhartRationalSeries_of_intPoints`,
  `LatticePolytope.ehrhartSeries_lowest_terms_of_intPoints`,
  `LatticePolytope.unitInterval_lowest_terms_witness`,
  `LatticePolytope.thirdInterval_lowest_terms_deg_gt_dim_witness`.
-/

public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### 1. Least integer denominator of rational coordinate points -/

section RatDenom

/-- The least positive integer $q$ clearing $x \in \mathbb{R}^\iota$ into `intPoints ι`. -/
noncomputable def ratDenom {ι : Type*} (x : ι → ℝ) : ℕ :=
  sInf {q : ℕ | 0 < q ∧ (q : ℝ) • x ∈ intPoints ι}

/-- Definitional unfolding of `LatticePolytope.ratDenom`. -/
theorem ratDenom_def {ι : Type*} (x : ι → ℝ) :
    ratDenom x = sInf {q : ℕ | 0 < q ∧ (q : ℝ) • x ∈ intPoints ι} := by rfl

private lemma natCast_smul_mem_intPoints {ι : Type*} {y : ι → ℝ} (hy : y ∈ intPoints ι)
    (k : ℕ) : (k : ℝ) • y ∈ intPoints ι :=
  (show (k : ℝ) • y = (k : ℤ) • y by ext i; simp) ▸ zsmul_mem_intPoints hy (k : ℤ)

private lemma ratDenom_set_nonempty {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : x ∈ ratPoints ι) :
    {q : ℕ | 0 < q ∧ (q : ℝ) • x ∈ intPoints ι}.Nonempty := by
  have := Fintype.ofFinite ι; choose r hr using hx
  refine ⟨∏ i : ι, (r i).den, Finset.prod_pos fun i _ ↦ (r i).den_pos,
    mem_intPoints_iff.mpr fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (r j).den) (Finset.mem_univ i)
  have hden : x i * ((r i).den : ℝ) = ((r i).num : ℝ) := by
    rw [← hr i]; exact_mod_cast Rat.mul_den_eq_num (r i)
  refine ⟨(k : ℤ) * (r i).num, ?_⟩
  calc (((k : ℤ) * (r i).num : ℤ) : ℝ) = (k : ℝ) * (x i * ((r i).den : ℝ)) := by
        rw [hden]; push_cast; ring
    _ = ((∏ j : ι, (r j).den : ℕ) : ℝ) * x i := by rw [hk]; push_cast; ring

/-- For every rational point $x \in \mathbb{Q}^\iota$ ($\iota$ finite), `ratDenom x` is
positive. -/
theorem ratDenom_pos {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : x ∈ ratPoints ι) :
    0 < ratDenom x := (Nat.sInf_mem (ratDenom_set_nonempty hx)).1

/-- Scaling $x \in \mathbb{Q}^\iota$ ($\iota$ finite) by `ratDenom x` produces an integer
point. -/
theorem smul_mem_intPoints_ratDenom {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : x ∈ ratPoints ι) :
    (ratDenom x : ℝ) • x ∈ intPoints ι := (Nat.sInf_mem (ratDenom_set_nonempty hx)).2

/-- For $x \in \mathbb{Q}^\iota$ ($\iota$ finite) and $q \in \mathbb{N}$, `ratDenom x` divides $q$
if and only if $q \cdot x \in \mathbb{Z}^\iota$. -/
theorem ratDenom_dvd_iff {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : x ∈ ratPoints ι) {q : ℕ} :
    ratDenom x ∣ q ↔ (q : ℝ) • x ∈ intPoints ι := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · exact (show (q : ℝ) • x = (k : ℝ) • ((ratDenom x : ℝ) • x) by
      ext i; simp [hk, mul_comm, mul_left_comm]) ▸
      natCast_smul_mem_intPoints (smul_mem_intPoints_ratDenom hx) k
  · by_contra hndvd
    have hdpos : 0 < ratDenom x := ratDenom_pos hx
    have hrpos : 0 < q % ratDenom x := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
    have hrlt : q % ratDenom x < ratDenom x := Nat.mod_lt q hdpos
    have h1 := natCast_smul_mem_intPoints (smul_mem_intPoints_ratDenom hx) (q / ratDenom x)
    have heq : ((q % ratDenom x : ℕ) : ℝ) • x =
        (q : ℝ) • x - ((q / ratDenom x : ℕ) : ℝ) • ((ratDenom x : ℝ) • x) := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hcast : ((ratDenom x * (q / ratDenom x) + q % ratDenom x : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast Nat.div_add_mod q (ratDenom x)
      have hmul : (((ratDenom x * (q / ratDenom x) + q % ratDenom x : ℕ) : ℝ)) * x i =
          (q : ℝ) * x i := congrArg (· * x i) hcast
      push_cast at hmul; linarith
    exact hrlt.not_ge (Nat.sInf_le ⟨hrpos, heq ▸ sub_mem_intPoints hmem h1⟩)

/-- Any positive multiple clearing $x \in \mathbb{Q}^\iota$ into `intPoints ι` is at least
`ratDenom x`. -/
theorem ratDenom_le_of_smul_mem_intPoints {ι : Type*} [Finite ι] {x : ι → ℝ}
    (hx : x ∈ ratPoints ι) {q : ℕ} (hq : 0 < q) (hmem : (q : ℝ) • x ∈ intPoints ι) :
    ratDenom x ≤ q := Nat.le_of_dvd hq ((ratDenom_dvd_iff hx).mpr hmem)

/-- For $x \in \mathbb{Q}^\iota$ ($\iota$ finite), `ratDenom x = 1` iff
$x \in \mathbb{Z}^\iota$. -/
@[simp]
theorem ratDenom_eq_one_iff_mem_intPoints {ι : Type*} [Finite ι] {x : ι → ℝ}
    (hx : x ∈ ratPoints ι) : ratDenom x = 1 ↔ x ∈ intPoints ι := by
  simpa using ratDenom_dvd_iff hx (q := 1)

/-- Every integer point $x \in \mathbb{Z}^\iota$ ($\iota$ finite) has `ratDenom x = 1`. -/
theorem ratDenom_mem_intPoints {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : x ∈ intPoints ι) :
    ratDenom x = 1 := (ratDenom_eq_one_iff_mem_intPoints (intPoints_subset_ratPoints ι hx)).mpr hx

/-- Every convex polytope in a real vector space has finitely many extreme points. -/
theorem finite_extremePoints_of_isPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    (hP : Convex.IsPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := Convex.isPolytope_iff.mp hP
  exact S.finite_toSet.subset extremePoints_convexHull_subset

end RatDenom

/-! ### 2. Half-open simplicial cones, fundamental parallelepipeds, and Ehrhart rationality -/

section SimplicialCones

private def validWeights {d : ℕ} (S : Finset (Fin (d + 1))) (lam : Fin (d + 1) → ℝ) : Prop :=
  ∀ a, if a ∈ S then 0 < lam a else 0 ≤ lam a

private lemma validWeights_nonneg {d : ℕ} {S : Finset (Fin (d + 1))} {lam : Fin (d + 1) → ℝ}
    (h : validWeights S lam) (a : Fin (d + 1)) : 0 ≤ lam a := by
  have ha := h a; split_ifs at ha <;> [exact ha.le; exact ha]

private def fundWeights {d : ℕ} (S : Finset (Fin (d + 1))) (mu : Fin (d + 1) → ℝ) : Prop :=
  ∀ a, if a ∈ S then 0 < mu a ∧ mu a ≤ 1 else 0 ≤ mu a ∧ mu a < 1

private lemma fundWeights_bounds {d : ℕ} {S : Finset (Fin (d + 1))} {mu : Fin (d + 1) → ℝ}
    (h : fundWeights S mu) (a : Fin (d + 1)) : 0 ≤ mu a ∧ mu a ≤ 1 := by
  have ha := h a; split_ifs at ha <;> exact ⟨by linarith, by linarith⟩

private lemma exists_decomp_weights {d : ℕ} (S : Finset (Fin (d + 1))) {lam : Fin (d + 1) → ℝ}
    (hlam : validWeights S lam) :
    ∃ (k : Fin (d + 1) → ℕ) (mu : Fin (d + 1) → ℝ),
      (∀ a, lam a = (k a : ℝ) + mu a) ∧ fundWeights S mu := by
  classical
  have hex : ∀ a : Fin (d + 1), ∃ (ka : ℕ) (mua : ℝ), lam a = (ka : ℝ) + mua ∧
      (if a ∈ S then 0 < mua ∧ mua ≤ 1 else 0 ≤ mua ∧ mua < 1) := fun a ↦ by
    have ha := hlam a
    by_cases hmem : a ∈ S
    · simp only [hmem, ↓reduceIte] at ha ⊢; have hc : 1 ≤ ⌈lam a⌉₊ := Nat.ceil_pos.mpr ha
      refine ⟨⌈lam a⌉₊ - 1, lam a - ((⌈lam a⌉₊ - 1 : ℕ) : ℝ), by ring, ?_, ?_⟩ <;>
        rw [Nat.cast_sub hc, Nat.cast_one]
      · linarith [Nat.ceil_lt_add_one ha.le]
      · linarith [Nat.le_ceil (lam a)]
    · simp only [hmem, ↓reduceIte] at ha ⊢
      exact ⟨⌊lam a⌋₊, lam a - (⌊lam a⌋₊ : ℝ), by ring,
        sub_nonneg.mpr (Nat.floor_le ha), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (lam a))⟩
  choose k mu heq hmu using hex; exact ⟨k, mu, heq, hmu⟩

private lemma decomp_weights_unique {d : ℕ} {S : Finset (Fin (d + 1))} {k₁ k₂ : Fin (d + 1) → ℕ}
    {mu₁ mu₂ : Fin (d + 1) → ℝ} (h₁ : fundWeights S mu₁) (h₂ : fundWeights S mu₂)
    (heq : ∀ a, (k₁ a : ℝ) + mu₁ a = (k₂ a : ℝ) + mu₂ a) : k₁ = k₂ ∧ mu₁ = mu₂ := by
  have hk : ∀ a, k₁ a = k₂ a := fun a ↦ by
    have ha₁ := h₁ a; have ha₂ := h₂ a; have hae := heq a
    have hd1 : -1 < (((k₁ a : ℤ) - (k₂ a : ℤ) : ℤ) : ℝ) := by
      split_ifs at ha₁ ha₂ <;> push_cast <;> linarith
    have hd2 : (((k₁ a : ℤ) - (k₂ a : ℤ) : ℤ) : ℝ) < 1 := by
      split_ifs at ha₁ ha₂ <;> push_cast <;> linarith
    have : (-1 : ℤ) < (k₁ a : ℤ) - (k₂ a : ℤ) := by exact_mod_cast hd1
    have : (k₁ a : ℤ) - (k₂ a : ℤ) < 1 := by exact_mod_cast hd2
    omega
  exact ⟨funext hk, funext fun a ↦ by have := heq a; rw [hk a] at this; linarith⟩

private def coneSet {d : ℕ} {ι : Type*} (s : Fin (d + 1) → (ι → ℝ))
    (S : Finset (Fin (d + 1))) (n : ℕ) : Set (ι → ℤ) :=
  {z | ∃ lam : Fin (d + 1) → ℝ, validWeights S lam ∧
    ∑ a, lam a * (ratDenom (s a) : ℝ) = (n : ℝ) ∧
    ∀ i, ∑ a, lam a * ((ratDenom (s a) : ℝ) * s a i) = (z i : ℝ)}

private lemma coneSet_eq_latticeSet_of_pos {d : ℕ} {ι : Type*} [Finite ι]
    {s : Fin (d + 1) → (ι → ℝ)} (hrat : Set.range s ⊆ ratPoints ι)
    (S : Finset (Fin (d + 1))) {n : ℕ} (hn : 0 < n) :
    coneSet s S n = latticeSet (Convex.halfOpenSimplex s S) n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqpos : ∀ a, (0 : ℝ) < (ratDenom (s a) : ℝ) := fun a ↦
    Nat.cast_pos.mpr (ratDenom_pos (hrat ⟨a, rfl⟩))
  ext z; simp only [coneSet, Set.mem_ofPred_eq, mem_latticeSet, Set.mem_smul_set,
    Convex.mem_halfOpenSimplex_iff]
  constructor
  · rintro ⟨lam, hlam, hsum, hz⟩
    let w : Fin (d + 1) → ℝ := fun a ↦ lam a * (ratDenom (s a) : ℝ) / (n : ℝ)
    have hw1 : ∑ a, w a = 1 := by simp only [w, ← Finset.sum_div, hsum, div_self hnpos.ne']
    have hwpos : validWeights S w := fun a ↦ by
      have ha := hlam a; split_ifs at ha ⊢ <;>
        [exact div_pos (mul_pos ha (hqpos a)) hnpos;
         exact div_nonneg (mul_nonneg ha (hqpos a).le) hnpos.le]
    refine ⟨Finset.univ.affineCombination ℝ s w, ⟨w, hw1, hwpos, rfl⟩, funext fun i ↦ ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← hz i, Finset.mul_sum, w]
    exact Finset.sum_congr rfl fun a _ ↦ by field_simp [hnpos.ne']
  · rintro ⟨x, ⟨w, hw1, hwpos, rfl⟩, hnx⟩
    let lam : Fin (d + 1) → ℝ := fun a ↦ (n : ℝ) * w a / (ratDenom (s a) : ℝ)
    have hlam : validWeights S lam := fun a ↦ by
      have ha := hwpos a; split_ifs at ha ⊢ <;>
        [exact div_pos (mul_pos hnpos ha) (hqpos a);
         exact div_nonneg (mul_nonneg hnpos.le ha) (hqpos a).le]
    have hmul : ∀ a, lam a * (ratDenom (s a) : ℝ) = (n : ℝ) * w a := fun a ↦
      div_mul_cancel₀ _ (hqpos a).ne'
    refine ⟨lam, hlam, by simp_rw [hmul, ← Finset.mul_sum, hw1, mul_one], fun i ↦ ?_⟩
    have hi := (congrFun hnx i).symm
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1] at hi
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum] at hi
    rw [hi]; exact Finset.sum_congr rfl fun a _ ↦ by rw [← mul_assoc, hmul a, mul_assoc]

private lemma coneSet_zero_ncard {d : ℕ} {ι : Type*} [Finite ι] {s : Fin (d + 1) → (ι → ℝ)}
    (hrat : Set.range s ⊆ ratPoints ι) (S : Finset (Fin (d + 1))) :
    (coneSet s S 0).ncard = if S = ∅ then 1 else 0 := by
  have hqpos : ∀ a, (0 : ℝ) < (ratDenom (s a) : ℝ) := fun a ↦
    Nat.cast_pos.mpr (ratDenom_pos (hrat ⟨a, rfl⟩))
  split_ifs with hS
  · subst hS; suffices coneSet s ∅ 0 = {0} by rw [this, Set.ncard_singleton]
    ext z; simp only [coneSet, Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_singleton_iff]
    refine ⟨fun ⟨lam, hlam, hsum, hz⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, fun _ ↦ by simp, by simp, by simp⟩⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (validWeights_nonneg hlam a) (hqpos a).le).mp hsum
    have hlam0 : ∀ a, lam a = 0 := fun a ↦
      (mul_eq_zero.mp (hzero a (Finset.mem_univ a))).resolve_right (hqpos a).ne'
    ext i; have hi := hz i; simp [hlam0] at hi; exact_mod_cast hi.symm
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    suffices coneSet s S 0 = ∅ by rw [this, Set.ncard_empty]
    ext z; simp only [coneSet, Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨lam, hlam, hsum, -⟩
    have hpos := Finset.sum_pos' (fun a _ ↦ mul_nonneg (validWeights_nonneg hlam a) (hqpos a).le)
      ⟨a₀, Finset.mem_univ a₀, mul_pos (by simpa [ha₀] using hlam a₀) (hqpos a₀)⟩
    linarith

private noncomputable def liftVec {d : ℕ} {ι : Type*} (s : Fin (d + 1) → (ι → ℝ))
    (a : Fin (d + 1)) : (ι → ℝ) × ℝ :=
  ((ratDenom (s a) : ℝ) • s a, (ratDenom (s a) : ℝ))

private lemma linearIndependent_liftVec {d : ℕ} {ι : Type*} [Finite ι]
    {s : Fin (d + 1) → (ι → ℝ)} (hs : AffineIndependent ℝ s)
    (hrat : Set.range s ⊆ ratPoints ι) : LinearIndependent ℝ (liftVec s) := by
  rw [Fintype.linearIndependent_iff]; intro c hc a
  let w : Fin (d + 1) → ℝ := fun b ↦ c b * (ratDenom (s b) : ℝ)
  have hw0 : ∑ b, w b = 0 := by simpa [liftVec, w, Prod.snd_sum] using congrArg Prod.snd hc
  have hws : ∑ b, w b • s b = 0 := by
    simpa [liftVec, w, smul_smul, Prod.fst_sum] using congrArg Prod.fst hc
  have hwa := affineIndependent_iff.mp hs Finset.univ w hw0 hws a (Finset.mem_univ a)
  exact (mul_eq_zero.mp hwa).resolve_right
    (Nat.cast_ne_zero.mpr (ratDenom_pos (hrat ⟨a, rfl⟩)).ne')

private noncomputable def fundBox {d : ℕ} {ι : Type*} (s : Fin (d + 1) → (ι → ℝ))
    (S : Finset (Fin (d + 1))) : Set ((ι → ℤ) × ℕ) :=
  {p | ∃ mu : Fin (d + 1) → ℝ, fundWeights S mu ∧
    ∑ a, mu a * (ratDenom (s a) : ℝ) = (p.2 : ℝ) ∧
    ∀ i, ∑ a, mu a * ((ratDenom (s a) : ℝ) * s a i) = (p.1 i : ℝ)}

private lemma snd_lt_of_mem_fundBox {d : ℕ} {ι : Type*} [Finite ι]
    {s : Fin (d + 1) → (ι → ℝ)} (hrat : Set.range s ⊆ ratPoints ι)
    {S : Finset (Fin (d + 1))} (hS : S ≠ Finset.univ) {p : (ι → ℤ) × ℕ}
    (hp : p ∈ fundBox s S) : p.2 < ∑ a, ratDenom (s a) := by
  obtain ⟨mu, hmu, hsum, -⟩ := hp
  have hex : ∃ a₀ : Fin (d + 1), a₀ ∉ S := by
    by_contra h; push Not at h; exact hS (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨a₀, ha₀⟩ := hex
  have hqpos : ∀ a, (0 : ℝ) < (ratDenom (s a) : ℝ) := fun a ↦
    Nat.cast_pos.mpr (ratDenom_pos (hrat ⟨a, rfl⟩))
  have hlt : (p.2 : ℝ) < ∑ a, (ratDenom (s a) : ℝ) := by
    rw [← hsum]
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · simpa using mul_le_mul_of_nonneg_right (fundWeights_bounds hmu a).2 (hqpos a).le
    · simpa using mul_lt_mul_of_pos_right
        (by simpa [ha₀] using hmu a₀ : 0 ≤ mu a₀ ∧ mu a₀ < 1).2 (hqpos a₀)
  rw [← Nat.cast_sum] at hlt; exact_mod_cast hlt

private lemma finite_fundBox {d : ℕ} {ι : Type*} [Finite ι] {s : Fin (d + 1) → (ι → ℝ)}
    (hrat : Set.range s ⊆ ratPoints ι) {S : Finset (Fin (d + 1))} (hS : S ≠ Finset.univ) :
    (fundBox s S).Finite := by
  let _ := Fintype.ofFinite ι
  let M : ι → ℤ := fun i ↦ ⌈∑ a : Fin (d + 1), |(ratDenom (s a) : ℝ) * s a i|⌉
  refine ((Set.Finite.pi fun i : ι ↦ Set.finite_Icc (-M i) (M i)).prod
    (Set.finite_Iio (∑ a, ratDenom (s a)))).subset
    fun p hp ↦ ⟨fun i _ ↦ ?_, snd_lt_of_mem_fundBox hrat hS hp⟩
  obtain ⟨mu, hmu, -, hzi⟩ := hp
  have habs : |(p.1 i : ℝ)| ≤ (M i : ℝ) := by
    rw [← hzi i]; refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ ↦ ?_).trans (Int.le_ceil _))
    rw [abs_mul, abs_of_nonneg (fundWeights_bounds hmu a).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (fundWeights_bounds hmu a).2
  exact ⟨by exact_mod_cast (abs_le.mp habs).1, by exact_mod_cast (abs_le.mp habs).2⟩

private noncomputable def intVert {d : ℕ} {ι : Type*} (s : Fin (d + 1) → (ι → ℝ))
    (a : Fin (d + 1)) (i : ι) : ℤ := ⌊(ratDenom (s a) : ℝ) * s a i⌋

private lemma intVert_cast {d : ℕ} {ι : Type*} [Finite ι] {s : Fin (d + 1) → (ι → ℝ)}
    (hrat : Set.range s ⊆ ratPoints ι) (a : Fin (d + 1)) (i : ι) :
    (intVert s a i : ℝ) = (ratDenom (s a) : ℝ) * s a i :=
  mem_intPoints_iff_floor_eq.mp (smul_mem_intPoints_ratDenom (hrat ⟨a, rfl⟩)) i

private noncomputable def mapToCone {d : ℕ} {ι : Type*} (s : Fin (d + 1) → (ι → ℝ))
    (kp : (Fin (d + 1) → ℕ) × ((ι → ℤ) × ℕ)) : ι → ℤ :=
  fun i ↦ kp.2.1 i + ∑ a, (kp.1 a : ℤ) * intVert s a i

private noncomputable def tileFinset {d : ℕ} {ι : Type*} (q : Fin (d + 1) → ℕ)
    (F : Finset ((ι → ℤ) × ℕ)) (A : Finset (Fin (d + 1))) (n : ℕ) :
    Finset ((Fin (d + 1) → ℕ) × ((ι → ℤ) × ℕ)) :=
  ((Fintype.piFinset fun a ↦ if a ∈ A then Finset.range (n + 1) else {0}) ×ˢ F).filter
    fun kp ↦ kp.2.2 + ∑ a, kp.1 a * q a = n

private lemma mem_tileFinset_iff {d : ℕ} {ι : Type*} {q : Fin (d + 1) → ℕ}
    (hq : ∀ a, 0 < q a) {F : Finset ((ι → ℤ) × ℕ)} {A : Finset (Fin (d + 1))} {n : ℕ}
    {kp : (Fin (d + 1) → ℕ) × ((ι → ℤ) × ℕ)} :
    kp ∈ tileFinset q F A n ↔
      (∀ a, a ∉ A → kp.1 a = 0) ∧ kp.2 ∈ F ∧ kp.2.2 + ∑ a, kp.1 a * q a = n := by
  simp only [tileFinset, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun ⟨⟨hk, hp⟩, hsum⟩ ↦ ⟨fun a ha ↦ ?_, hp, hsum⟩,
      fun ⟨hk0, hp, hsum⟩ ↦ ⟨⟨fun a ↦ ?_, hp⟩, hsum⟩⟩
  · simpa only [ha, ↓reduceIte, Finset.mem_singleton] using hk a
  · by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte, Finset.mem_range]
      have h1 := Nat.le_mul_of_pos_right (kp.1 a) (hq a)
      have h2 := Finset.single_le_sum (f := fun b ↦ kp.1 b * q b)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    · simp [ha, hk0 a ha]

private lemma coneSet_bijection {d : ℕ} {ι : Type*} [Finite ι] {s : Fin (d + 1) → (ι → ℝ)}
    (hs : AffineIndependent ℝ s) (hrat : Set.range s ⊆ ratPoints ι)
    {S : Finset (Fin (d + 1))} (F : Finset ((ι → ℤ) × ℕ))
    (hF : (F : Set ((ι → ℤ) × ℕ)) = fundBox s S) (n : ℕ) :
    (coneSet s S n).Finite ∧
      (coneSet s S n).ncard = (tileFinset (fun a ↦ ratDenom (s a)) F Finset.univ n).card := by
  let _ := Fintype.ofFinite ι
  let q : Fin (d + 1) → ℕ := fun a ↦ ratDenom (s a)
  have hq : ∀ a, 0 < q a := fun a ↦ ratDenom_pos (hrat ⟨a, rfl⟩)
  let T := tileFinset q F Finset.univ n
  have hlin := linearIndependent_liftVec hs hrat
  have hmem_cone : ∀ kp ∈ T, mapToCone s kp ∈ coneSet s S n := by
    rintro ⟨k, z', n'⟩ hkp; obtain ⟨-, hpF', hsum⟩ := (mem_tileFinset_iff hq).mp hkp
    obtain ⟨mu, hmu, hmu_n, hmu_z⟩ := (hF ▸ Finset.mem_coe.mpr hpF' : (z', n') ∈ fundBox s S)
    refine ⟨fun a ↦ (k a : ℝ) + mu a, fun a ↦ ?_, ?_, fun i ↦ ?_⟩
    · have ha := hmu a; split_ifs at ha ⊢ <;>
        [exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha.1;
         exact add_nonneg (Nat.cast_nonneg _) ha.1]
    · have hn_eq : ((n' + ∑ a, k a * q a : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsum
      simp_rw [add_mul, Finset.sum_add_distrib, hmu_n]; push_cast [q] at hn_eq ⊢; linarith
    · simp only [mapToCone, add_mul, Finset.sum_add_distrib, hmu_z i, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, intVert_cast hrat]; ring
  have hinj : ∀ kp₁ ∈ T, ∀ kp₂ ∈ T, mapToCone s kp₁ = mapToCone s kp₂ → kp₁ = kp₂ := by
    rintro ⟨k₁, z₁, n₁⟩ h₁ ⟨k₂, z₂, n₂⟩ h₂ heq
    obtain ⟨-, hp₁, hs₁⟩ := (mem_tileFinset_iff hq).mp h₁
    obtain ⟨-, hp₂, hs₂⟩ := (mem_tileFinset_iff hq).mp h₂
    obtain ⟨mu₁, hmu₁, hn₁, hz₁⟩ := (hF ▸ Finset.mem_coe.mpr hp₁ : (z₁, n₁) ∈ fundBox s S)
    obtain ⟨mu₂, hmu₂, hn₂, hz₂⟩ := (hF ▸ Finset.mem_coe.mpr hp₂ : (z₂, n₂) ∈ fundBox s S)
    let lam₁ : Fin (d + 1) → ℝ := fun a ↦ (k₁ a : ℝ) + mu₁ a
    let lam₂ : Fin (d + 1) → ℝ := fun a ↦ (k₂ a : ℝ) + mu₂ a
    have hsum_lift : ∑ a, lam₁ a • liftVec s a = ∑ a, lam₂ a • liftVec s a := by
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          liftVec, lam₁, lam₂, add_mul, Finset.sum_add_distrib, hz₁ i, hz₂ i]
        simpa [mapToCone, intVert_cast hrat, add_comm] using
          congrArg (fun f : ι → ℤ ↦ (f i : ℝ)) heq
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, liftVec, lam₁, lam₂, add_mul,
          Finset.sum_add_distrib, hn₁, hn₂]
        have hc₁ : ((n₁ + ∑ a, k₁ a * q a : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hs₁
        have hc₂ : ((n₂ + ∑ a, k₂ a * q a : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hs₂
        push_cast [q] at hc₁ hc₂; linarith
    have hlam_eq : ∀ a, lam₁ a = lam₂ a := fun a ↦ sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp hlin (fun b ↦ lam₁ b - lam₂ b)
        (by simp only [sub_smul, Finset.sum_sub_distrib, hsum_lift, sub_self]) a)
    obtain ⟨rfl, rfl⟩ := decomp_weights_unique hmu₁ hmu₂ hlam_eq
    have hz_eq : z₁ = z₂ := funext fun i ↦ by
      have hi := hz₁ i; rw [hz₂ i] at hi; exact_mod_cast hi.symm
    have hn_eq : n₁ = n₂ := by rw [hn₂] at hn₁; exact_mod_cast hn₁.symm
    subst hz_eq hn_eq; rfl
  have hsurj : ∀ z ∈ coneSet s S n, ∃ kp ∈ T, mapToCone s kp = z := by
    rintro z ⟨lam, hlam, hsum_n, hsum_z⟩
    obtain ⟨k, mu, hdecomp, hmu⟩ := exists_decomp_weights S hlam
    have hmu_nn : 0 ≤ ∑ a, mu a * (q a : ℝ) := Finset.sum_nonneg fun a _ ↦
      mul_nonneg (fundWeights_bounds hmu a).1 (Nat.cast_nonneg _)
    have hk_le : ∑ a, k a * q a ≤ n := by
      have hc : ((∑ a, k a * q a : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [← hsum_n]; simp_rw [hdecomp, add_mul, Finset.sum_add_distrib]
        push_cast [q]; dsimp only [q] at hmu_nn; linarith
      exact_mod_cast hc
    let p : (ι → ℤ) × ℕ := (fun i ↦ z i - ∑ a, (k a : ℤ) * intVert s a i, n - ∑ a, k a * q a)
    have hp_mem : p ∈ fundBox s S := ⟨mu, hmu, by
      rw [Nat.cast_sub hk_le, ← hsum_n]; simp_rw [hdecomp, add_mul, Finset.sum_add_distrib]
      push_cast [q]; ring, fun i ↦ by
      simp only [p, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        intVert_cast hrat, ← hsum_z i, hdecomp, add_mul, Finset.sum_add_distrib]; ring⟩
    refine ⟨(k, p), (mem_tileFinset_iff hq).mpr ⟨fun _ h ↦ absurd (Finset.mem_univ _) h,
      Finset.mem_coe.mp (hF.symm ▸ hp_mem), Nat.sub_add_cancel hk_le⟩,
      funext fun i ↦ by simp [mapToCone, p]⟩
  have himg : (T.image (mapToCone s) : Set (ι → ℤ)) = coneSet s S n := by
    ext z; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨kp, hkp, heq⟩ ↦ heq ▸ hmem_cone kp hkp, hsurj z⟩
  exact ⟨himg ▸ (T.image (mapToCone s)).finite_toSet,
    by rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]⟩

private lemma sum_update_mul {d : ℕ} (k : Fin (d + 1) → ℕ) (q : Fin (d + 1) → ℕ)
    (a₀ : Fin (d + 1)) (v : ℕ) :
    ∑ a, Function.update k a₀ v a * q a + k a₀ * q a₀ = ∑ a, k a * q a + v * q a₀ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
    ← Finset.add_sum_erase _ (fun a ↦ k a * q a) (Finset.mem_univ a₀), Function.update_self,
    Finset.sum_congr rfl fun a ha ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]]
  omega

private lemma one_sub_X_pow_mul_tileSeries {d : ℕ} {ι : Type*} {q : Fin (d + 1) → ℕ}
    (hq : ∀ a, 0 < q a) (F : Finset ((ι → ℤ) × ℕ)) {A : Finset (Fin (d + 1))}
    {a₀ : Fin (d + 1)} (ha₀ : a₀ ∉ A) :
    (1 - PowerSeries.X ^ q a₀ : PowerSeries ℝ) *
      PowerSeries.mk (fun n ↦ ((tileFinset q F (insert a₀ A) n).card : ℝ)) =
      PowerSeries.mk (fun n ↦ ((tileFinset q F A n).card : ℝ)) := by
  classical
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hqn
  · let T_all := tileFinset q F (insert a₀ A) n
    let T_zero := T_all.filter fun kp ↦ kp.1 a₀ = 0
    let T_pos := T_all.filter fun kp ↦ kp.1 a₀ ≠ 0
    have hpart : T_all.card = T_zero.card + T_pos.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hzero_eq : T_zero = tileFinset q F A n := by
      ext kp; simp only [T_zero, T_all, Finset.mem_filter, mem_tileFinset_iff hq]
      refine ⟨fun ⟨⟨hk0, hp, hs⟩, ha⟩ ↦ ⟨fun b hb ↦ ?_, hp, hs⟩,
        fun ⟨hk0, hp, hs⟩ ↦ ⟨⟨fun b hb ↦ hk0 b fun h ↦ hb (Finset.mem_insert_of_mem h),
          hp, hs⟩, hk0 a₀ ha₀⟩⟩
      by_cases hb0 : b = a₀
      · exact hb0 ▸ ha
      · exact hk0 b fun h ↦ (Finset.mem_insert.mp h).elim hb0 hb
    have hpos_card : T_pos.card = (tileFinset q F (insert a₀ A) (n - q a₀)).card := by
      refine Finset.card_bij (fun kp _ ↦ (Function.update kp.1 a₀ (kp.1 a₀ - 1), kp.2))
        (fun kp hkp ↦ ?_) (fun kp₁ h₁ kp₂ h₂ heq ↦ ?_) (fun kp' hkp' ↦ ?_)
      · simp only [T_pos, T_all, Finset.mem_filter, mem_tileFinset_iff hq] at hkp ⊢
        rcases hkp with ⟨⟨hk0, hp, hsum⟩, hne0⟩
        have h1 : 1 ≤ kp.1 a₀ := Nat.pos_of_ne_zero hne0
        have hle : q a₀ ≤ kp.1 a₀ * q a₀ := by simpa using Nat.mul_le_mul_right (q a₀) h1
        have hupd := sum_update_mul kp.1 q a₀ (kp.1 a₀ - 1)
        rw [Nat.sub_mul, one_mul] at hupd
        refine ⟨fun b hb ↦ ?_, hp, by omega⟩
        rw [Function.update_of_ne fun (h : b = a₀) ↦ hb (h ▸ Finset.mem_insert_self a₀ A)]
        exact hk0 b hb
      · simp only [T_pos, T_all, Finset.mem_filter] at h₁ h₂
        obtain ⟨heq1, heq2⟩ := Prod.ext_iff.mp heq
        refine Prod.ext (funext fun b ↦ ?_) heq2
        have hb := congrFun heq1 b
        by_cases hb0 : b = a₀
        · subst hb0; simp only [Function.update_self] at hb
          have := Nat.pos_of_ne_zero h₁.2; have := Nat.pos_of_ne_zero h₂.2; omega
        · simpa [hb0] using hb
      · rw [mem_tileFinset_iff hq] at hkp'; rcases hkp' with ⟨hk0, hp, hsum⟩
        have hupd := sum_update_mul kp'.1 q a₀ (kp'.1 a₀ + 1)
        rw [add_mul, one_mul] at hupd
        refine ⟨(Function.update kp'.1 a₀ (kp'.1 a₀ + 1), kp'.2), ?_,
          Prod.ext (funext fun b ↦ by by_cases hb0 : b = a₀ <;> simp [hb0]) rfl⟩
        simp only [T_pos, T_all, Finset.mem_filter, mem_tileFinset_iff hq]
        refine ⟨⟨fun b hb ↦ ?_, hp, by omega⟩, by simp⟩
        rw [Function.update_of_ne fun (h : b = a₀) ↦ hb (h ▸ Finset.mem_insert_self a₀ A)]
        exact hk0 b hb
    rw [PowerSeries.coeff_mk, hpart, hzero_eq, hpos_card]; push_cast; ring
  · have heq_set : tileFinset q F (insert a₀ A) n = tileFinset q F A n := by
      ext kp; simp only [mem_tileFinset_iff hq]
      refine ⟨fun ⟨hk0, hp, hs⟩ ↦ ⟨fun b hb ↦ ?_, hp, hs⟩,
        fun ⟨hk0, hp, hs⟩ ↦ ⟨fun b hb ↦ hk0 b fun h ↦ hb (Finset.mem_insert_of_mem h), hp, hs⟩⟩
      by_cases hb0 : b = a₀
      · subst hb0; by_contra hne
        have h1 : q b ≤ kp.1 b * q b := by
          simpa using Nat.mul_le_mul_right (q b) (Nat.pos_of_ne_zero hne)
        have h2 := Finset.single_le_sum (f := fun a ↦ kp.1 a * q a)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
        omega
      · exact hk0 b fun h ↦ (Finset.mem_insert.mp h).elim hb0 hb
    rw [heq_set, sub_zero]

private lemma prod_one_sub_X_pow_mul_coneSeries {d : ℕ} {ι : Type*} [Finite ι]
    {s : Fin (d + 1) → (ι → ℝ)} (hs : AffineIndependent ℝ s)
    (hrat : Set.range s ⊆ ratPoints ι) {S : Finset (Fin (d + 1))} (hS : S ≠ Finset.univ) :
    ∃ B : ℝ[X], 1 ≤ B.eval 1 ∧ B.natDegree < ∑ a, ratDenom (s a) ∧
      ((∏ a : Fin (d + 1), (1 - Polynomial.X ^ ratDenom (s a)) : ℝ[X]) : PowerSeries ℝ) *
        PowerSeries.mk (fun n ↦ ((coneSet s S n).ncard : ℝ)) = (B : PowerSeries ℝ) := by
  classical
  let _ := Fintype.ofFinite ι
  let q : Fin (d + 1) → ℕ := fun a ↦ ratDenom (s a)
  have hq : ∀ a, 0 < q a := fun a ↦ ratDenom_pos (hrat ⟨a, rfl⟩)
  let F : Finset ((ι → ℤ) × ℕ) := (finite_fundBox hrat hS).toFinset
  have hF : (F : Set ((ι → ℤ) × ℕ)) = fundBox s S := Set.Finite.coe_toFinset _
  have hFne : F.Nonempty := by
    let P0 : ℕ := ∏ b : Fin (d + 1), q b
    let lamN : Fin (d + 1) → ℕ := fun a ↦ ∏ b ∈ Finset.univ.erase a, q b
    have hmulP : ∀ a, lamN a * ratDenom (s a) = P0 := fun a ↦ by
      rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ a)
    let N : ℕ := (d + 1) * P0
    have hz₀ : (fun i ↦ ∑ a, (lamN a : ℤ) * intVert s a i) ∈ coneSet s S N := by
      refine ⟨fun a ↦ (lamN a : ℝ), fun a ↦ ?_, ?_, fun i ↦ by simp [intVert_cast hrat]⟩
      · have hp : (0 : ℝ) < (lamN a : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun b _ ↦ hq b)
        split_ifs <;> [exact hp; exact hp.le]
      · simp_rw [← Nat.cast_mul, ← Nat.cast_sum, hmulP]; simp [N]
    obtain ⟨hfin, hcard⟩ := coneSet_bijection hs hrat F hF N
    have hpos : 0 < (tileFinset q F Finset.univ N).card :=
      hcard ▸ (Set.ncard_pos hfin).mpr ⟨_, hz₀⟩
    obtain ⟨kp, hkp⟩ := Finset.card_pos.mp hpos
    exact ⟨kp.2, ((mem_tileFinset_iff hq).mp hkp).2.1⟩
  let B : ℝ[X] := ∑ p ∈ F, Polynomial.X ^ p.2
  have hBeval1 : 1 ≤ B.eval 1 := by
    have hev : B.eval 1 = (F.card : ℝ) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom]
    rw [hev]; exact_mod_cast hFne.card_pos
  have hBdeg : B.natDegree < ∑ a, q a := by
    have hsum_pos : 0 < ∑ a, q a := Finset.sum_pos (fun a _ ↦ hq a) Finset.univ_nonempty
    have hle : B.natDegree ≤ ∑ a, q a - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le F _ fun p hp ↦ by
        rw [Polynomial.natDegree_X_pow]
        have hp_lt : p.2 < ∑ a, q a := snd_lt_of_mem_fundBox hrat hS (hF ▸ Finset.mem_coe.mpr hp)
        omega
    omega
  have hind : ∀ A : Finset (Fin (d + 1)),
      ((∏ a ∈ A, (1 - Polynomial.X ^ q a) : ℝ[X]) : PowerSeries ℝ) *
        PowerSeries.mk (fun n ↦ ((tileFinset q F A n).card : ℝ)) = (B : PowerSeries ℝ) := by
    intro A; refine Finset.induction_on A ?_ fun a₀ A ha₀ ih ↦ ?_
    · simp only [Finset.prod_empty, Polynomial.coe_one, one_mul]
      ext n; rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
      simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_boole]
      congr 1; refine Finset.card_bij (fun kp _ ↦ kp.2)
        (fun kp hkp ↦ ?_) (fun kp₁ h₁ kp₂ h₂ heq ↦ ?_) (fun p hp ↦ ?_)
      · obtain ⟨hk0, hp, hs⟩ := (mem_tileFinset_iff hq).mp hkp
        have hs0 : ∑ a, kp.1 a * q a = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by rw [hk0 a (Finset.notMem_empty a), zero_mul]
        exact Finset.mem_filter.mpr ⟨hp, by omega⟩
      · obtain ⟨hk1, -⟩ := (mem_tileFinset_iff hq).mp h₁
        obtain ⟨hk2, -⟩ := (mem_tileFinset_iff hq).mp h₂
        exact Prod.ext (funext fun a ↦
          (hk1 a (Finset.notMem_empty a)).trans (hk2 a (Finset.notMem_empty a)).symm) heq
      · rcases Finset.mem_filter.mp hp with ⟨hpF, hpn⟩
        exact ⟨(0, p), (mem_tileFinset_iff hq).mpr ⟨fun _ _ ↦ rfl, hpF, by simp [hpn]⟩, rfl⟩
    · rw [Finset.prod_insert ha₀, Polynomial.coe_mul,
        mul_comm ((1 - Polynomial.X ^ q a₀ : ℝ[X]) : PowerSeries ℝ), mul_assoc,
        show ((1 - Polynomial.X ^ q a₀ : ℝ[X]) : PowerSeries ℝ) = 1 - PowerSeries.X ^ q a₀ by
          push_cast; rfl,
        one_sub_X_pow_mul_tileSeries hq F ha₀, ih]
  have hcone_eq : PowerSeries.mk (fun n ↦ ((coneSet s S n).ncard : ℝ)) =
      PowerSeries.mk (fun n ↦ ((tileFinset q F Finset.univ n).card : ℝ)) := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact congrArg Nat.cast (coneSet_bijection hs hrat F hF n).2
  exact ⟨B, hBeval1, hBdeg, hcone_eq ▸ hind Finset.univ⟩

private lemma ncard_iUnion_fin {α : Type*} {m : ℕ} (A : Fin m → Set α)
    (hfin : ∀ j, (A j).Finite)
    (hdisj : Set.Pairwise Set.univ fun i j ↦ Disjoint (A i) (A j)) :
    (⋃ j, A j).ncard = ∑ j, (A j).ncard := by
  classical
  let F : Fin m → Finset α := fun j ↦ (hfin j).toFinset
  have hA : ∀ j, (F j : Set α) = A j := fun j ↦ Set.Finite.coe_toFinset _
  have hunion : (⋃ j, A j) = ↑(Finset.univ.biUnion F) := by ext x; simp [← hA]
  have hFdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) F :=
    fun i _ j _ hij ↦ by
      change Disjoint (F i) (F j); rw [← Finset.disjoint_coe, hA i, hA j]
      exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hFdisj]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hA j, Set.ncard_coe_finset]

private lemma exists_simplex_series_decomp {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hrat : P.extremePoints ℝ ⊆ ratPoints ι) :
    ∃ (m : ℕ) (s : Fin m → Fin (affineDim P + 1) → (ι → ℝ))
      (strict : Fin m → Finset (Fin (affineDim P + 1))) (B : Fin m → ℝ[X]),
      0 < m ∧ (∀ j, AffineIndependent ℝ (s j)) ∧ (∀ j, Set.range (s j) ⊆ P.extremePoints ℝ) ∧
      (∀ j, 1 ≤ (B j).eval 1) ∧ (∀ j, (B j).natDegree < ∑ a, ratDenom (s j a)) ∧
      (∀ j, ((∏ a, (1 - Polynomial.X ^ ratDenom (s j a)) : ℝ[X]) : PowerSeries ℝ) *
        PowerSeries.mk (fun n ↦ ((coneSet (s j) (strict j) n).ncard : ℝ)) =
        (B j : PowerSeries ℝ)) ∧
      ehrhartSeries P =
        ∑ j : Fin m, PowerSeries.mk (fun n ↦ ((coneSet (s j) (strict j) n).ncard : ℝ)) := by
  let _ := Fintype.ofFinite ι
  simp only [affineDim_def]
  obtain ⟨m, s, strict, hmpos, hsind, hsext, hstrict, huniq, hcov, hdisj, -, -⟩ :=
    Convex.exists_halfOpenSimplex_decomp hP hne
  choose B hB1 hBdeg hBser using fun j ↦
    prod_one_sub_X_pow_mul_coneSeries (hsind j) ((hsext j).trans hrat) (hstrict j)
  refine ⟨m, s, strict, B, hmpos, hsind, hsext, hB1, hBdeg, hBser, ?_⟩
  ext n; rw [coeff_ehrhartSeries, map_sum]; simp only [PowerSeries.coeff_mk, ← Nat.cast_sum]
  congr 1; rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ehrCount_zero hne]; obtain ⟨j₀, hj₀, hj₀_uniq⟩ := huniq
    rw [Finset.sum_eq_single j₀]
    · rw [coneSet_zero_ncard ((hsext j₀).trans hrat), hj₀]; rfl
    · intro j _ hjne; rw [coneSet_zero_ncard ((hsext j).trans hrat)]
      split_ifs with h
      · exact absurd (hj₀_uniq j h) hjne
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  · rw [ehrCount_def]
    let A : Fin m → Set (ι → ℤ) := fun j ↦ latticeSet (Convex.halfOpenSimplex (s j) (strict j)) n
    have hlatt_cov : latticeSet P n = ⋃ j, A j := by
      ext z; simp only [A, mem_latticeSet, hcov, Set.smul_set_iUnion, Set.mem_iUnion]
    have hAfin : ∀ j, (A j).Finite := fun j ↦
      (finite_latticeSet_of_isBounded hP.isBounded n).subset (hlatt_cov ▸ Set.subset_iUnion A j)
    have hAdisj : Set.Pairwise Set.univ fun i j ↦ Disjoint (A i) (A j) := fun i _ j _ hij ↦ by
      change Disjoint (A i) (A j); rw [Set.disjoint_left]
      rintro z ⟨x₁, hx₁, hnx₁⟩ ⟨x₂, hx₂, hnx₂⟩
      have hx_eq := smul_right_injective (ι → ℝ) (Nat.cast_ne_zero.mpr hn.ne')
        (hnx₁.trans hnx₂.symm)
      exact Set.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hij) hx₁ (hx_eq ▸ hx₂)
    rw [hlatt_cov, ncard_iUnion_fin A hAfin hAdisj]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg Set.ncard
      (coneSet_eq_latticeSet_of_pos ((hsext j).trans hrat) (strict j) hn).symm

private lemma poly_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ[X]) :
    ((∑ a ∈ s, f a : ℝ[X]) : PowerSeries ℝ) = ∑ a ∈ s, (f a : PowerSeries ℝ) := by
  ext n; simp [Polynomial.coeff_coe]

private lemma one_sub_X_pow_ne_zero_and_natDegree {q : ℕ} (hq : 0 < q) :
    (1 - Polynomial.X ^ q : ℝ[X]) ≠ 0 ∧ (1 - Polynomial.X ^ q : ℝ[X]).natDegree = q := by
  have hcoeff_q : (1 - Polynomial.X ^ q : ℝ[X]).coeff q = -1 := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, hq.ne',
      ↓reduceIte, zero_sub]
  have hne : (1 - Polynomial.X ^ q : ℝ[X]) ≠ 0 := fun h ↦ by simp [h] at hcoeff_q
  refine ⟨hne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by linarith))⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  have hn0 : ¬ n = 0 := by omega
  have hnq : ¬ n = q := by omega
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, hn0, hnq,
    ↓reduceIte, sub_zero]

private lemma prod_one_sub_X_pow_ne_zero_and_natDegree {α : Type*}
    (W : Finset α) {f : α → ℕ} (hf : ∀ a ∈ W, 0 < f a) :
    (∏ a ∈ W, (1 - Polynomial.X ^ f a : ℝ[X])) ≠ 0 ∧
      (∏ a ∈ W, (1 - Polynomial.X ^ f a : ℝ[X])).natDegree = ∑ a ∈ W, f a := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert a₀ W ha₀ ih =>
    have hf₀ := one_sub_X_pow_ne_zero_and_natDegree (hf a₀ (Finset.mem_insert_self a₀ W))
    have ih' := ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert ha₀, Finset.sum_insert ha₀]
    exact ⟨mul_ne_zero hf₀.1 ih'.1, by rw [Polynomial.natDegree_mul hf₀.1 ih'.1, hf₀.2, ih'.2]⟩

private lemma eval_zero_prod_one_sub_X_pow {α : Type*} (W : Finset α) {f : α → ℕ}
    (hf : ∀ a ∈ W, 0 < f a) :
    (∏ a ∈ W, (1 - Polynomial.X ^ f a : ℝ[X])).eval 0 = 1 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_one fun a ha ↦ by simp [zero_pow (hf a ha).ne']

/-- **Ehrhart rationality over the product of vertex-denominator binomials**: for a nonempty
convex polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) with rational extreme points
$\widehat{V} = \mathrm{ext}(P)$, multiplying $\mathrm{Ehr}_P(X)$ by
$\prod_{\gamma \in \widehat{V}} (1 - X^{q(\gamma)})$ yields a polynomial $R(X)$ with
$R(0) = 1$ and strictly smaller degree. -/
theorem exists_ehrhartSeries_prod_ratDenom {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hrat : P.extremePoints ℝ ⊆ ratPoints ι)
    {Vhat : Finset (ι → ℝ)} (hVhat : (Vhat : Set (ι → ℝ)) = P.extremePoints ℝ) :
    ∃ R : ℝ[X], R.eval 0 = 1 ∧
      R.natDegree < (∏ γ ∈ Vhat, (1 - (Polynomial.X : ℝ[X]) ^ ratDenom γ)).natDegree ∧
      ((∏ γ ∈ Vhat, (1 - Polynomial.X ^ ratDenom γ) : ℝ[X]) : PowerSeries ℝ) *
        ehrhartSeries P = (R : PowerSeries ℝ) := by
  classical
  obtain ⟨m, s, strict, B, hmpos, hsind, hsext, -, hBdeg, hBser, hser⟩ :=
    exists_simplex_series_decomp hP hne hrat
  let Sj : Fin m → Finset (ι → ℝ) := fun j ↦ Finset.univ.image (s j)
  have hSj_sub : ∀ j, Sj j ⊆ Vhat := fun j γ hγ ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hγ
    exact Finset.mem_coe.mp (hVhat.symm ▸ hsext j ⟨a, rfl⟩)
  let Cj : Fin m → ℝ[X] := fun j ↦ ∏ γ ∈ Vhat \ Sj j, (1 - Polynomial.X ^ ratDenom γ)
  let T : ℝ[X] := ∏ γ ∈ Vhat, (1 - Polynomial.X ^ ratDenom γ)
  have hT_split : ∀ j, T = Cj j * ∏ a, (1 - Polynomial.X ^ ratDenom (s j a)) := fun j ↦ by
    have himg : ∏ γ ∈ Sj j, (1 - Polynomial.X ^ ratDenom γ : ℝ[X]) =
        ∏ a, (1 - Polynomial.X ^ ratDenom (s j a)) :=
      Finset.prod_image fun a _ b _ hab ↦ (hsind j).injective hab
    exact (Finset.prod_sdiff (hSj_sub j)).symm.trans (by rw [himg])
  let R : ℝ[X] := ∑ j : Fin m, Cj j * B j
  have hTR : (T : PowerSeries ℝ) * ehrhartSeries P = (R : PowerSeries ℝ) := by
    rw [hser, Finset.mul_sum, poly_coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hT_split j, Polynomial.coe_mul, mul_assoc, hBser j, Polynomial.coe_mul]
  have hqV : ∀ γ ∈ Vhat, 0 < ratDenom γ := fun γ hγ ↦
    ratDenom_pos (hrat (hVhat ▸ Finset.mem_coe.mpr hγ))
  have hT0 : T.eval 0 = 1 := eval_zero_prod_one_sub_X_pow Vhat hqV
  have hR0 : R.eval 0 = 1 := by
    have hc0 := congrArg PowerSeries.constantCoeff hTR
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hT0, one_mul, coeff_ehrhartSeries, ehrCount_zero hne,
      Nat.cast_one, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero] at hc0
    exact hc0.symm
  have hVne : Vhat.Nonempty :=
    ⟨s ⟨0, hmpos⟩ 0, hSj_sub ⟨0, hmpos⟩ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩
  have hTdeg_pos : 0 < T.natDegree := by
    rw [(prod_one_sub_X_pow_ne_zero_and_natDegree Vhat hqV).2]; exact Finset.sum_pos hqV hVne
  have hRdeg : R.natDegree < T.natDegree := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_)
      (Nat.sub_lt hTdeg_pos zero_lt_one)
    by_cases hBz : B j = 0
    · simp [hBz]
    · have hCj := prod_one_sub_X_pow_ne_zero_and_natDegree (Vhat \ Sj j)
        fun γ hγ ↦ hqV γ (Finset.sdiff_subset hγ)
      have hDj := prod_one_sub_X_pow_ne_zero_and_natDegree Finset.univ
        fun a _ ↦ ratDenom_pos (((hsext j).trans hrat) ⟨a, rfl⟩)
      have hTsum : T.natDegree = (Cj j).natDegree + ∑ a, ratDenom (s j a) := by
        rw [hT_split j, Polynomial.natDegree_mul hCj.1 hDj.1, hCj.2, hDj.2]
      have hsum_pos : 0 < ∑ a, ratDenom (s j a) := Finset.sum_pos
        (fun a _ ↦ ratDenom_pos (((hsext j).trans hrat) ⟨a, rfl⟩)) Finset.univ_nonempty
      have hmul_le := Polynomial.natDegree_mul_le (p := Cj j) (q := B j)
      have hBj := hBdeg j
      omega
  exact ⟨R, hR0, hRdeg, hTR⟩

end SimplicialCones

/-! ### 3. Lowest-terms rational presentation and complex pole-order bounds -/

section LowestTerms

private lemma coe_poly_eq_iff {A B : ℝ[X]} :
    (A : PowerSeries ℝ) = (B : PowerSeries ℝ) ↔ A = B :=
  ⟨fun h ↦ by ext n; simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) h,
    fun h ↦ h ▸ rfl⟩

private lemma poly_mul_eq_of_powerSeries {S : PowerSeries ℝ} {M₁ Q₁ M₂ Q₂ : ℝ[X]}
    (h₁ : (Q₁ : PowerSeries ℝ) * S = (M₁ : PowerSeries ℝ))
    (h₂ : (Q₂ : PowerSeries ℝ) * S = (M₂ : PowerSeries ℝ)) : Q₂ * M₁ = Q₁ * M₂ :=
  coe_poly_eq_iff.mp <| by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h₁, ← h₂]; ring

private lemma poly_coe_mul_eq_zero_right {g : ℝ[X]} (hg : g ≠ 0) {F : PowerSeries ℝ}
    (h : (g : PowerSeries ℝ) * F = 0) : F = 0 := by
  suffices ∀ n : ℕ, F.coeff n = 0 from PowerSeries.ext fun n ↦ by rw [this n, map_zero]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff (g.natTrailingDegree + n)) h
    rw [PowerSeries.coeff_mul, map_zero, Finset.sum_eq_single (g.natTrailingDegree, n)] at hcoeff
    · rw [Polynomial.coeff_coe] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_left (Polynomial.trailingCoeff_ne_zero.mpr hg)
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      dsimp only at hij
      rcases lt_trichotomy i g.natTrailingDegree with hi | rfl | hi
      · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi, zero_mul]
      · have hj : j = n := by omega
        exact absurd (hj ▸ rfl) hne
      · rw [ih j (by omega), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma eq_of_dvd_of_eval_zero_eq_one {P Q : ℝ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hPQ : P ∣ Q) (hQP : Q ∣ P) : P = Q := by
  obtain ⟨u, rfl⟩ := hPQ; obtain ⟨v, hPv⟩ := hQP
  have hPne : P ≠ 0 := fun h ↦ by simp [h] at hP0
  have huv : u * v = 1 := mul_left_cancel₀ hPne (by
    calc P * (u * v) = P * u * v := (mul_assoc P u v).symm
      _ = P * 1 := by rw [← hPv, mul_one])
  have hu_eq : u = Polynomial.C (u.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨v, huv⟩))
  have hu0 : u.eval 0 = 1 := by simpa [hP0] using hQ0
  rw [hu_eq, hu0, Polynomial.C_1, mul_one]

/-- **Existence and uniqueness of the lowest-terms Ehrhart rational presentation**: for every
nonempty convex polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) with rational extreme
points, there exists a unique coprime pair $(M, Q) \in \mathbb{R}[X] \times \mathbb{R}[X]$
satisfying $Q(0) = 1$ and
$Q(X)\, \mathrm{Ehr}_P(X) = M(X)$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem existsUnique_ehrhartSeries_lowest_terms {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hrat : P.extremePoints ℝ ⊆ ratPoints ι) :
    ∃! pq : ℝ[X] × ℝ[X], pq.2.eval 0 = 1 ∧ IsCoprime pq.1 pq.2 ∧
      (pq.2 : PowerSeries ℝ) * ehrhartSeries P = (pq.1 : PowerSeries ℝ) := by
  classical
  let Vhat : Finset (ι → ℝ) := (finite_extremePoints_of_isPolytope hP).toFinset
  have hVhat : (Vhat : Set (ι → ℝ)) = P.extremePoints ℝ := Set.Finite.coe_toFinset _
  obtain ⟨R, hR0, -, hTR⟩ := exists_ehrhartSeries_prod_ratDenom hP hne hrat hVhat
  let T : ℝ[X] := ∏ γ ∈ Vhat, (1 - Polynomial.X ^ ratDenom γ)
  have hT0 : T.eval 0 = 1 := eval_zero_prod_one_sub_X_pow Vhat fun γ hγ ↦
    ratDenom_pos (hrat (hVhat ▸ Finset.mem_coe.mpr hγ))
  let g : ℝ[X] := EuclideanDomain.gcd R T
  obtain ⟨M₀, hRM₀⟩ := EuclideanDomain.gcd_dvd_left R T
  obtain ⟨Q₀, hTQ₀⟩ := EuclideanDomain.gcd_dvd_right R T
  have hgQ₀ : g.eval 0 * Q₀.eval 0 = 1 := by
    simpa [Polynomial.eval_mul, g] using (congrArg (Polynomial.eval 0) hTQ₀).symm.trans hT0
  have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hgQ₀
  have hQ₀_ne : Q₀.eval 0 ≠ 0 := fun h ↦ by simp [h] at hgQ₀
  let c : ℝ := (Q₀.eval 0)⁻¹
  let M : ℝ[X] := Polynomial.C c * M₀
  let Q : ℝ[X] := Polynomial.C c * Q₀
  have hQ0 : Q.eval 0 = 1 := by simp [Q, c, inv_mul_cancel₀ hQ₀_ne]
  have hcop : IsCoprime M Q := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab R T
    change g = R * EuclideanDomain.gcdA R T + T * EuclideanDomain.gcdB R T at hbez
    have h1 : EuclideanDomain.gcdA R T * M₀ + EuclideanDomain.gcdB R T * Q₀ = 1 :=
      mul_left_cancel₀ hg_ne <| by
        calc g * (EuclideanDomain.gcdA R T * M₀ + EuclideanDomain.gcdB R T * Q₀)
            = (g * M₀) * EuclideanDomain.gcdA R T + (g * Q₀) * EuclideanDomain.gcdB R T := by ring
          _ = g * 1 := by rw [← hRM₀, ← hTQ₀, ← hbez, mul_one]
    refine ⟨Polynomial.C (Q₀.eval 0) * EuclideanDomain.gcdA R T,
      Polynomial.C (Q₀.eval 0) * EuclideanDomain.gcdB R T, ?_⟩
    have hc : Polynomial.C (Q₀.eval 0) * Polynomial.C c = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hQ₀_ne, Polynomial.C_1]
    calc Polynomial.C (Q₀.eval 0) * EuclideanDomain.gcdA R T * (Polynomial.C c * M₀) +
          Polynomial.C (Q₀.eval 0) * EuclideanDomain.gcdB R T * (Polynomial.C c * Q₀)
        = (Polynomial.C (Q₀.eval 0) * Polynomial.C c) *
            (EuclideanDomain.gcdA R T * M₀ + EuclideanDomain.gcdB R T * Q₀) := by ring
      _ = 1 := by rw [hc, h1, one_mul]
  have hQM : (Q : PowerSeries ℝ) * ehrhartSeries P = (M : PowerSeries ℝ) := by
    let g' : ℝ[X] := Polynomial.C (Q₀.eval 0) * g
    have hg'_ne : g' ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hQ₀_ne) hg_ne
    have hTg' : T = g' * Q := by
      calc T = g * ((Polynomial.C (Q₀.eval 0) * Polynomial.C c) * Q₀) := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hQ₀_ne, Polynomial.C_1, one_mul, ← hTQ₀]
        _ = g' * Q := by simp only [g', Q]; ring
    have hRg' : R = g' * M := by
      calc R = g * ((Polynomial.C (Q₀.eval 0) * Polynomial.C c) * M₀) := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hQ₀_ne, Polynomial.C_1, one_mul, ← hRM₀]
        _ = g' * M := by simp only [g', M]; ring
    have hprod_zero : (g' : PowerSeries ℝ) *
        ((Q : PowerSeries ℝ) * ehrhartSeries P - (M : PowerSeries ℝ)) = 0 := by
      rw [mul_sub, ← mul_assoc, ← Polynomial.coe_mul, ← hTg', hTR, ← Polynomial.coe_mul,
        ← hRg', sub_self]
    exact sub_eq_zero.mp (poly_coe_mul_eq_zero_right hg'_ne hprod_zero)
  refine ⟨(M, Q), ⟨hQ0, hcop, hQM⟩, ?_⟩
  rintro ⟨M', Q'⟩ ⟨hQ'0, hcop', hQ'M'⟩
  have hcross : Q' * M = Q * M' := poly_mul_eq_of_powerSeries hQM hQ'M'
  have hQeq : Q = Q' := eq_of_dvd_of_eval_zero_eq_one hQ0 hQ'0
    (hcop.symm.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right Q M'))
    (hcop'.symm.dvd_of_dvd_mul_right (hcross.symm ▸ dvd_mul_right Q' M))
  subst hQeq
  exact Prod.ext (mul_left_cancel₀ (fun h ↦ by simp [h] at hQ0) hcross.symm) rfl

private lemma one_sub_X_mul_geom_sum (q : ℕ) :
    (1 - Polynomial.X : ℝ[X]) * (∑ r ∈ Finset.range q, Polynomial.X ^ r) =
      1 - Polynomial.X ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma eval_geom_sum_pos_of_nonneg {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    0 < (∑ r ∈ Finset.range q, (Polynomial.X : ℝ[X]) ^ r).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_pos' (fun r _ ↦ by simp [Polynomial.coe_evalRingHom, pow_nonneg hx])
    ⟨0, Finset.mem_range.mpr hq, by simp [Polynomial.coe_evalRingHom]⟩

private lemma isCoprime_one_sub_X_of_eval_one_ne_zero {W : ℝ[X]} (hW : W.eval 1 ≠ 0) :
    IsCoprime (1 - Polynomial.X : ℝ[X]) W := by
  obtain ⟨K, hK⟩ := Polynomial.dvd_iff_isRoot.mpr
    (by simp : (W - Polynomial.C (W.eval 1)).eval 1 = 0)
  refine ⟨Polynomial.C (W.eval 1)⁻¹ * K, Polynomial.C (W.eval 1)⁻¹, ?_⟩
  have h1 : (1 - Polynomial.X) * K + W = Polynomial.C (W.eval 1) := by
    rw [map_one Polynomial.C] at hK
    calc (1 - Polynomial.X) * K + W = (W - Polynomial.C (W.eval 1)) - (Polynomial.X - 1) * K +
          Polynomial.C (W.eval 1) := by ring
      _ = Polynomial.C (W.eval 1) := by rw [hK, sub_self, zero_add]
  calc Polynomial.C (W.eval 1)⁻¹ * K * (1 - Polynomial.X) + Polynomial.C (W.eval 1)⁻¹ * W
      = Polynomial.C (W.eval 1)⁻¹ * ((1 - Polynomial.X) * K + W) := by ring
    _ = 1 := by rw [h1, ← Polynomial.C_mul, inv_mul_cancel₀ hW, Polynomial.C_1]

private lemma rootMultiplicity_one_sub_X_pow_le_one {q : ℕ} (hq : 0 < q) (z : ℂ) :
    (1 - Polynomial.X ^ q : ℂ[X]).rootMultiplicity z ≤ 1 := by
  have hne : (1 - Polynomial.X ^ q : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp [zero_pow hq.ne'] at this
  rw [Polynomial.rootMultiplicity_le_iff hne]; rintro ⟨K, hK⟩
  have hzq : z ^ q = 1 := by
    have h0 : 1 - z ^ q = 0 := by simpa using congrArg (Polynomial.eval z) hK
    exact (sub_eq_zero.mp h0).symm
  have hz_ne : z ≠ 0 := fun hz ↦ by rw [hz, zero_pow hq.ne'] at hzq; exact zero_ne_one hzq
  have hlhs : (Polynomial.derivative (1 - Polynomial.X ^ q : ℂ[X])).eval z =
      -(q : ℂ) * z ^ (q - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
      zero_sub]; simp
  have hrhs : (Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ 2 * K)).eval z = 0 := by
    rw [pow_two, mul_assoc, Polynomial.derivative_mul]; simp
  have hderiv := congrArg (fun p : ℂ[X] ↦ (Polynomial.derivative p).eval z) hK
  rw [hlhs, hrhs] at hderiv
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne')) (pow_ne_zero _ hz_ne) hderiv

private lemma rootMultiplicity_prod_le {n : ℕ} (g : Fin n → ℂ[X]) (z : ℂ)
    (hne : ∀ a, g a ≠ 0) (hle : ∀ a, (g a).rootMultiplicity z ≤ 1) :
    (∏ a : Fin n, g a) ≠ 0 ∧ (∏ a : Fin n, g a).rootMultiplicity z ≤ n := by
  suffices ∀ A : Finset (Fin n),
      (∏ a ∈ A, g a) ≠ 0 ∧ (∏ a ∈ A, g a).rootMultiplicity z ≤ A.card by
    simpa using this Finset.univ
  intro A; induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    exact ⟨one_ne_zero, by rw [Polynomial.rootMultiplicity_eq_zero (by simp)]⟩
  | insert a₀ A ha₀ ih =>
    rw [Finset.prod_insert ha₀, Finset.card_insert_of_notMem ha₀]
    have hmul_ne : g a₀ * ∏ a ∈ A, g a ≠ 0 := mul_ne_zero (hne a₀) ih.1
    refine ⟨hmul_ne, ?_⟩
    rw [Polynomial.rootMultiplicity_mul hmul_ne, add_comm A.card 1]
    exact Nat.add_le_add (hle a₀) ih.2

/-- **Lowest-terms Ehrhart denominator and pole-order specification**: for any nonempty convex
polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) with rational extreme points
$\widehat{V} = \mathrm{ext}(P)$ and lowest-terms presentation $(M, Q)$ ($Q(0) = 1$,
$\gcd(M, Q) = 1$, $Q\, \mathrm{Ehr}_P = M$), one has $M(0) = 1$, $M(1) > 0$, $\deg M < \deg Q$,
$Q \mid \prod_{\gamma \in \widehat{V}} (1 - X^{q(\gamma)})$, $(1 - X)^{d + 1} \mid Q$,
$(1 - X)^{d + 2} \nmid Q$, complex root multiplicity $\le d + 1$ everywhere, and exact root
multiplicity $d + 1$ at $z = 1$, where $d = \dim_{\mathrm{aff}}(P)$. -/
theorem ehrhartSeries_lowest_terms_spec {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hrat : P.extremePoints ℝ ⊆ ratPoints ι)
    {Vhat : Finset (ι → ℝ)} (hVhat : (Vhat : Set (ι → ℝ)) = P.extremePoints ℝ)
    {M Q : ℝ[X]} (hQ0 : Q.eval 0 = 1) (hcop : IsCoprime M Q)
    (heq : (Q : PowerSeries ℝ) * ehrhartSeries P = (M : PowerSeries ℝ)) :
    M.eval 0 = 1 ∧ 0 < M.eval 1 ∧ M.natDegree < Q.natDegree ∧
      Q ∣ (∏ γ ∈ Vhat, (1 - Polynomial.X ^ ratDenom γ)) ∧
      (1 - Polynomial.X) ^ (affineDim P + 1) ∣ Q ∧
      ¬ (1 - Polynomial.X) ^ (affineDim P + 2) ∣ Q ∧
      (∀ z : ℂ, (Q.map Complex.ofRealHom).rootMultiplicity z ≤ affineDim P + 1) ∧
      (Q.map Complex.ofRealHom).rootMultiplicity 1 = affineDim P + 1 := by
  classical
  let T : ℝ[X] := ∏ γ ∈ Vhat, (1 - Polynomial.X ^ ratDenom γ)
  have hT0 : T.eval 0 = 1 := eval_zero_prod_one_sub_X_pow Vhat fun γ hγ ↦
    ratDenom_pos (hrat (hVhat ▸ Finset.mem_coe.mpr hγ))
  obtain ⟨R, hR0, hRdeg_lt, hTR⟩ := exists_ehrhartSeries_prod_ratDenom hP hne hrat hVhat
  change R.natDegree < T.natDegree at hRdeg_lt
  have hTM : T * M = Q * R := poly_mul_eq_of_powerSeries heq hTR
  have hM0 : M.eval 0 = 1 := by
    simpa [hT0, hQ0, hR0] using congrArg (Polynomial.eval 0) hTM
  have hQdvdT : Q ∣ T :=
    hcop.symm.dvd_of_dvd_mul_left (by rw [mul_comm, hTM]; exact dvd_mul_right Q R)
  have hdeg_lt : M.natDegree < Q.natDegree := by
    have hdeg_eq : T.natDegree + M.natDegree = Q.natDegree + R.natDegree := by
      rw [← Polynomial.natDegree_mul (fun h ↦ by simp [h] at hT0) (fun h ↦ by simp [h] at hM0),
        hTM, Polynomial.natDegree_mul (fun h ↦ by simp [h] at hQ0) (fun h ↦ by simp [h] at hR0)]
    omega
  obtain ⟨m, s, strict, B, hmpos, -, hsext, hB1, -, hBser, hser⟩ :=
    exists_simplex_series_decomp hP hne hrat
  have _ : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  let d : ℕ := affineDim P
  let q : Fin m → Fin (d + 1) → ℕ := fun j a ↦ ratDenom (s j a)
  have hq_pos : ∀ j a, 0 < q j a := fun j a ↦ ratDenom_pos (((hsext j).trans hrat) ⟨a, rfl⟩)
  let D : Fin m → ℝ[X] := fun j ↦ ∏ a : Fin (d + 1), (1 - Polynomial.X ^ q j a)
  let U : Fin m → ℝ[X] := fun j ↦
    ∏ a : Fin (d + 1), ∑ r ∈ Finset.range (q j a), Polynomial.X ^ r
  have hDU : ∀ j, D j = (1 - Polynomial.X) ^ (d + 1) * U j := fun j ↦ by
    rw [show D j = ∏ a : Fin (d + 1),
        ((1 - Polynomial.X : ℝ[X]) * ∑ r ∈ Finset.range (q j a), Polynomial.X ^ r) from
      Finset.prod_congr rfl fun a _ ↦ (one_sub_X_mul_geom_sum (q j a)).symm,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hU_pos : ∀ (j : Fin m) {x : ℝ}, 0 ≤ x → 0 < (U j).eval x := fun j {x} hx ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_pos fun a _ ↦ eval_geom_sum_pos_of_nonneg (hq_pos j a) hx
  let Uprod : ℝ[X] := ∏ j : Fin m, U j
  let Uhat : Fin m → ℝ[X] := fun j ↦ ∏ i ∈ Finset.univ.erase j, U i
  have hU_split : ∀ j, Uprod = Uhat j * U j := fun j ↦
    (Finset.mul_prod_erase Finset.univ U (Finset.mem_univ j)).symm.trans (mul_comm _ _)
  let W : ℝ[X] := ∑ j : Fin m, Uhat j * B j
  have hUW_ser : (((1 - Polynomial.X) ^ (d + 1) * Uprod : ℝ[X]) : PowerSeries ℝ) *
      ehrhartSeries P = (W : PowerSeries ℝ) := by
    rw [hser, Finset.mul_sum, poly_coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hfac : (1 - Polynomial.X) ^ (d + 1) * Uprod = Uhat j * D j := by
        rw [hU_split j, hDU j]; ring
      rw [hfac, Polynomial.coe_mul, mul_assoc, hBser j, Polynomial.coe_mul]
  have hmaster : ((1 - Polynomial.X) ^ (d + 1) * Uprod) * M = Q * W :=
    poly_mul_eq_of_powerSeries heq hUW_ser
  have hW1_pos : 0 < W.eval 1 := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_pos (Finset.prod_pos fun i _ ↦ hU_pos i zero_le_one)
      (lt_of_lt_of_le zero_lt_one (hB1 j))
  have hpole_dvd : (1 - Polynomial.X) ^ (d + 1) ∣ Q :=
    (isCoprime_one_sub_X_of_eval_one_ne_zero hW1_pos.ne').pow_left.dvd_of_dvd_mul_left
      ⟨Uprod * M, by rw [mul_comm W Q, ← hmaster, mul_assoc]⟩
  obtain ⟨Q₁, hQQ₁⟩ := hpole_dvd
  have h1X_ne : (1 - Polynomial.X : ℝ[X]) ≠ 0 := by
    simpa using (one_sub_X_pow_ne_zero_and_natDegree zero_lt_one).1
  have h1X_pow_ne : ((1 - Polynomial.X : ℝ[X]) ^ (d + 1)) ≠ 0 := pow_ne_zero _ h1X_ne
  have hUprod_M : Uprod * M = Q₁ * W := mul_left_cancel₀ h1X_pow_ne <| by
    calc (1 - Polynomial.X) ^ (d + 1) * (Uprod * M) = Q * W := by rw [← mul_assoc, hmaster]
      _ = (1 - Polynomial.X) ^ (d + 1) * (Q₁ * W) := by rw [hQQ₁, mul_assoc]
  have hQ₁_dvd_U : Q₁ ∣ Uprod := by
    obtain ⟨H, hH⟩ :=
      hcop.symm.dvd_of_dvd_mul_left (by rw [mul_comm, hmaster]; exact dvd_mul_right Q W)
    exact ⟨H, mul_left_cancel₀ h1X_pow_ne (by rw [hH, hQQ₁, mul_assoc])⟩
  obtain ⟨H, hUH⟩ := hQ₁_dvd_U
  have hUprod_pos : ∀ {x : ℝ}, 0 ≤ x → 0 < Uprod.eval x := fun hx ↦ by
    rw [Polynomial.eval_prod]; exact Finset.prod_pos fun j _ ↦ hU_pos j hx
  have hQ₁_ne_on : ∀ x ∈ Set.Icc (0 : ℝ) 1, Q₁.eval x ≠ 0 := fun x hx h0 ↦ by
    have := hUprod_pos hx.1; rw [hUH, Polynomial.eval_mul, h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hQ₁_0 : Q₁.eval 0 = 1 := by
    simpa [hQ0] using (congrArg (Polynomial.eval 0) hQQ₁).symm
  have hQ₁_1_pos : 0 < Q₁.eval 1 := by
    rcases lt_trichotomy (Q₁.eval 1) 0 with hlt | heq1 | hgt
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' zero_le_one Q₁.continuous.continuousOn
        ⟨hlt.le, by rw [hQ₁_0]; norm_num⟩
      exact absurd hx0 (hQ₁_ne_on x hx)
    · exact absurd heq1 (hQ₁_ne_on 1 ⟨zero_le_one, le_rfl⟩)
    · exact hgt
  have hnot_d2 : ¬ (1 - Polynomial.X) ^ (d + 2) ∣ Q := by
    rintro ⟨K, hK⟩
    have hQ₁K : Q₁ = (1 - Polynomial.X) * K := mul_left_cancel₀ h1X_pow_ne <| by
      rw [← hQQ₁, hK, pow_succ]; ring
    have := congrArg (Polynomial.eval 1) hQ₁K; simp at this; linarith
  have hM1_pos : 0 < M.eval 1 :=
    (mul_pos_iff_of_pos_left (hUprod_pos zero_le_one)).mp <| by
      rw [← Polynomial.eval_mul, hUprod_M, Polynomial.eval_mul]
      exact mul_pos hQ₁_1_pos hW1_pos
  have hmult1 : (Q.map Complex.ofRealHom).rootMultiplicity 1 = d + 1 := by
    let Q₁C : ℂ[X] := (-1 : ℂ[X]) ^ (d + 1) * Q₁.map Complex.ofRealHom
    have hQC_fac : Q.map Complex.ofRealHom =
        Q₁C * (Polynomial.X - Polynomial.C (1 : ℂ)) ^ (d + 1) := by
      rw [hQQ₁, Polynomial.map_mul, Polynomial.map_pow]
      simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Q₁C, map_one]
      rw [show (1 - Polynomial.X : ℂ[X]) = (-1 : ℂ[X]) * (Polynomial.X - 1) by ring, mul_pow]
      ring
    have hQ₁C_eval1 : Q₁C.eval 1 ≠ 0 := by
      simp only [Q₁C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
        Polynomial.eval_one]
      have hcast : (Q₁.map Complex.ofRealHom).eval (1 : ℂ) = (↑(Q₁.eval 1) : ℂ) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_one]; rfl
      rw [hcast]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Complex.ofReal_ne_zero.mpr hQ₁_1_pos.ne')
    rw [hQC_fac, Polynomial.rootMultiplicity_mul_X_sub_C_pow (fun h ↦ hQ₁C_eval1 (by simp [h])),
      Polynomial.rootMultiplicity_eq_zero hQ₁C_eval1, zero_add]
  have hmult_le : ∀ z : ℂ, (Q.map Complex.ofRealHom).rootMultiplicity z ≤ d + 1 := fun z ↦ by
    let Dprod : ℝ[X] := ∏ j : Fin m, D j
    let Dhat : Fin m → ℝ[X] := fun j ↦ ∏ i ∈ Finset.univ.erase j, D i
    have hD_split : ∀ j, Dprod = Dhat j * D j := fun j ↦
      (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ j)).symm.trans (mul_comm _ _)
    let W_D : ℝ[X] := ∑ j : Fin m, Dhat j * B j
    have hD_ser : (Dprod : PowerSeries ℝ) * ehrhartSeries P = (W_D : PowerSeries ℝ) := by
      rw [hser, Finset.mul_sum, poly_coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hD_split j, Polynomial.coe_mul, mul_assoc, hBser j, Polynomial.coe_mul]
    have hDM : Dprod * M = Q * W_D := poly_mul_eq_of_powerSeries heq hD_ser
    let DC : Fin m → ℂ[X] := fun j ↦ (D j).map Complex.ofRealHom
    have hDC_mult : ∀ j, DC j ≠ 0 ∧ (DC j).rootMultiplicity z ≤ d + 1 := fun j ↦ by
      have heqDC : DC j = ∏ a : Fin (d + 1), (1 - Polynomial.X ^ q j a : ℂ[X]) := by
        simp [DC, D, Polynomial.map_prod]
      rw [heqDC]
      refine rootMultiplicity_prod_le _ z (fun a h ↦ ?_)
        fun a ↦ rootMultiplicity_one_sub_X_pow_le_one (hq_pos j a) z
      have := congrArg (Polynomial.eval 0) h; simp [zero_pow (hq_pos j a).ne'] at this
    let r : Fin m → ℕ := fun j ↦ (DC j).rootMultiplicity z
    choose G hDC_G hG_ndvd using fun j ↦
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (DC j) (hDC_mult j).1 z
    let L : ℂ[X] := Polynomial.X - Polynomial.C z
    have hL_ne : L ≠ 0 := Polynomial.X_sub_C_ne_zero z
    let Rsum : ℕ := ∑ j : Fin m, r j
    let Gprod : ℂ[X] := ∏ j : Fin m, G j
    let Ghat : Fin m → ℂ[X] := fun j ↦ ∏ i ∈ Finset.univ.erase j, G i
    have hDC_prod : Dprod.map Complex.ofRealHom = L ^ Rsum * Gprod := by
      rw [Polynomial.map_prod]
      have h1 : (∏ j : Fin m, (D j).map Complex.ofRealHom) = ∏ j : Fin m, (L ^ r j * G j) :=
        Finset.prod_congr rfl fun j _ ↦ hDC_G j
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hDhat_fac : ∀ j, L ^ (d + 1) * (Dhat j).map Complex.ofRealHom =
        L ^ Rsum * (L ^ (d + 1 - r j) * Ghat j) := fun j ↦ by
      rw [Polynomial.map_prod]
      have h1 : (∏ i ∈ Finset.univ.erase j, (D i).map Complex.ofRealHom) =
          ∏ i ∈ Finset.univ.erase j, (L ^ r i * G i) :=
        Finset.prod_congr rfl fun i _ ↦ hDC_G i
      have hr_sum := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
      have hexp : (d + 1) + ∑ i ∈ Finset.univ.erase j, r i = Rsum + (d + 1 - r j) := by
        have := (hDC_mult j).2; dsimp only [r, Rsum] at *; omega
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
        hexp, pow_add, mul_assoc]
    let MC : ℂ[X] := M.map Complex.ofRealHom
    let QC : ℂ[X] := Q.map Complex.ofRealHom
    have hcancel_Rsum : (L ^ (d + 1) * Gprod) * MC =
        QC * ∑ j : Fin m, L ^ (d + 1 - r j) * Ghat j * (B j).map Complex.ofRealHom := by
      refine mul_left_cancel₀ (pow_ne_zero Rsum hL_ne) ?_
      calc L ^ Rsum * ((L ^ (d + 1) * Gprod) * MC)
          = L ^ (d + 1) * (Dprod.map Complex.ofRealHom * MC) := by rw [hDC_prod]; ring
        _ = L ^ (d + 1) * (QC * W_D.map Complex.ofRealHom) := by
            rw [← Polynomial.map_mul, hDM, Polynomial.map_mul]
        _ = QC * ∑ j : Fin m, (L ^ (d + 1) * (Dhat j).map Complex.ofRealHom) *
              (B j).map Complex.ofRealHom := by
            simp only [W_D, Polynomial.map_sum, Polynomial.map_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = L ^ Rsum *
            (QC * ∑ j : Fin m, L ^ (d + 1 - r j) * Ghat j * (B j).map Complex.ofRealHom) := by
            simp only [hDhat_fac, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcopC : IsCoprime MC QC := by
      rcases hcop with ⟨u, v, huv⟩
      exact ⟨u.map Complex.ofRealHom, v.map Complex.ofRealHom, by
        simpa [Polynomial.map_add, Polynomial.map_mul, MC, QC] using
          congrArg (Polynomial.map Complex.ofRealHom) huv⟩
    obtain ⟨K, hK⟩ := hcopC.symm.dvd_of_dvd_mul_left (z := Gprod * L ^ (d + 1))
      (by rw [mul_comm MC, mul_comm Gprod, hcancel_Rsum]; exact dvd_mul_right QC _)
    have hGprod_eval : Gprod.eval z ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ fun hz0 ↦
        hG_ndvd j (Polynomial.dvd_iff_isRoot.mpr hz0)
    have hGprod_ne : Gprod ≠ 0 := fun h ↦ hGprod_eval (by simp [h])
    have hGL_ne : Gprod * L ^ (d + 1) ≠ 0 := mul_ne_zero hGprod_ne (pow_ne_zero _ hL_ne)
    have hle_mult : QC.rootMultiplicity z ≤ (Gprod * L ^ (d + 1)).rootMultiplicity z := by
      rw [hK, Polynomial.rootMultiplicity_mul (hK ▸ hGL_ne)]; exact Nat.le_add_right _ _
    simpa [L, Polynomial.rootMultiplicity_mul_X_sub_C_pow hGprod_ne,
      Polynomial.rootMultiplicity_eq_zero hGprod_eval] using hle_mult
  exact ⟨hM0, hM1_pos, hdeg_lt, hQdvdT, ⟨Q₁, hQQ₁⟩, hnot_d2, hmult_le, hmult1⟩

end LowestTerms

/-! ### 4. Integral polytope specialization and concrete 1D witnesses -/

section IntegralAndWitnesses

/-- **Integral polytope Ehrhart lowest-terms theorem**: for every nonempty convex polytope
$P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) whose extreme points lie in `intPoints ι`, the
lowest-terms Ehrhart denominator is $(1 - X)^{\dim_{\mathrm{aff}}(P) + 1}$ and the numerator is
$h^*(P; X)$ of degree at most $\dim_{\mathrm{aff}}(P)$, coprime to
$(1 - X)^{\dim_{\mathrm{aff}}(P) + 1}$. -/
theorem ehrhartSeries_lowest_terms_of_intPoints {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hint : P.extremePoints ℝ ⊆ intPoints ι) :
    IsCoprime (hStarPoly P) ((1 - Polynomial.X) ^ (affineDim P + 1)) ∧
      (((1 - Polynomial.X) ^ (affineDim P + 1) : ℝ[X]) : PowerSeries ℝ) * ehrhartSeries P =
        (hStarPoly P : PowerSeries ℝ) ∧
      (hStarPoly P).natDegree ≤ affineDim P := by
  classical
  have hrat : P.extremePoints ℝ ⊆ ratPoints ι := hint.trans (intPoints_subset_ratPoints ι)
  let Vhat : Finset (ι → ℝ) := (finite_extremePoints_of_isPolytope hP).toFinset
  have hVhat : (Vhat : Set (ι → ℝ)) = P.extremePoints ℝ := Set.Finite.coe_toFinset _
  obtain ⟨⟨M, Q⟩, ⟨hQ0, hcop, heq⟩, -⟩ := existsUnique_ehrhartSeries_lowest_terms hP hne hrat
  dsimp only at hQ0 hcop heq
  obtain ⟨-, -, hdeg, hQdvd, hpole_dvd, hnot_d2, -, -⟩ :=
    ehrhartSeries_lowest_terms_spec hP hne hrat hVhat hQ0 hcop heq
  have hprod_eq : (∏ γ ∈ Vhat, (1 - Polynomial.X ^ ratDenom γ : ℝ[X])) =
      (1 - Polynomial.X) ^ Vhat.card := by
    rw [Finset.prod_congr rfl fun γ hγ ↦ by
      rw [ratDenom_mem_intPoints (hint (hVhat ▸ Finset.mem_coe.mpr hγ)), pow_one],
      Finset.prod_const]
  rw [hprod_eq] at hQdvd
  let d := affineDim P
  obtain ⟨Q₁, hQQ₁⟩ := hpole_dvd; obtain ⟨K, hVK⟩ := hQdvd
  have hQ₁_eval1 : Q₁.eval 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨L, hL⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hL' : Q₁ = (1 - Polynomial.X) * (-L) := by
      calc Q₁ = (Polynomial.X - Polynomial.C 1) * L := hL
        _ = (1 - Polynomial.X) * (-L) := by rw [map_one Polynomial.C]; ring
    exact hnot_d2 ⟨-L, by rw [hQQ₁, hL', pow_succ]; ring⟩
  have hQ₁_unit : IsUnit Q₁ :=
    ((isCoprime_one_sub_X_of_eval_one_ne_zero hQ₁_eval1).pow_left).isUnit_of_dvd'
      ⟨(1 - Polynomial.X) ^ (affineDim P + 1) * K, by rw [hVK, hQQ₁]; ring⟩ dvd_rfl
  obtain ⟨v, hv⟩ := hQ₁_unit.exists_right_inv
  have hQ_eq : Q = (1 - Polynomial.X) ^ (affineDim P + 1) :=
    eq_of_dvd_of_eval_zero_eq_one hQ0 (by simp)
      ⟨v, by rw [hQQ₁, mul_assoc, hv, mul_one]⟩ ⟨Q₁, hQQ₁⟩
  subst hQ_eq
  have hQ_deg : ((1 - Polynomial.X : ℝ[X]) ^ (affineDim P + 1)).natDegree = affineDim P + 1 := by
    simpa using (prod_one_sub_X_pow_ne_zero_and_natDegree (Finset.range (affineDim P + 1))
      (f := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)).2
  have hMdeg : M.natDegree ≤ affineDim P := by rw [hQ_deg] at hdeg; omega
  have hser' : (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) * ehrhartSeries P =
      (M : PowerSeries ℝ) := by
    rwa [← show (((1 - Polynomial.X) ^ (affineDim P + 1) : ℝ[X]) : PowerSeries ℝ) =
      (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) by push_cast; rfl]
  have hhStar : hStarPoly P = M := hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries rfl hMdeg hser'
  exact ⟨hhStar ▸ hcop, hhStar ▸ heq, hhStar ▸ hMdeg⟩

/-- Every nonempty convex polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) whose extreme
points have integer coordinates satisfies `LatticePolytope.HasEhrhartRationalSeries P`. -/
theorem hasEhrhartRationalSeries_of_intPoints {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) (hne : P.Nonempty) (hint : P.extremePoints ℝ ⊆ intPoints ι) :
    HasEhrhartRationalSeries P := by
  obtain ⟨-, hser, -⟩ := ehrhartSeries_lowest_terms_of_intPoints hP hne hint
  rw [hasEhrhartRationalSeries_iff]
  rwa [← show (((1 - Polynomial.X) ^ (affineDim P + 1) : ℝ[X]) : PowerSeries ℝ) =
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1) by push_cast; rfl]

private lemma closedInterval_props {a b : ℝ} (hab : a < b) :
    let P : Set (Fin 1 → ℝ) := {x | a ≤ x 0 ∧ x 0 ≤ b}
    Convex.IsPolytope P ∧ P.Nonempty ∧
      P.extremePoints ℝ ⊆ ({fun _ ↦ a, fun _ ↦ b} : Set (Fin 1 → ℝ)) ∧ affineDim P = 1 := by
  classical
  intro P; let va : Fin 1 → ℝ := fun _ ↦ a; let vb : Fin 1 → ℝ := fun _ ↦ b
  let S : Finset (Fin 1 → ℝ) := {va, vb}
  have hconvP : Convex ℝ P := fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ u v hu hv huv ↦
    ⟨by
      change a ≤ u * x 0 + v * y 0
      have := mul_le_mul_of_nonneg_left hx1 hu; have := mul_le_mul_of_nonneg_left hy1 hv
      have : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
      linarith,
     by
      change u * x 0 + v * y 0 ≤ b
      have := mul_le_mul_of_nonneg_left hx2 hu; have := mul_le_mul_of_nonneg_left hy2 hv
      have : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
      linarith⟩
  have hhull : convexHull ℝ (S : Set (Fin 1 → ℝ)) = P := by
    refine Set.Subset.antisymm (convexHull_min ?_ hconvP) fun x ⟨hx1, hx2⟩ ↦ ?_
    · intro z hz; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;>
        exact ⟨by dsimp [va, vb]; linarith, by dsimp [va, vb]; linarith⟩
    · have hhd : 0 < b - a := sub_pos.mpr hab
      have hmem := (convex_convexHull ℝ (S : Set (Fin 1 → ℝ)))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self va {vb})))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb))))
        (div_nonneg (sub_nonneg.mpr hx2) hhd.le) (div_nonneg (sub_nonneg.mpr hx1) hhd.le)
        (by field_simp [hhd.ne']; ring)
      have heq : ((b - x 0) / (b - a)) • va + ((x 0 - a) / (b - a)) • vb = x := by
        ext i; fin_cases i; dsimp [va, vb]; field_simp [hhd.ne']; ring
      exact heq ▸ hmem
  have hint_ne : (interior P).Nonempty := by
    let xm : Fin 1 → ℝ := fun _ ↦ (a + b) / 2
    refine ⟨xm, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨(b - a) / 2, half_pos (sub_pos.mpr hab), fun y hy ↦ ?_⟩)⟩
    have hy0 : |y 0 - (a + b) / 2| < (b - a) / 2 :=
      lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs, dist_eq_norm, xm] using norm_le_pi_norm (y - xm) 0)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    exact ⟨by linarith [(abs_lt.mp hy0).1], by linarith [(abs_lt.mp hy0).2]⟩
  exact ⟨⟨S, hhull⟩, ⟨va, le_rfl, hab.le⟩,
    by rw [← hhull]; exact extremePoints_convexHull_subset.trans (by simp [S, va, vb]),
    by simpa using affineDim_eq_card_of_nonempty_interior hint_ne⟩

/-- Concrete witness on the integral unit interval $P = [0, 1] \subseteq \mathbb{R}^1$:
$\dim_{\mathrm{aff}}(P) = 1$, $h^*(P; X) = 1$, and lowest-terms presentation $1 / (1 - X)^2$. -/
theorem unitInterval_lowest_terms_witness :
    let P : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    Convex.IsPolytope P ∧ P.Nonempty ∧ P.extremePoints ℝ ⊆ intPoints (Fin 1) ∧
      affineDim P = 1 ∧ HasEhrhartRationalSeries P ∧ hStarPoly P = 1 ∧
      IsCoprime (1 : ℝ[X]) ((1 - Polynomial.X) ^ 2) ∧
      (((1 - Polynomial.X) ^ 2 : ℝ[X]) : PowerSeries ℝ) *
        ehrhartSeries P = (1 : PowerSeries ℝ) := by
  intro P
  obtain ⟨hP, hne, hext, hdim⟩ := closedInterval_props (zero_lt_one : (0 : ℝ) < 1)
  have hint : P.extremePoints ℝ ⊆ intPoints (Fin 1) := hext.trans fun x hx ↦ by
    rcases hx with rfl | rfl
    · exact ⟨0, by ext i; simp⟩
    · exact ⟨fun _ ↦ 1, by ext i; simp⟩
  obtain ⟨hcop, hser, hdeg⟩ := ehrhartSeries_lowest_terms_of_intPoints hP hne hint
  have hc1 : ehrCount P 1 = 2 := by
    let pair : Finset (Fin 1 → ℤ) := {0, fun _ ↦ 1}
    have hset : latticeSet P 1 = (pair : Set (Fin 1 → ℤ)) := by
      ext z; simp only [mem_latticeSet, Nat.cast_one, one_smul, P, Set.mem_ofPred_eq, pair,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz0, hz1⟩ ↦ ?_, ?_⟩
      · have h0 : 0 ≤ z 0 := by exact_mod_cast hz0
        have h1 : z 0 ≤ 1 := by exact_mod_cast hz1
        rcases (show z 0 = 0 ∨ z 0 = 1 by omega) with h | h
        · left; ext i; fin_cases i; exact h
        · right; ext i; fin_cases i; exact h
      · rintro (rfl | rfl) <;> norm_num
    have hne01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ by simpa using congrFun h 0
    rw [ehrCount_def, hset, Set.ncard_coe_finset, Finset.card_pair hne01]
  have hc0 : ehrCount P 0 = 1 := ehrCount_zero hne
  have hhStar : hStarPoly P = 1 := by
    ext j; rcases j with _ | _ | j
    · rw [AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_zero_eq_eval_zero, hStarPoly_def,
        eval_zero_hStarPolyAt _ hne]
    · rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega, hStarPoly_def, hdim,
        coeff_hStarPolyAt_of_le 1 P le_rfl]
      have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 =
          1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 1 + PowerSeries.X ^ 2 := by ring
      rw [hpow, add_mul, sub_mul, sub_mul, one_mul, map_add, map_sub, map_sub]
      simp only [PowerSeries.coeff_X_pow_mul', show ¬ 2 ≤ 1 by omega,
        show (1 : ℕ) ≤ 1 from le_rfl, ↓reduceIte, Nat.sub_self, coeff_ehrhartSeries,
        hc1, hc0]
      norm_num
    · rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega]
      have hdeg' : (hStarPoly P).natDegree ≤ 1 := hdeg.trans hdim.le
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  change affineDim P = 1 at hdim
  rw [hdim, hhStar] at hcop hser
  rw [Polynomial.coe_one] at hser
  exact ⟨hP, hne, hint, hdim, hasEhrhartRationalSeries_of_intPoints hP hne hint,
    hhStar, hcop, hser⟩

/-- Concrete witness on $P = [1/3, 2/3] \subseteq \mathbb{R}^1$ showing that for non-integral
rational polytopes, the lowest-terms numerator $M(X) = 1 - X + X^2$ can have degree
$2 > 1 = \dim_{\mathrm{aff}}(P)$. -/
theorem thirdInterval_lowest_terms_deg_gt_dim_witness :
    let P : Set (Fin 1 → ℝ) := {x | (1 / 3 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 / 3}
    Convex.IsPolytope P ∧ P.Nonempty ∧ P.extremePoints ℝ ⊆ ratPoints (Fin 1) ∧
      affineDim P = 1 ∧
      IsCoprime (1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X])
        ((1 - Polynomial.X) * (1 - Polynomial.X ^ 3)) ∧
      (((1 - Polynomial.X) * (1 - Polynomial.X ^ 3) : ℝ[X]) : PowerSeries ℝ) *
        ehrhartSeries P = ((1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X]) : PowerSeries ℝ) ∧
      (1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := by
  intro P
  obtain ⟨hP, hne, hext, hdim⟩ := closedInterval_props (by norm_num : (1 / 3 : ℝ) < 2 / 3)
  have hrat : P.extremePoints ℝ ⊆ ratPoints (Fin 1) := hext.trans fun x hx ↦ by
    rcases hx with rfl | rfl <;> [exact fun _ ↦ ⟨1 / 3, by norm_num⟩;
      exact fun _ ↦ ⟨2 / 3, by norm_num⟩]
  have hmem_iff : ∀ (n : ℕ) (z : Fin 1 → ℤ),
      z ∈ latticeSet P n ↔ (n : ℤ) ≤ 3 * z 0 ∧ 3 * z 0 ≤ 2 * (n : ℤ) := fun n z ↦ by
    simp only [mem_latticeSet, Set.mem_smul_set, P, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hnx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hz0 : (z 0 : ℝ) = (n : ℝ) * x 0 := (congrFun hnx 0).symm
      have hr1 : (n : ℝ) ≤ 3 * (z 0 : ℝ) := by rw [hz0]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hr2 : 3 * (z 0 : ℝ) ≤ 2 * (n : ℝ) := by
        rw [hz0]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hz0 : z 0 = 0 := by omega
        exact ⟨fun _ ↦ 1 / 2, ⟨by norm_num, by norm_num⟩, by ext i; fin_cases i; simp [hz0]⟩
      · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hr1 : (n : ℝ) ≤ 3 * (z 0 : ℝ) := by exact_mod_cast h1
        have hr2 : 3 * (z 0 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2
        refine ⟨fun _ ↦ (z 0 : ℝ) / (n : ℝ), ⟨(le_div_iff₀ hnpos).mpr (by linarith),
          (div_le_iff₀ hnpos).mpr (by linarith)⟩, ?_⟩
        ext i; fin_cases i; simp [mul_div_cancel₀ _ hnpos.ne']
  have hc0 : ehrCount P 0 = 1 := ehrCount_zero hne
  have hc1 : ehrCount P 1 = 0 := by
    rw [ehrCount_def, show latticeSet P 1 = ∅ by ext z; rw [hmem_iff]; simp; omega,
      Set.ncard_empty]
  have hc2 : ehrCount P 2 = 1 := by
    have hsing : latticeSet P 2 = {fun _ ↦ 1} := by
      ext z; rw [hmem_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ funext fun i ↦ ?_, fun h ↦ by subst h; dsimp; omega⟩
      fin_cases i; dsimp; omega
    rw [ehrCount_def, hsing, Set.ncard_singleton]
  have hstep : ∀ n : ℕ, ehrCount P (n + 3) = ehrCount P n + 1 := fun n ↦ by
    let zStar : Fin 1 → ℤ := fun _ ↦ (2 * (n : ℤ)) / 3 + 2
    let shift : (Fin 1 → ℤ) → (Fin 1 → ℤ) := fun z _ ↦ z 0 + 1
    have hshift_inj : Function.Injective shift := fun z₁ z₂ h ↦
      funext fun i ↦ by fin_cases i; have := congrFun h 0; dsimp [shift] at this ⊢; omega
    have hset_eq : latticeSet P (n + 3) = insert zStar (shift '' latticeSet P n) := by
      ext z; simp only [hmem_iff, Set.mem_insert_iff, Set.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · by_cases hle : 3 * z 0 ≤ 2 * (n : ℤ) + 3
        · exact Or.inr ⟨fun _ ↦ z 0 - 1, ⟨by dsimp; omega, by dsimp; omega⟩,
            funext fun i ↦ by fin_cases i; dsimp [shift]; omega⟩
        · exact Or.inl (funext fun i ↦ by fin_cases i; dsimp [zStar]; omega)
      · rintro (rfl | ⟨w, ⟨hw1, hw2⟩, rfl⟩) <;> dsimp [zStar, shift] <;> omega
    have hnotMem : zStar ∉ shift '' latticeSet P n := by
      rintro ⟨w, hw, heq⟩; rw [hmem_iff] at hw
      have := congrFun heq 0; dsimp [shift, zStar] at this; omega
    rw [ehrCount_def, hset_eq, Set.ncard_insert_of_notMem hnotMem
      ((finite_latticeSet_of_isBounded hP.isBounded n).image shift),
      Set.ncard_image_of_injective _ hshift_inj, ← ehrCount_def]
  have hcop : IsCoprime (1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X])
      ((1 - Polynomial.X) * (1 - Polynomial.X ^ 3)) :=
    ⟨Polynomial.C (1 / 2) * (2 + Polynomial.X - Polynomial.X ^ 3),
      Polynomial.C (1 / 2) * Polynomial.X, by
        calc Polynomial.C (1 / 2) * (2 + Polynomial.X - Polynomial.X ^ 3) *
              (1 - Polynomial.X + Polynomial.X ^ 2) +
            Polynomial.C (1 / 2) * Polynomial.X * ((1 - Polynomial.X) * (1 - Polynomial.X ^ 3))
            = Polynomial.C (1 / 2 : ℝ) * Polynomial.C 2 := by simp only [map_ofNat]; ring
          _ = 1 := by rw [← Polynomial.C_mul]; norm_num⟩
  have hser : (((1 - Polynomial.X) * (1 - Polynomial.X ^ 3) : ℝ[X]) : PowerSeries ℝ) *
      ehrhartSeries P = ((1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X]) : PowerSeries ℝ) := by
    rw [show (((1 - Polynomial.X) * (1 - Polynomial.X ^ 3) : ℝ[X]) : PowerSeries ℝ) =
      1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 by push_cast; ring]
    ext k; rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp only [sub_mul, add_mul, one_mul, map_add, map_sub, coeff_ehrhartSeries,
      PowerSeries.coeff_X_pow_mul']
    match k with
    | 0 => simp [hc0]
    | 1 => simp [hc0, hc1]
    | 2 => simp [hc1, hc2]
    | 3 =>
      have h3 : ehrCount P 3 = 2 := by simpa [hc0] using hstep 0
      simp [hc0, hc2, h3]; ring
    | n + 4 =>
      have hn3 := hstep n; have hn4 := hstep (n + 1)
      simp only [show ¬ n + 4 = 0 by omega, show ¬ (1 : ℕ) = n + 4 by omega,
        show ¬ n + 4 = 2 by omega, show 1 ≤ n + 4 by omega, show 3 ≤ n + 4 by omega,
        show 4 ≤ n + 4 by omega, ↓reduceIte, show n + 4 - 1 = n + 3 by omega,
        show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega]
      rw [show ehrCount P (n + 4) = ehrCount P (n + 1) + 1 from hn4, hn3]; push_cast; ring
  have hdeg2 : (1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := by
    have hc2_ne : (1 - Polynomial.X + Polynomial.X ^ 2 : ℝ[X]).coeff 2 ≠ 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]; norm_num
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hc2_ne)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    simp [show n ≠ 0 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 2 by omega]
  exact ⟨hP, hne, hrat, hdim, hcop, hser, hdeg2⟩

end IntegralAndWitnesses

end LatticePolytope
