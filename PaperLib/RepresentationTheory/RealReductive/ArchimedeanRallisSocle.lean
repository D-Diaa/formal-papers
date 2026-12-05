module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.Supported

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Archimedean Unitary Rallis Cone Combinatorics and Formal $K$-Type Socle Model

Motivated by the degenerate Siegel principal series $I_n(s_0, \chi_\infty)$ of the quasi-split
real unitary group $G = \mathrm{U}(n, n)$ with maximal compact subgroup
$K \cong \mathrm{U}(n) \times \mathrm{U}(n)$, this module formalizes the $K$-type cone
combinatorics of S. T. Lee and C.-B. Zhu (*Trans. Amer. Math. Soc.* **350** (1998), 5017–5046,
Theorem 4.3) and S. S. Kudla and S. Rallis (*Israel J. Math.* **69** (1990), 25–45, Theorem 1.1;
*Ann. of Math.* (2) **132** (1990), 1–48).

Specifically, for a Hermitian signature $(p, q)$ of total rank $m = p + q$ and Kudla–Rallis
evaluation point $s_0 = (m - n)/2$ with Weil determinant shift $p - q \equiv m \pmod{2}$, we
formalize:
* the signature locus $\Sigma_m$, Weil shift symmetries, and rank/seesaw complementation;
* dominant integer $n$-tuples, sign-rank bounds, affine doubling into metaplectic coordinates, and
  the shifted Lee–Zhu cones $C_n(p, q) \subseteq \mathbb{Z}^n$;
* the rank trichotomy across the subcritical ($m < n$), critical ($m = n$), and supercritical
  ($m > n$) regimes, including pairwise disjointness for $m \le n$, subcritical non-exhaustion,
  critical-line partitioning via signature cuts, supercritical seesaw containment, adjacent cone
  overlap, and the stable-range characterization $p, q \ge n$;
* a formal multiplicity-free $\mathbb{C}$-vector-space model on finitely supported weight packets
  `(Fin n → ℤ) →₀ ℂ` with cone subspaces, orthogonal spectral projectors, a coordinate
  sesquilinear inner product, finite-dimensional weighted slices, and closed low-rank ground
  verifications for $n = 1, 2, 3$.

This module formalizes the combinatorial weight-cone decomposition and formal `Finsupp`
vector-space model; it does not construct the real reductive group $\mathrm{U}(n, n)$,
$(\mathfrak{g}, K)$-module actions, Rallis evaluation maps, or analytic $L^2(K)$ integration.

## Literature references

* S. T. Lee and C.-B. Zhu, *Degenerate principal series and local theta correspondence*,
  Trans. Amer. Math. Soc. **350** (1998), no. 12, 5017–5046, Section 3 and Theorem 4.3.
* S. S. Kudla and S. Rallis, *Degenerate principal series and invariant distributions*,
  Israel J. Math. **69** (1990), no. 1, 25–45, Theorem 1.1.
* S. S. Kudla and S. Rallis, *Poles of Eisenstein series and $L$-functions*,
  Ann. of Math. (2) **132** (1990), no. 1, 1–48, Sections 1–2.
-/

@[expose] public section

open scoped BigOperators

namespace RepresentationTheory.RealReductive.ArchimedeanRallisSocle

/-! ### Hermitian signature locus, Weil parity shift, and Kudla–Rallis evaluation point -/

section SignatureLocus
/-- Finite locus $\Sigma_m = \{(p, q) \in \mathbb{N}^2 : p + q = m\}$ of Hermitian signatures. -/
def sigSet (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun pq ↦ pq.1 + pq.2 = m)

/-- Membership in $\Sigma_m$ holds if and only if $p + q = m$. -/
@[scoped simp] theorem mem_sigSet {m : ℕ} {pq : ℕ × ℕ} : pq ∈ sigSet m ↔ pq.1 + pq.2 = m := by
  simp only [sigSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · omega
  · omega

/-- Signature reversal $(p, q) \mapsto (q, p)$ preserves $\Sigma_m$. -/
theorem swap_mem_sigSet {m p q : ℕ} (hpq : (p, q) ∈ sigSet m) : (q, p) ∈ sigSet m := by
  rw [mem_sigSet] at hpq ⊢
  omega

/-- The Hermitian signature locus $\Sigma_m$ has exact cardinality $m + 1$. -/
theorem card_sigSet (m : ℕ) : (sigSet m).card = m + 1 := by
  have hbij : (sigSet m).card = (Finset.range (m + 1)).card := by
    apply Finset.card_bij (fun pq _ ↦ pq.1)
    · intro pq hpq
      rw [mem_sigSet] at hpq
      exact Finset.mem_range.mpr (by omega)
    · intro pq₁ hpq₁ pq₂ hpq₂ hfst
      rw [mem_sigSet] at hpq₁ hpq₂
      exact Prod.ext hfst (by omega)
    · intro p hp
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
      exact ⟨(p, q), mem_sigSet.mpr hq.symm, rfl⟩
  rw [hbij, Finset.card_range]

/-- The Weil determinant character shift $\ell(p, q) = p - q \in \mathbb{Z}$ for $(p, q)$. -/
def weilShift (p q : ℕ) : ℤ := (p : ℤ) - (q : ℤ)

/-- Reversing signature $(p, q) \mapsto (q, p)$ negates the Weil determinant shift. -/
theorem weilShift_swap (p q : ℕ) : weilShift q p = -weilShift p q := by
  simp only [weilShift]
  ring

/-- Split Hermitian signature $(p, p)$ has vanishing Weil determinant shift. -/
@[scoped simp] theorem weilShift_self (p : ℕ) : weilShift p p = 0 := sub_self (p : ℤ)

/-- Every $(p, q) \in \Sigma_m$ has Weil shift congruent to $m$ modulo $2$. -/
theorem weilShift_parity_sigSet {m p q : ℕ} (hpq : (p, q) ∈ sigSet m) :
    (weilShift p q - (m : ℤ)) % 2 = 0 := by
  rw [mem_sigSet] at hpq
  simp only [weilShift]
  omega

/-- For $(p, q) \in \Sigma_m$, the Weil shift lies in $[-m, m]$. -/
theorem weilShift_bounds_sigSet {m p q : ℕ} (hpq : (p, q) ∈ sigSet m) :
    -(m : ℤ) ≤ weilShift p q ∧ weilShift p q ≤ (m : ℤ) := by
  rw [mem_sigSet] at hpq
  simp only [weilShift]
  exact ⟨by omega, by omega⟩

/-- Distinct signatures in $\Sigma_m$ have distinct Weil shifts. -/
theorem weilShift_inj_on_sigSet {m p₁ q₁ p₂ q₂ : ℕ} (h₁ : (p₁, q₁) ∈ sigSet m)
    (h₂ : (p₂, q₂) ∈ sigSet m) (heq : weilShift p₁ q₁ = weilShift p₂ q₂) :
    (p₁, q₁) = (p₂, q₂) := by
  rw [mem_sigSet] at h₁ h₂
  simp only [weilShift] at heq
  exact Prod.ext (by omega) (by omega)

/-- The real Kudla–Rallis evaluation point $s_0(m, n) = (m - n)/2 \in \mathbb{R}$. -/
noncomputable def rallisPoint (m n : ℕ) : ℝ := ((m : ℝ) - (n : ℝ)) / 2

/-- At critical rank $m = n$, the evaluation point vanishes: $s_0(n, n) = 0$. -/
@[scoped simp] theorem rallisPoint_self (n : ℕ) : rallisPoint n n = 0 := by
  simp only [rallisPoint, sub_self, zero_div]

/-- Complementary Hermitian ranks $m + m' = 2n$ satisfy $s_0(m', n) = -s_0(m, n)$. -/
theorem rallisPoint_neg_of_sum {m m' n : ℕ} (hsum : m + m' = 2 * n) :
    rallisPoint m' n = -rallisPoint m n := by
  have hcast : (m : ℝ) + (m' : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hsum
  simp only [rallisPoint]
  linarith

/-- Rank complementation $(p, q) \mapsto (n - p, n - q)$ maps $\Sigma_m$ into $\Sigma_{2n - m}$. -/
theorem comp_flip_mem_sigSet {n m p q : ℕ} (hpq : (p, q) ∈ sigSet m)
    (hp : p ≤ n) (hq : q ≤ n) (hm : m ≤ 2 * n) : (n - p, n - q) ∈ sigSet (2 * n - m) := by
  rw [mem_sigSet] at hpq ⊢
  omega

/-- Rank complementation negates the Weil shift and $s_0$ while preserving parity mod $2$. -/
theorem comp_flip_shift_and_point {n m p q : ℕ}
    (hpq : (p, q) ∈ sigSet m) (hp : p ≤ n) (hq : q ≤ n) (hm : m ≤ 2 * n) :
    weilShift (n - p) (n - q) = -weilShift p q ∧
      (weilShift (n - p) (n - q) - weilShift p q) % 2 = 0 ∧
      rallisPoint (2 * n - m) n = -rallisPoint m n := by
  rw [mem_sigSet] at hpq
  refine ⟨?_, ?_, rallisPoint_neg_of_sum (by omega)⟩
  · simp only [weilShift]
    omega
  · simp only [weilShift]
    omega

/-- Seesaw complementation $(p, q) \mapsto (n - q, n - p)$ preserves shift and negates $s_0$. -/
theorem seesaw_shift_and_point {n m p q : ℕ}
    (hpq : (p, q) ∈ sigSet m) (hp : p ≤ n) (hq : q ≤ n) (hm : m ≤ 2 * n) :
    (n - q, n - p) ∈ sigSet (2 * n - m) ∧
      weilShift (n - q) (n - p) = weilShift p q ∧
      rallisPoint (2 * n - m) n = -rallisPoint m n := by
  rw [mem_sigSet] at hpq
  refine ⟨?_, ?_, rallisPoint_neg_of_sum (by omega)⟩
  · rw [mem_sigSet]
    omega
  · simp only [weilShift]
    omega
end SignatureLocus

/-! ### Dominant weight cones, sign-rank bounds, and doubled metaplectic coordinates -/

section WeightCones
private theorem card_filter_le_of_lt {n m : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (h : ∀ j : Fin n, P j → j.val < m) : (Finset.univ.filter P).card ≤ m := by
  have hsub : (Finset.univ.filter P).card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
    · intro j hj
      exact Finset.mem_range.mpr (h j (Finset.mem_filter.mp hj).2)
    · intro j₁ _ j₂ _ hj
      exact Fin.ext hj
  simpa only [Finset.card_range] using hsub

private theorem le_card_filter_of_prefix {n m : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hm : m ≤ n) (h : ∀ k : Fin m, P ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) :
    m ≤ (Finset.univ.filter P).card := by
  have hsub : (Finset.univ : Finset (Fin m)).card ≤ (Finset.univ.filter P).card := by
    apply Finset.card_le_card_of_injOn
      (fun k : Fin m ↦ (⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ : Fin n))
    · intro k _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h k
    · intro k₁ _ k₂ _ heq
      dsimp only at heq
      exact Fin.ext (Fin.mk.inj heq)
  simpa only [Finset.card_fin] using hsub

/-- Dominance predicate $\mu_0 \ge \mu_1 \ge \dots \ge \mu_{n-1}$ on $\mathbb{Z}^n$. -/
def IsDomTuple {n : ℕ} (μ : Fin n → ℤ) : Prop := ∀ i j : Fin n, i ≤ j → μ j ≤ μ i

private theorem isDomTuple_const (n : ℕ) (c : ℤ) : IsDomTuple (fun _ : Fin n ↦ c) :=
  fun _ _ _ ↦ le_rfl

/-- Contragredient involution $\mu^\vee_i = -\mu_{n - 1 - i}$ on integer $n$-tuples. -/
def dualWeight {n : ℕ} (μ : Fin n → ℤ) : Fin n → ℤ := fun i ↦ -μ (Fin.rev i)

/-- Contragredient weight duality is an involution. -/
@[scoped simp]
theorem dualWeight_dualWeight {n : ℕ} (μ : Fin n → ℤ) : dualWeight (dualWeight μ) = μ := by
  ext i
  simp only [dualWeight, Fin.rev_rev, neg_neg]

private theorem isDomTuple_dualWeight {n : ℕ} {μ : Fin n → ℤ} (hdom : IsDomTuple μ) :
    IsDomTuple (dualWeight μ) :=
  fun _ _ hij ↦ neg_le_neg (hdom _ _ (Fin.rev_anti hij))

/-- Number of strictly positive entries in $\mu \in \mathbb{Z}^n$. -/
def posRank {n : ℕ} (μ : Fin n → ℤ) : ℕ := (Finset.univ.filter (fun i : Fin n ↦ 0 < μ i)).card

/-- Number of strictly negative entries in $\mu \in \mathbb{Z}^n$. -/
def negRank {n : ℕ} (μ : Fin n → ℤ) : ℕ := (Finset.univ.filter (fun i : Fin n ↦ μ i < 0)).card

private theorem posRank_dualWeight {n : ℕ} (μ : Fin n → ℤ) :
    posRank (dualWeight μ) = negRank μ := by
  simp only [posRank, negRank]
  apply Finset.card_bij (fun i _ ↦ Fin.rev i)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    have hi2 := hi.2
    simp only [dualWeight] at hi2
    exact ⟨Finset.mem_univ _, by omega⟩
  · intro i₁ _ i₂ _ hrev
    exact Fin.rev_injective hrev
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hj2 := hj.2
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [dualWeight, Fin.rev_rev]
    omega

/-- Entry sign ranks satisfy $\mathrm{rk}_+(\mu) + \mathrm{rk}_-(\mu) \le n$. -/
theorem posRank_add_negRank_le {n : ℕ} (μ : Fin n → ℤ) : posRank μ + negRank μ ≤ n := by
  simp only [posRank, negRank]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ 0 < μ i))
      (Finset.univ.filter (fun i : Fin n ↦ μ i < 0)) := by
    rw [Finset.disjoint_filter]
    intro i _ hpos hneg
    omega
  have hle := Finset.card_le_card (Finset.subset_univ
    ((Finset.univ.filter (fun i : Fin n ↦ 0 < μ i)) ∪
      (Finset.univ.filter (fun i : Fin n ↦ μ i < 0))))
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hle

/-- Relative $(p, q)$ cone requiring $\mu_i \le 0$ ($i \ge p$) and $\mu_i \ge 0$ ($i + q < n$). -/
def InRelativeCone (p q : ℕ) {n : ℕ} (μ : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, p ≤ i.val → μ i ≤ 0) ∧ (∀ i : Fin n, i.val + q < n → 0 ≤ μ i)

/-- Any tuple in the relative $(p, q)$ cone vanishes across the middle band $p \le i < n - q$. -/
theorem relative_zero_band {n p q : ℕ} {μ : Fin n → ℤ}
    (hrel : InRelativeCone p q μ) (i : Fin n) (hlo : p ≤ i.val) (hhi : i.val + q < n) :
    μ i = 0 := by
  have hle := hrel.1 i hlo
  have hge := hrel.2 i hhi
  omega

private theorem pos_bound_iff_posRank {n p : ℕ} {μ : Fin n → ℤ} (hdom : IsDomTuple μ) :
    (∀ i : Fin n, p ≤ i.val → μ i ≤ 0) ↔ posRank μ ≤ p := by
  refine ⟨fun hbd ↦ card_filter_le_of_lt (fun i hi ↦ ?_), fun hple i hi ↦ ?_⟩
  · by_contra hge
    have hle0 := hbd i (Nat.le_of_not_lt hge)
    omega
  · by_contra hgt
    have hpn : p + 1 ≤ n := by omega
    have hcard : p + 1 ≤ posRank μ := by
      apply le_card_filter_of_prefix hpn
      intro k
      have hki : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hpn⟩ : Fin n) ≤ i :=
        Fin.le_iff_val_le_val.mpr (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hi)
      have hmono := hdom _ i hki
      omega
    omega

/-- Dominant tuples lie in the relative cone iff $\mathrm{rk}_+ \le p$ and $\mathrm{rk}_- \le q$. -/
theorem inRelativeCone_iff_ranks {n p q : ℕ} {μ : Fin n → ℤ} (hdom : IsDomTuple μ) :
    InRelativeCone p q μ ↔ posRank μ ≤ p ∧ negRank μ ≤ q := by
  have hneg_iff : (∀ i : Fin n, i.val + q < n → 0 ≤ μ i) ↔
      (∀ j : Fin n, q ≤ j.val → dualWeight μ j ≤ 0) := by
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · have hlt : (Fin.rev j).val + q < n := by
        rw [Fin.val_rev]
        omega
      have hge := h (Fin.rev j) hlt
      simp only [dualWeight]
      omega
    · have hge : q ≤ (Fin.rev i).val := by
        rw [Fin.val_rev]
        omega
      have hle := h (Fin.rev i) hge
      simp only [dualWeight, Fin.rev_rev] at hle
      omega
  rw [InRelativeCone, pos_bound_iff_posRank hdom, hneg_iff,
    pos_bound_iff_posRank (isDomTuple_dualWeight hdom), posRank_dualWeight]

/-- Uniform parity condition requiring $\mu_i \equiv m \pmod{2}$ for all $i$. -/
def HasParityShift (m : ℕ) {n : ℕ} (μ : Fin n → ℤ) : Prop := ∀ i : Fin n, (μ i - (m : ℤ)) % 2 = 0

private theorem hasParityShift_congr {m m' n : ℕ} {μ : Fin n → ℤ}
    (hmod : (m : ℤ) % 2 = (m' : ℤ) % 2) : HasParityShift m μ ↔ HasParityShift m' μ := by
  simp only [HasParityShift]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    omega
  · have hi := h i
    omega

/-- Admissible doubled $K$-type highest weights of parity $m$ in $I_n(s_0, \chi_\infty)$. -/
def IsAdmissibleWeight (m : ℕ) {n : ℕ} (μ : Fin n → ℤ) : Prop := IsDomTuple μ ∧ HasParityShift m μ

/-- Affine doubling map $\mu \mapsto 2\mu + (p - q)\mathbf{1}$ into doubled metaplectic weights. -/
def doubledWeight (p q : ℕ) {n : ℕ} (μ : Fin n → ℤ) : Fin n → ℤ := fun i ↦ 2 * μ i + weilShift p q

/-- Injectivity of the affine weight-doubling map on $\mathbb{Z}^n$. -/
theorem doubledWeight_injective (p q n : ℕ) : Function.Injective (doubledWeight p q (n := n)) := by
  intro μ₁ μ₂ heq
  ext i
  have hi := congr_fun heq i
  simp only [doubledWeight] at hi
  omega

/-- The shifted Lee–Zhu $(p, q)$ $K$-type cone $C_n(p, q)$ in doubled metaplectic coordinates. -/
def InRallisCone (p q : ℕ) {n : ℕ} (μ : Fin n → ℤ) : Prop := IsAdmissibleWeight (p + q) μ ∧
    (∀ i : Fin n, p ≤ i.val → μ i ≤ weilShift p q) ∧
    (∀ i : Fin n, i.val + q < n → weilShift p q ≤ μ i)

/-- Every weight in $C_n(p, q)$ for $(p, q) \in \Sigma_m$ is admissible of parity $m$. -/
theorem inRallisCone_admissible {m n p q : ℕ} (hpq : (p, q) ∈ sigSet m)
    {μ : Fin n → ℤ} (hc : InRallisCone p q μ) : IsAdmissibleWeight m μ := by
  rw [mem_sigSet] at hpq
  simpa only [hpq] using hc.1

private theorem doubledWeight_inRallisCone {n p q : ℕ} {μ : Fin n → ℤ}
    (hdom : IsDomTuple μ) (hrel : InRelativeCone p q μ) :
    InRallisCone p q (doubledWeight p q μ) := by
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hmono := hdom i j hij
    simp only [doubledWeight]
    omega
  · simp only [doubledWeight, weilShift]
    omega
  · have hle := hrel.1 i hi
    simp only [doubledWeight]
    omega
  · have hge := hrel.2 i hi
    simp only [doubledWeight]
    omega

/-- Parameterization of $C_n(p, q)$ via dominant relative-cone tuples under affine doubling. -/
theorem inRallisCone_iff_doubled {n p q : ℕ} {ν : Fin n → ℤ} : InRallisCone p q ν ↔
      ∃ μ : Fin n → ℤ, IsDomTuple μ ∧ InRelativeCone p q μ ∧ ν = doubledWeight p q μ := by
  refine ⟨fun hc ↦ ?_, fun ⟨μ, hdom, hrel, hν⟩ ↦ hν ▸ doubledWeight_inRallisCone hdom hrel⟩
  have hex : ∀ i : Fin n, ∃ k : ℤ, ν i = 2 * k + weilShift p q := by
    intro i
    have hpar := hc.1.2 i
    simp only [weilShift] at hpar ⊢
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (by omega : (ν i - ((p : ℤ) - (q : ℤ))) % 2 = 0)
    exact ⟨k, by omega⟩
  choose μ hμ using hex
  refine ⟨μ, fun i j hij ↦ ?_, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, funext (fun i ↦ (hμ i).trans rfl)⟩
  · have hdom := hc.1.1 i j hij
    have hi := hμ i
    have hj := hμ j
    omega
  · have hle := hc.2.1 i hi
    have hvi := hμ i
    omega
  · have hge := hc.2.2 i hi
    have hvi := hμ i
    omega

/-- Contragredient weight duality preserves admissibility for every rank $m$. -/
theorem isAdmissible_dualWeight {m n : ℕ} {μ : Fin n → ℤ}
    (hadm : IsAdmissibleWeight m μ) : IsAdmissibleWeight m (dualWeight μ) := by
  refine ⟨isDomTuple_dualWeight hadm.1, fun i ↦ ?_⟩
  simp only [dualWeight]
  have hpar := hadm.2 (Fin.rev i)
  omega

private theorem dualWeight_cone_imp {n p q : ℕ} {μ : Fin n → ℤ}
    (hc : InRallisCone p q μ) : InRallisCone q p (dualWeight μ) := by
  have hadm : IsAdmissibleWeight (q + p) (dualWeight μ) :=
    Nat.add_comm p q ▸ isAdmissible_dualWeight hc.1
  refine ⟨hadm, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hrev : (Fin.rev i).val + q < n := by
      rw [Fin.val_rev]
      omega
    have hge := hc.2.2 (Fin.rev i) hrev
    rw [weilShift_swap]
    simp only [dualWeight]
    omega
  · have hrev : p ≤ (Fin.rev i).val := by
      rw [Fin.val_rev]
      omega
    have hle := hc.2.1 (Fin.rev i) hrev
    rw [weilShift_swap]
    simp only [dualWeight]
    omega

/-- Contragredient weight duality interchanges $C_n(p, q)$ and $C_n(q, p)$. -/
theorem inRallisCone_dualWeight {n p q : ℕ} {μ : Fin n → ℤ} :
    InRallisCone q p (dualWeight μ) ↔ InRallisCone p q μ :=
  ⟨fun hc ↦ by simpa only [dualWeight_dualWeight] using dualWeight_cone_imp hc,
    dualWeight_cone_imp⟩
end WeightCones

/-! ### The Kudla–Rallis and Lee–Zhu rank trichotomy ($m < n$, $m = n$, $m > n$) -/

section RankTrichotomy
private theorem cone_disjoint_lt {n m p₁ q₁ p₂ q₂ : ℕ}
    (hm : m ≤ n) (h₁ : p₁ + q₁ = m) (h₂ : p₂ + q₂ = m) (hlt : p₁ < p₂)
    {μ : Fin n → ℤ} (hc₁ : InRallisCone p₁ q₁ μ) (hc₂ : InRallisCone p₂ q₂ μ) : False := by
  let k : Fin n := ⟨p₁, by omega⟩
  have hupper := hc₁.2.1 k le_rfl
  have hk_q₂ : k.val + q₂ < n := by
    change p₁ + q₂ < n
    omega
  have hlower := hc₂.2.2 k hk_q₂
  simp only [weilShift] at hupper hlower
  omega

/-- Pairwise disjointness of $C_n(p_1, q_1)$ and $C_n(p_2, q_2)$ on $\Sigma_m$ when $m \le n$. -/
theorem rallisCone_disjoint_of_le {n m p₁ q₁ p₂ q₂ : ℕ}
    (hm : m ≤ n) (h₁ : (p₁, q₁) ∈ sigSet m) (h₂ : (p₂, q₂) ∈ sigSet m)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) {μ : Fin n → ℤ}
    (hc₁ : InRallisCone p₁ q₁ μ) : ¬ InRallisCone p₂ q₂ μ := by
  intro hc₂
  rw [mem_sigSet] at h₁ h₂
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact cone_disjoint_lt hm h₁ h₂ hlt hc₁ hc₂
  · exact hne (Prod.ext rfl (by omega))
  · exact cone_disjoint_lt hm h₂ h₁ hgt hc₂ hc₁

/-- Any weight $\mu \in C_n(p, q)$ is pinned to $p - q$ across $p \le i < n - q$. -/
theorem rallisCone_pin_middle_band {n p q : ℕ} {μ : Fin n → ℤ}
    (hc : InRallisCone p q μ) (i : Fin n) (hlo : p ≤ i.val) (hhi : i.val + q < n) :
    μ i = weilShift p q := by
  have hle := hc.2.1 i hlo
  have hge := hc.2.2 i hhi
  omega

/-- Subcritical gap weight equal to $m + 2$ at index $0$ and $-(m + 2)$ at indices $i \ge 1$. -/
def subcritGapWeight (m n : ℕ) : Fin n → ℤ :=
  fun i ↦ if i.val = 0 then (m : ℤ) + 2 else -((m : ℤ) + 2)

/-- Admissibility of the subcritical gap weight for every $m$ and $n$. -/
theorem isAdmissible_subcritGap (m n : ℕ) : IsAdmissibleWeight m (subcritGapWeight m n) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Fin.le_iff_val_le_val] at hij
    simp only [subcritGapWeight]
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp only [hi, hj, ↓reduceIte, le_refl]
      · simp only [hi, hj, ↓reduceIte]
        omega
    · have hj : j.val ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, le_refl]
  · simp only [subcritGapWeight]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      omega
    · simp only [hi, ↓reduceIte]
      omega

/-- For $m < n$, the subcritical gap weight misses $C_n(p, q)$ for every $(p, q) \in \Sigma_m$. -/
theorem not_inRallisCone_subcritGap {m n p q : ℕ} (hm : m < n) (hpq : (p, q) ∈ sigSet m) :
    ¬ InRallisCone p q (subcritGapWeight m n) := by
  intro hc
  rw [mem_sigSet] at hpq
  by_cases hp0 : p = 0
  · let i0 : Fin n := ⟨0, by omega⟩
    have hle := hc.2.1 i0 (by simp only [i0, hp0, le_refl])
    simp only [i0, subcritGapWeight, ↓reduceIte, weilShift, hp0] at hle
    omega
  · let i1 : Fin n := ⟨1, by omega⟩
    have hq1 : i1.val + q < n := by
      change 1 + q < n
      omega
    have hge := hc.2.2 i1 hq1
    simp only [i1, subcritGapWeight, one_ne_zero, ↓reduceIte, weilShift] at hge
    omega

/-- Positive signature cut index $p(\mu) = |\{j : 2j - n < \mu_j\}|$ at $m = n$. -/
def posCut {n : ℕ} (μ : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ 2 * (j.val : ℤ) - (n : ℤ) < μ j)).card

/-- Negative signature cut index $q(\mu) = |\{j : \mu_j \le 2j - n\}|$ at $m = n$. -/
def negCut {n : ℕ} (μ : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ μ j ≤ 2 * (j.val : ℤ) - (n : ℤ))).card

/-- The cut indices satisfy $p(\mu) + q(\mu) = n$. -/
theorem posCut_add_negCut {n : ℕ} (μ : Fin n → ℤ) : posCut μ + negCut μ = n := by
  simp only [posCut, negCut]
  have hcompl : Finset.univ.filter (fun j : Fin n ↦ μ j ≤ 2 * (j.val : ℤ) - (n : ℤ)) =
      Finset.univ.filter (fun j : Fin n ↦ ¬ (2 * (j.val : ℤ) - (n : ℤ) < μ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_fin]

/-- For every $\mu \in \mathbb{Z}^n$, $(p(\mu), q(\mu)) \in \Sigma_n$ with shift $2 p(\mu) - n$. -/
theorem cutPair_mem_and_shift {n : ℕ} (μ : Fin n → ℤ) : (posCut μ, negCut μ) ∈ sigSet n ∧
      weilShift (posCut μ) (negCut μ) = 2 * (posCut μ : ℤ) - (n : ℤ) := by
  have hsum := posCut_add_negCut μ
  refine ⟨mem_sigSet.mpr hsum, ?_⟩
  simp only [weilShift]
  omega

/-- Every admissible $K$-type weight of parity $n$ belongs to $C_n(p(\mu), q(\mu))$. -/
theorem inRallisCone_cutPair {n : ℕ} {μ : Fin n → ℤ}
    (hadm : IsAdmissibleWeight n μ) : InRallisCone (posCut μ) (negCut μ) μ := by
  have hcs := cutPair_mem_and_shift μ
  have hadm' : IsAdmissibleWeight (posCut μ + negCut μ) μ := (posCut_add_negCut μ).symm ▸ hadm
  refine ⟨hadm', fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hcs.2]
    have hpn : posCut μ < n := Nat.lt_of_le_of_lt hi i.isLt
    let k : Fin n := ⟨posCut μ, hpn⟩
    have hnotmem :
        k ∉ Finset.univ.filter (fun j : Fin n ↦ 2 * (j.val : ℤ) - (n : ℤ) < μ j) := by
      intro hmem
      have hgt : 2 * (posCut μ : ℤ) - (n : ℤ) < μ k := (Finset.mem_filter.mp hmem).2
      have hcard : posCut μ + 1 ≤ posCut μ := by
        apply le_card_filter_of_prefix (Nat.succ_le_of_lt hpn)
        intro m
        let m' : Fin n := ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt hpn)⟩
        have hm'_val : m'.val = m.val := rfl
        have hk_val0 : k.val = posCut μ := rfl
        have hmk : m' ≤ k := by
          rw [Fin.le_iff_val_le_val, hm'_val, hk_val0]
          exact Nat.le_of_lt_succ m.isLt
        have hmono := hadm.1 m' k hmk
        change 2 * (m'.val : ℤ) - (n : ℤ) < μ m'
        rw [hm'_val]
        have hm_le : (m.val : ℤ) ≤ (posCut μ : ℤ) := by
          exact_mod_cast Nat.le_of_lt_succ m.isLt
        omega
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
    have hmono := hadm.1 k i (Fin.le_iff_val_le_val.mpr hi)
    change μ k ≤ 2 * (posCut μ : ℤ) - (n : ℤ) at hnotmem
    omega
  · rw [hcs.2]
    have hsum := posCut_add_negCut μ
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (by omega : i.val < posCut μ))
    let k : Fin n := ⟨i.val + r, by omega⟩
    have hk_val : k.val = i.val + r := rfl
    have hmem :
        k ∈ Finset.univ.filter (fun j : Fin n ↦ 2 * (j.val : ℤ) - (n : ℤ) < μ j) := by
      by_contra hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hcard : posCut μ ≤ i.val + r := by
        apply card_filter_le_of_lt
        intro j hj
        by_contra hge
        have hkj : k ≤ j := by
          rw [Fin.le_iff_val_le_val, hk_val]
          omega
        have hmono := hadm.1 k j hkj
        rw [hk_val] at hnot
        omega
      omega
    have hgt : 2 * (k.val : ℤ) - (n : ℤ) < μ k := (Finset.mem_filter.mp hmem).2
    have hpar := hadm.2 k
    have hik : i ≤ k := by
      rw [Fin.le_iff_val_le_val, hk_val]
      exact Nat.le_add_right _ _
    have hmono := hadm.1 i k hik
    rw [hk_val] at hgt
    omega

/-- At $m = n$, an admissible weight $\mu$ lies in $C_n(p, q)$ iff $(p, q) = (p(\mu), q(\mu))$. -/
theorem inRallisCone_crit_iff {n p q : ℕ} (hpq : (p, q) ∈ sigSet n)
    {μ : Fin n → ℤ} (hadm : IsAdmissibleWeight n μ) :
    InRallisCone p q μ ↔ (p, q) = (posCut μ, negCut μ) := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_contra hne
    exact rallisCone_disjoint_of_le le_rfl hpq (cutPair_mem_and_shift μ).1 hne hc
      (inRallisCone_cutPair hadm)
  · rintro ⟨rfl, rfl⟩
    exact inRallisCone_cutPair hadm

/-- Critical-line partition: every parity-$n$ admissible weight lies in a unique $C_n(p, q)$. -/
theorem existsUnique_crit_cone {n : ℕ} {μ : Fin n → ℤ} (hadm : IsAdmissibleWeight n μ) :
    ∃! pq : ℕ × ℕ, pq ∈ sigSet n ∧ InRallisCone pq.1 pq.2 μ :=
  ⟨(posCut μ, negCut μ), ⟨(cutPair_mem_and_shift μ).1, inRallisCone_cutPair hadm⟩,
    fun ⟨_, _⟩ ⟨hpq, hc⟩ ↦ (inRallisCone_crit_iff hpq hadm).mp hc⟩

/-- Supercritical seesaw inclusion $C_n(n - q, n - p) \subseteq C_n(p, q)$ when $n \le p + q$. -/
theorem inRallisCone_seesaw_le {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (hge : n ≤ p + q)
    {μ : Fin n → ℤ} (hc : InRallisCone (n - q) (n - p) μ) : InRallisCone p q μ := by
  have hmod : (((n - q) + (n - p) : ℕ) : ℤ) % 2 = ((p + q : ℕ) : ℤ) % 2 := by omega
  have hshift : weilShift (n - q) (n - p) = weilShift p q := by
    simp only [weilShift]
    omega
  refine ⟨⟨hc.1.1, (hasParityShift_congr hmod).mp hc.1.2⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hle := hc.2.1 i (by omega)
    rwa [hshift] at hle
  · have hge' := hc.2.2 i (by omega)
    rwa [hshift] at hge'

/-- Supercritical step weight equal to $(p - q) + 2$ for $i < p$ and $p - q$ for $i \ge p$. -/
def superOverlapWeight (p q n : ℕ) : Fin n → ℤ :=
  fun i ↦ if i.val < p then weilShift p q + 2 else weilShift p q

/-- When $n \le p + q$, adjacent cones $C_n(p, q + 1)$ and $C_n(p + 1, q)$ overlap nontrivially. -/
theorem superOverlap_mem_adj_cones {n p q : ℕ} (hge : n ≤ p + q) :
    InRallisCone p (q + 1) (superOverlapWeight p (q + 1) n) ∧
      InRallisCone (p + 1) q (superOverlapWeight p (q + 1) n) := by
  have hbounds : ∀ i : Fin n, weilShift p (q + 1) ≤ superOverlapWeight p (q + 1) n i ∧
      superOverlapWeight p (q + 1) n i ≤ weilShift (p + 1) q := by
    intro i
    simp only [superOverlapWeight, weilShift]
    by_cases hi : i.val < p
    · simp only [hi, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨le_rfl, by omega⟩
  have hdom : IsDomTuple (superOverlapWeight p (q + 1) n) := by
    intro i j hij
    rw [Fin.le_iff_val_le_val] at hij
    simp only [superOverlapWeight]
    by_cases hi : i.val < p
    · by_cases hj : j.val < p
      · simp only [hi, hj, ↓reduceIte, le_refl]
      · simp only [hi, hj, ↓reduceIte]
        omega
    · have hj : ¬ j.val < p := by omega
      simp only [hi, hj, ↓reduceIte, le_refl]
  have hpar₁ : HasParityShift (p + (q + 1)) (superOverlapWeight p (q + 1) n) := by
    intro i
    simp only [superOverlapWeight, weilShift]
    by_cases hi : i.val < p
    · simp only [hi, ↓reduceIte]
      omega
    · simp only [hi, ↓reduceIte]
      omega
  have hpar₂ : HasParityShift ((p + 1) + q) (superOverlapWeight p (q + 1) n) :=
    (by omega : p + (q + 1) = (p + 1) + q) ▸ hpar₁
  refine ⟨⟨⟨hdom, hpar₁⟩, fun i hi ↦ ?_, fun i _ ↦ (hbounds i).1⟩,
    ⟨⟨hdom, hpar₂⟩, fun i _ ↦ (hbounds i).2, fun i hi ↦ ?_⟩⟩
  · have hnot : ¬ i.val < p := by omega
    simp only [superOverlapWeight, hnot, ↓reduceIte, le_refl]
  · have hlt : i.val < p := by omega
    simp only [superOverlapWeight, hlt, ↓reduceIte, weilShift]
    omega

/-- For $p \ge n$ and $q \ge n$, every parity-$(p + q)$ admissible weight lies in $C_n(p, q)$. -/
theorem inRallisCone_of_stable {n p q : ℕ} (hp : n ≤ p) (hq : n ≤ q)
    {μ : Fin n → ℤ} (hadm : IsAdmissibleWeight (p + q) μ) : InRallisCone p q μ := by
  refine ⟨hadm, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exfalso
    have hilt := i.isLt
    omega
  · exfalso
    omega

/-- For $n \ge 1$, $C_n(p, q)$ exhausts all parity-$(p + q)$ admissible weights iff $n \le p, q$. -/
theorem stable_iff_all_admissible {n p q : ℕ} (hn : 1 ≤ n) :
    (∀ μ : Fin n → ℤ, IsAdmissibleWeight (p + q) μ → InRallisCone p q μ) ↔
      n ≤ p ∧ n ≤ q := by
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hp, hq⟩ _ hadm ↦ inRallisCone_of_stable hp hq hadm⟩
  · by_contra hplt
    let μpos : Fin n → ℤ := fun _ ↦ weilShift p q + 2
    have hadm : IsAdmissibleWeight (p + q) μpos := by
      refine ⟨isDomTuple_const n _, fun _ ↦ ?_⟩
      simp only [μpos, weilShift]
      omega
    have hle := (hall μpos hadm).2.1 ⟨p, Nat.lt_of_not_ge hplt⟩ le_rfl
    simp only [μpos] at hle
    omega
  · by_contra hqlt
    let μneg : Fin n → ℤ := fun _ ↦ weilShift p q - 2
    have hadm : IsAdmissibleWeight (p + q) μneg := by
      refine ⟨isDomTuple_const n _, fun _ ↦ ?_⟩
      simp only [μneg, weilShift]
      omega
    have hk0 : (⟨0, hn⟩ : Fin n).val + q < n := by
      change 0 + q < n
      omega
    have hge := (hall μneg hadm).2.2 ⟨0, hn⟩ hk0
    simp only [μneg] at hge
    omega
end RankTrichotomy

/-! ### Concrete $\mathbb{C}$-submodule socle decomposition and spectral cone projectors -/

section SubmoduleSocle
/-- Ambient $K$-finite module of $I_n(s_0, \chi_\infty)$ on parity-$m$ admissible packets. -/
noncomputable def principalSubmodule (m n : ℕ) : Submodule ℂ ((Fin n → ℤ) →₀ ℂ) :=
  Finsupp.supported ℂ ℂ {μ : Fin n → ℤ | IsAdmissibleWeight m μ}

private theorem mem_principal_iff {m n : ℕ} {f : (Fin n → ℤ) →₀ ℂ} :
    f ∈ principalSubmodule m n ↔ ∀ μ ∈ f.support, IsAdmissibleWeight m μ := by
  rw [principalSubmodule, Finsupp.mem_supported]
  rfl

private theorem single_mem_principal {m n : ℕ} {μ : Fin n → ℤ}
    (hadm : IsAdmissibleWeight m μ) (c : ℂ) : Finsupp.single μ c ∈ principalSubmodule m n := by
  classical
  rw [mem_principal_iff]
  intro ν hν
  have hsub := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
  rwa [hsub]

/-- The Rallis coinvariant submodule $R_n(p, q)$, realized on packets supported in $C_n(p, q)$. -/
noncomputable def rallisSubmodule (n p q : ℕ) : Submodule ℂ ((Fin n → ℤ) →₀ ℂ) :=
  Finsupp.supported ℂ ℂ {μ : Fin n → ℤ | InRallisCone p q μ}

private theorem mem_rallis_iff {n p q : ℕ} {f : (Fin n → ℤ) →₀ ℂ} :
    f ∈ rallisSubmodule n p q ↔ ∀ μ ∈ f.support, InRallisCone p q μ := by
  rw [rallisSubmodule, Finsupp.mem_supported]
  rfl

private theorem single_mem_rallis {n p q : ℕ} {μ : Fin n → ℤ}
    (hc : InRallisCone p q μ) (c : ℂ) : Finsupp.single μ c ∈ rallisSubmodule n p q := by
  classical
  rw [mem_rallis_iff]
  intro ν hν
  have hsub := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
  rwa [hsub]

/-- Inclusion $R_n(p, q) \subseteq I_n(s_0, \chi_\infty)_K$ for every $(p, q) \in \Sigma_m$. -/
theorem rallisSubmodule_le_prin {m n p q : ℕ} (hpq : (p, q) ∈ sigSet m) :
    rallisSubmodule n p q ≤ principalSubmodule m n :=
  Finsupp.supported_mono (fun _ hc ↦ inRallisCone_admissible hpq hc)

/-- Disjointness $R_n(p_1, q_1) \cap R_n(p_2, q_2) = \{0\}$ on $\Sigma_m$ when $m \le n$. -/
theorem disjoint_rallisSubmodule {m n p₁ q₁ p₂ q₂ : ℕ}
    (hm : m ≤ n) (h₁ : (p₁, q₁) ∈ sigSet m) (h₂ : (p₂, q₂) ∈ sigSet m)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    Disjoint (rallisSubmodule n p₁ q₁) (rallisSubmodule n p₂ q₂) := by
  rw [Submodule.disjoint_def]
  intro f hf₁ hf₂
  ext μ
  rw [Finsupp.zero_apply]
  by_contra hne0
  have hmem := Finsupp.mem_support_iff.mpr hne0
  exact rallisCone_disjoint_of_le hm h₁ h₂ hne
    (mem_rallis_iff.mp hf₁ μ hmem) (mem_rallis_iff.mp hf₂ μ hmem)

/-- Subcritical properness $\bigoplus_{p + q = m} R_n(p, q) \subsetneq I_n(s_0, \chi_\infty)_K$. -/
theorem subcrit_iSup_lt_principal {m n : ℕ} (hm : m < n) :
    (⨆ pq ∈ sigSet m, rallisSubmodule n pq.1 pq.2) < principalSubmodule m n := by
  refine lt_of_le_of_ne (iSup₂_le (fun _ hpq ↦ rallisSubmodule_le_prin hpq)) (fun heq ↦ ?_)
  let μ₀ := subcritGapWeight m n
  have hker : (⨆ pq ∈ sigSet m, rallisSubmodule n pq.1 pq.2) ≤
      LinearMap.ker (Finsupp.lapply (R := ℂ) μ₀) := by
    apply iSup₂_le
    intro pq hpq f hf
    rw [LinearMap.mem_ker, Finsupp.lapply_apply]
    by_contra hval
    exact not_inRallisCone_subcritGap hm hpq
      (mem_rallis_iff.mp hf μ₀ (Finsupp.mem_support_iff.mpr hval))
  rw [heq] at hker
  have hzero := hker (single_mem_principal (isAdmissible_subcritGap m n) 1)
  rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

/-- Ambient linear spectral projector onto the $(p, q)$ Rallis cone $C_n(p, q)$. -/
noncomputable def coneProjMap (n p q : ℕ) : ((Fin n → ℤ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℤ) →₀ ℂ) := by
  classical
  exact
    { toFun := Finsupp.filter (InRallisCone p q)
      map_add' := fun f g ↦ by
        ext μ
        simp only [Finsupp.filter_apply, Finsupp.add_apply]
        by_cases hc : InRallisCone p q μ
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte, add_zero]
      map_smul' := fun c f ↦ by
        ext μ
        simp only [Finsupp.filter_apply, Finsupp.smul_apply, RingHom.id_apply]
        by_cases hc : InRallisCone p q μ
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte, smul_zero] }

private theorem coneProjMap_apply_of_mem {n p q : ℕ}
    (f : (Fin n → ℤ) →₀ ℂ) {μ : Fin n → ℤ} (hc : InRallisCone p q μ) :
    coneProjMap n p q f μ = f μ := by
  classical
  exact Finsupp.filter_apply_pos (InRallisCone p q) f hc

private theorem coneProjMap_apply_of_not_mem {n p q : ℕ}
    (f : (Fin n → ℤ) →₀ ℂ) {μ : Fin n → ℤ} (hnc : ¬ InRallisCone p q μ) :
    coneProjMap n p q f μ = 0 := by
  classical
  exact Finsupp.filter_apply_neg (InRallisCone p q) f hnc

/-- The ambient $(p, q)$ cone projector maps into $R_n(p, q)$ and is idempotent. -/
theorem coneProjMap_mem_and_idem (n p q : ℕ) :
    (∀ f : (Fin n → ℤ) →₀ ℂ, coneProjMap n p q f ∈ rallisSubmodule n p q) ∧
      coneProjMap n p q ∘ₗ coneProjMap n p q = coneProjMap n p q := by
  refine ⟨fun f ↦ mem_rallis_iff.mpr (fun μ hμ ↦ ?_), ?_⟩
  · by_contra hnc
    exact Finsupp.mem_support_iff.mp hμ (coneProjMap_apply_of_not_mem f hnc)
  · ext f μ
    simp only [LinearMap.comp_apply]
    by_cases hc : InRallisCone p q μ
    · rw [coneProjMap_apply_of_mem _ hc, coneProjMap_apply_of_mem _ hc]
    · rw [coneProjMap_apply_of_not_mem _ hc, coneProjMap_apply_of_not_mem _ hc]

private theorem sum_coneProjMap_eq {n : ℕ} {f : (Fin n → ℤ) →₀ ℂ}
    (hf : f ∈ principalSubmodule n n) :
    ∑ pq ∈ sigSet n, coneProjMap n pq.1 pq.2 f = f := by
  ext μ
  change (Finsupp.lapply (R := ℂ) μ) (∑ pq ∈ sigSet n, coneProjMap n pq.1 pq.2 f) = f μ
  rw [map_sum]
  by_cases hsupp : μ ∈ f.support
  · have hadm : IsAdmissibleWeight n μ := mem_principal_iff.mp hf μ hsupp
    rw [Finset.sum_eq_single (posCut μ, negCut μ)]
    · exact coneProjMap_apply_of_mem f (inRallisCone_cutPair hadm)
    · intro pq hpq hne
      apply coneProjMap_apply_of_not_mem
      intro hc
      exact hne ((inRallisCone_crit_iff hpq hadm).mp hc)
    · intro hnot
      exact False.elim (hnot (cutPair_mem_and_shift μ).1)
  · have hf0 : f μ = 0 := Finsupp.notMem_support_iff.mp hsupp
    rw [hf0]
    apply Finset.sum_eq_zero
    intro pq _
    change coneProjMap n pq.1 pq.2 f μ = 0
    by_cases hc : InRallisCone pq.1 pq.2 μ
    · rw [coneProjMap_apply_of_mem f hc, hf0]
    · exact coneProjMap_apply_of_not_mem f hc

/-- Ambient critical decomposition: $\bigsqcup_{p + q = n} R_n(p, q) = I_n(0, \chi_\infty)_K$. -/
theorem crit_iSup_eq_principal (n : ℕ) :
    (⨆ pq ∈ sigSet n, rallisSubmodule n pq.1 pq.2) = principalSubmodule n n := by
  apply le_antisymm
  · exact iSup₂_le (fun _ hpq ↦ rallisSubmodule_le_prin hpq)
  · intro f hf
    rw [← sum_coneProjMap_eq hf]
    apply Submodule.sum_mem
    intro pq hpq
    exact Submodule.mem_iSup_of_mem pq
      (Submodule.mem_iSup_of_mem hpq ((coneProjMap_mem_and_idem n pq.1 pq.2).1 f))

/-- In the stable Siegel–Weil range $p \ge n, q \ge n$, $R_n(p, q) = I_n(s_0, \chi_\infty)_K$. -/
theorem stable_rallis_eq_principal {n p q : ℕ} (hp : n ≤ p) (hq : n ≤ q) :
    rallisSubmodule n p q = principalSubmodule (p + q) n := by
  apply le_antisymm
  · exact rallisSubmodule_le_prin (by rw [mem_sigSet])
  · exact Finsupp.supported_mono (fun _ hadm ↦ inRallisCone_of_stable hp hq hadm)

/-- Supercritical seesaw submodule containment $R_n(n - q, n - p) \subseteq R_n(p, q)$. -/
theorem seesaw_rallisSubmodule_le {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (hge : n ≤ p + q) :
    rallisSubmodule n (n - q) (n - p) ≤ rallisSubmodule n p q :=
  Finsupp.supported_mono (fun _ hc ↦ inRallisCone_seesaw_le hp hq hge hc)

/-- Adjacent supercritical submodules $R_n(p, q + 1), R_n(p + 1, q)$ overlap for $n \le p + q$. -/
theorem super_adj_not_disjoint {n p q : ℕ} (hge : n ≤ p + q) :
    ¬ Disjoint (rallisSubmodule n p (q + 1)) (rallisSubmodule n (p + 1) q) := by
  rw [Submodule.disjoint_def]
  intro hdisj
  have hover := superOverlap_mem_adj_cones hge
  let v := Finsupp.single (superOverlapWeight p (q + 1) n) (1 : ℂ)
  have hv0 := hdisj v (single_mem_rallis hover.1 1) (single_mem_rallis hover.2 1)
  have h1 : v (superOverlapWeight p (q + 1) n) = 1 := Finsupp.single_eq_same
  rw [hv0, Finsupp.zero_apply] at h1
  exact one_ne_zero h1.symm

/-- Intrinsic critical Rallis submodule inside $I_n(0, \chi_\infty)_K$. -/
noncomputable def critSubmodule (n p q : ℕ) : Submodule ℂ ↥(principalSubmodule n n) :=
  (rallisSubmodule n p q).comap (principalSubmodule n n).subtype

/-- Pairwise disjointness of intrinsic critical Rallis submodules inside $I_n(0, \chi_\infty)_K$. -/
theorem disjoint_critSubmodule {n p₁ q₁ p₂ q₂ : ℕ}
    (h₁ : (p₁, q₁) ∈ sigSet n) (h₂ : (p₂, q₂) ∈ sigSet n) (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    Disjoint (critSubmodule n p₁ q₁) (critSubmodule n p₂ q₂) := by
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  apply Subtype.ext
  have hdisj := disjoint_rallisSubmodule le_rfl h₁ h₂ hne
  rw [Submodule.disjoint_def] at hdisj
  exact hdisj v.1 hv₁ hv₂

/-- Intrinsic linear Rallis projector $\pi_{p, q}$ on $I_n(0, \chi_\infty)_K$. -/
noncomputable def rallisProj (n p q : ℕ) :
    ↥(principalSubmodule n n) →ₗ[ℂ] ↥(principalSubmodule n n) where
  toFun v :=
    ⟨coneProjMap n p q v.1, by
      rw [mem_principal_iff]
      intro μ hμ
      have hsupp : μ ∈ v.1.support := by
        by_contra hnot
        have hv0 : v.1 μ = 0 := Finsupp.notMem_support_iff.mp hnot
        by_cases hc : InRallisCone p q μ
        · have hval := coneProjMap_apply_of_mem v.1 hc
          rw [hv0] at hval
          exact Finsupp.mem_support_iff.mp hμ hval
        · exact Finsupp.mem_support_iff.mp hμ (coneProjMap_apply_of_not_mem v.1 hc)
      exact mem_principal_iff.mp v.2 μ hsupp⟩
  map_add' u v := Subtype.ext (map_add (coneProjMap n p q) u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul (coneProjMap n p q) c v.1)

/-- Idempotence of each intrinsic critical Rallis projector $\pi_{p, q}$. -/
theorem rallisProj_idem (n p q : ℕ) : rallisProj n p q ∘ₗ rallisProj n p q = rallisProj n p q := by
  ext v : 1
  exact Subtype.ext (LinearMap.congr_fun (coneProjMap_mem_and_idem n p q).2 v.1)

/-- The image of $\pi_{p, q}$ equals the intrinsic critical Rallis submodule. -/
theorem range_rallisProj (n p q : ℕ) :
    LinearMap.range (rallisProj n p q) = critSubmodule n p q := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (coneProjMap_mem_and_idem n p q).1 v.1
  · intro v hv
    refine ⟨v, Subtype.ext ?_⟩
    ext μ
    change coneProjMap n p q v.1 μ = v.1 μ
    by_cases hsupp : μ ∈ v.1.support
    · exact coneProjMap_apply_of_mem v.1 (mem_rallis_iff.mp hv μ hsupp)
    · have hv0 : v.1 μ = 0 := Finsupp.notMem_support_iff.mp hsupp
      by_cases hc : InRallisCone p q μ
      · exact coneProjMap_apply_of_mem v.1 hc
      · rw [coneProjMap_apply_of_not_mem v.1 hc, hv0]

/-- Projector orthogonality $\pi_{p_1, q_1} \circ \pi_{p_2, q_2} = 0$ on $\Sigma_n$. -/
theorem rallisProj_comp_eq_zero {n p₁ q₁ p₂ q₂ : ℕ}
    (h₁ : (p₁, q₁) ∈ sigSet n) (h₂ : (p₂, q₂) ∈ sigSet n) (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    rallisProj n p₁ q₁ ∘ₗ rallisProj n p₂ q₂ = 0 := by
  ext v : 1
  apply Subtype.ext
  ext μ
  change coneProjMap n p₁ q₁ (coneProjMap n p₂ q₂ v.1) μ = 0
  by_cases hc₁ : InRallisCone p₁ q₁ μ
  · rw [coneProjMap_apply_of_mem _ hc₁]
    exact coneProjMap_apply_of_not_mem v.1
      (rallisCone_disjoint_of_le le_rfl h₁ h₂ hne hc₁)
  · exact coneProjMap_apply_of_not_mem _ hc₁

/-- Resolution of identity $\sum_{(p, q) \in \Sigma_n} \pi_{p, q} = \mathrm{id}$ at $s_0 = 0$. -/
theorem sum_rallisProj_eq_id (n : ℕ) : ∑ pq ∈ sigSet n, rallisProj n pq.1 pq.2 = LinearMap.id := by
  ext v : 1
  apply Subtype.ext
  rw [LinearMap.sum_apply, (principalSubmodule n n).coe_sum, LinearMap.id_apply]
  exact sum_coneProjMap_eq v.2

/-- Exact internal direct-sum exhaustion on $I_n(0, \chi_\infty)_K$. -/
theorem iSup_critSubmodule_eq_top (n : ℕ) : (⨆ pq ∈ sigSet n, critSubmodule n pq.1 pq.2) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : ∑ pq ∈ sigSet n, rallisProj n pq.1 pq.2 v = v := by
    have hid := LinearMap.congr_fun (sum_rallisProj_eq_id n) v
    rwa [LinearMap.sum_apply, LinearMap.id_apply] at hid
  rw [← hv]
  apply Submodule.sum_mem
  intro pq hpq
  exact Submodule.mem_iSup_of_mem pq
    (Submodule.mem_iSup_of_mem hpq ((coneProjMap_mem_and_idem n pq.1 pq.2).1 v.1))

/-! ### Sesquilinear $L^2(K)$ inner product, unitarity, and truncated socle slices -/
private theorem conj_mul_re_eq (z : ℂ) : (starRingEnd ℂ z * z).re = z.re * z.re + z.im * z.im := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem conj_mul_re_nonneg (z : ℂ) : 0 ≤ (starRingEnd ℂ z * z).re := by
  rw [conj_mul_re_eq]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

private theorem conj_mul_re_pos {z : ℂ} (hz : z ≠ 0) : 0 < (starRingEnd ℂ z * z).re := by
  rw [conj_mul_re_eq]
  by_cases hre : z.re = 0
  · have him : z.im ≠ 0 := fun him0 ↦ hz (Complex.ext hre him0)
    rw [hre, zero_mul, zero_add]
    exact mul_self_pos.mpr him
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hre) (mul_self_nonneg z.im)

/-- Canonical sesquilinear $L^2(K)$ inner product on finitely supported $K$-type packets. -/
noncomputable def modeInner {n : ℕ} (f g : (Fin n → ℤ) →₀ ℂ) : ℂ :=
  ∑ μ ∈ f.support, starRingEnd ℂ (f μ) * g μ

/-- Conjugate symmetry of the sesquilinear $L^2(K)$ packet pairing. -/
theorem modeInner_conj_symm {n : ℕ} (f g : (Fin n → ℤ) →₀ ℂ) :
    modeInner g f = starRingEnd ℂ (modeInner f g) := by
  classical
  simp only [modeInner, map_sum, map_mul, starRingEnd_self_apply]
  have h₁ : ∑ μ ∈ g.support, starRingEnd ℂ (g μ) * f μ =
      ∑ μ ∈ f.support ∪ g.support, starRingEnd ℂ (g μ) * f μ := by
    apply Finset.sum_subset Finset.subset_union_right
    intro μ _ hng
    rw [Finsupp.notMem_support_iff.mp hng, map_zero, zero_mul]
  have h₂ : ∑ μ ∈ f.support, f μ * starRingEnd ℂ (g μ) =
      ∑ μ ∈ f.support ∪ g.support, f μ * starRingEnd ℂ (g μ) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro μ _ hnf
    rw [Finsupp.notMem_support_iff.mp hnf, zero_mul]
  rw [h₁, h₂]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- Right $\mathbb{C}$-linearity and additivity of the sesquilinear $L^2(K)$ packet pairing. -/
theorem modeInner_linear_right {n : ℕ} (c : ℂ) (f g₁ g₂ : (Fin n → ℤ) →₀ ℂ) :
    modeInner f (c • g₁ + g₂) = c * modeInner f g₁ + modeInner f g₂ := by
  simp only [modeInner, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Every packet has real non-negative $L^2(K)$ self-pairing. -/
theorem modeInner_self_nonneg {n : ℕ} (f : (Fin n → ℤ) →₀ ℂ) :
    0 ≤ (modeInner f f).re ∧ (modeInner f f).im = 0 := by
  simp only [modeInner, Complex.re_sum, Complex.im_sum]
  refine ⟨Finset.sum_nonneg (fun μ _ ↦ conj_mul_re_nonneg (f μ)), ?_⟩
  apply Finset.sum_eq_zero
  intro μ _
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Strict positive-definiteness predicate on a $\mathbb{C}$-submodule of $K$-type packets. -/
def IsUnitaryPositive {n : ℕ} (W : Submodule ℂ ((Fin n → ℤ) →₀ ℂ)) : Prop :=
  ∀ f ∈ W, f ≠ 0 → 0 < (modeInner f f).re

/-- The $L^2(K)$ self-pairing vanishes iff the packet vanishes identically. -/
theorem modeInner_eq_zero_iff {n : ℕ} {f : (Fin n → ℤ) →₀ ℂ} : modeInner f f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨μ₀, hμ₀⟩ : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    have hpos := conj_mul_re_pos (Finsupp.mem_support_iff.mp hμ₀)
    have hsum_re : (starRingEnd ℂ (f μ₀) * f μ₀).re ≤ (modeInner f f).re := by
      simp only [modeInner, Complex.re_sum]
      exact Finset.single_le_sum (fun μ _ ↦ conj_mul_re_nonneg (f μ)) hμ₀
    rw [h0, Complex.zero_re] at hsum_re
    linarith
  · rintro rfl
    simp only [modeInner, Finsupp.support_zero, Finset.sum_empty]

/-- Every Rallis submodule $R_n(p, q)$ carries a strictly positive-definite $L^2(K)$ pairing. -/
theorem isUnitaryPositive_rallis (n p q : ℕ) : IsUnitaryPositive (rallisSubmodule n p q) := by
  intro f _ hne
  have hnonneg := modeInner_self_nonneg f
  by_contra hle
  have hre0 : (modeInner f f).re = 0 := by linarith [hnonneg.1]
  exact hne (modeInner_eq_zero_iff.mp (Complex.ext hre0 hnonneg.2))

/-- Sesquilinear $L^2(K)$-orthogonality across distinct signatures in $\Sigma_m$ for $m \le n$. -/
theorem modeInner_orthogonal {m n p₁ q₁ p₂ q₂ : ℕ}
    (hm : m ≤ n) (h₁ : (p₁, q₁) ∈ sigSet m) (h₂ : (p₂, q₂) ∈ sigSet m)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) {f g : (Fin n → ℤ) →₀ ℂ}
    (hf : f ∈ rallisSubmodule n p₁ q₁) (hg : g ∈ rallisSubmodule n p₂ q₂) :
    modeInner f g = 0 := by
  simp only [modeInner]
  apply Finset.sum_eq_zero
  intro μ hμ
  have hnc₂ := rallisCone_disjoint_of_le hm h₁ h₂ hne (mem_rallis_iff.mp hf μ hμ)
  have hg0 : g μ = 0 := by
    by_contra hgne
    exact hnc₂ (mem_rallis_iff.mp hg μ (Finsupp.mem_support_iff.mpr hgne))
  rw [hg0, mul_zero]

/-- Self-adjointness of each critical Rallis projector $\pi_{p, q}$ with respect to $L^2(K)$. -/
theorem modeInner_rallisProj_adj {n p q : ℕ} (u v : ↥(principalSubmodule n n)) :
    modeInner (rallisProj n p q u).1 v.1 = modeInner u.1 (rallisProj n p q v).1 := by
  classical
  change ∑ μ ∈ (coneProjMap n p q u.1).support, starRingEnd ℂ (coneProjMap n p q u.1 μ) * v.1 μ =
    ∑ μ ∈ u.1.support, starRingEnd ℂ (u.1 μ) * coneProjMap n p q v.1 μ
  have hsub : (coneProjMap n p q u.1).support ⊆ u.1.support := by
    intro μ hμ
    by_contra hnot
    have hu0 : u.1 μ = 0 := Finsupp.notMem_support_iff.mp hnot
    by_cases hc : InRallisCone p q μ
    · have hval := coneProjMap_apply_of_mem u.1 hc
      rw [hu0] at hval
      exact Finsupp.mem_support_iff.mp hμ hval
    · exact Finsupp.mem_support_iff.mp hμ (coneProjMap_apply_of_not_mem u.1 hc)
  have hleft :
      ∑ μ ∈ (coneProjMap n p q u.1).support, starRingEnd ℂ (coneProjMap n p q u.1 μ) * v.1 μ =
        ∑ μ ∈ u.1.support, starRingEnd ℂ (coneProjMap n p q u.1 μ) * v.1 μ := by
    apply Finset.sum_subset hsub
    intro μ _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, map_zero, zero_mul]
  rw [hleft]
  apply Finset.sum_congr rfl
  intro μ _
  by_cases hc : InRallisCone p q μ
  · rw [coneProjMap_apply_of_mem u.1 hc, coneProjMap_apply_of_mem v.1 hc]
  · rw [coneProjMap_apply_of_not_mem u.1 hc, coneProjMap_apply_of_not_mem v.1 hc,
      map_zero, zero_mul, mul_zero]

/-- Parseval identity on $I_n(0, \chi_\infty)_K$ across all critical Rallis projections. -/
theorem modeInner_crit_parseval {n : ℕ} (u v : ↥(principalSubmodule n n)) : modeInner u.1 v.1 =
      ∑ pq ∈ sigSet n, modeInner (rallisProj n pq.1 pq.2 u).1 (rallisProj n pq.1 pq.2 v).1 := by
  have hcoe_v : v.1 = ∑ pq ∈ sigSet n, (rallisProj n pq.1 pq.2 v).1 := by
    have hid := LinearMap.congr_fun (sum_rallisProj_eq_id n) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at hid
    conv_lhs => rw [← hid]
    exact (principalSubmodule n n).coe_sum _ _
  have hstep :
      modeInner u.1 v.1 = ∑ pq ∈ sigSet n, modeInner u.1 (rallisProj n pq.1 pq.2 v).1 := by
    conv_lhs => rw [hcoe_v]
    simp only [modeInner]
    have hexpand : ∀ μ : Fin n → ℤ,
        starRingEnd ℂ (u.1 μ) * (∑ pq ∈ sigSet n, (rallisProj n pq.1 pq.2 v).1) μ =
          ∑ pq ∈ sigSet n, starRingEnd ℂ (u.1 μ) * (rallisProj n pq.1 pq.2 v).1 μ := by
      intro μ
      have hlap := map_sum (Finsupp.lapply (R := ℂ) μ)
        (fun pq : ℕ × ℕ ↦ (rallisProj n pq.1 pq.2 v).1) (sigSet n)
      simp only [Finsupp.lapply_apply] at hlap
      rw [hlap, Finset.mul_sum]
    simp_rw [hexpand]
    exact Finset.sum_comm
  rw [hstep]
  apply Finset.sum_congr rfl
  intro pq _
  have hidem := LinearMap.congr_fun (rallisProj_idem n pq.1 pq.2) v
  rw [LinearMap.comp_apply] at hidem
  conv_lhs => rw [← hidem]
  exact (modeInner_rallisProj_adj u (rallisProj n pq.1 pq.2 v)).symm

/-- Finite $d$-mode $K$-type socle slice for signature $(p, q)$ with Plancherel norm weights. -/
structure RallisSocleSlice (n d : ℕ) where
  /-- Positive Hermitian rank $p$ of the target dual-pair signature $(p, q)$. -/
  posSig : ℕ
  /-- Negative Hermitian rank $q$ of the target dual-pair signature $(p, q)$. -/
  negSig : ℕ
  /-- Doubled highest-weight chart indexing the $d$ selected $K$-types. -/
  weightChart : Fin d → Fin n → ℤ
  /-- Positive Plancherel norm weights on the $d$ selected $K$-types. -/
  modeWeight : Fin d → ℝ

/-- Total Hermitian rank $m = p + q$ of a finite $K$-type socle slice. -/
def sliceRank {n d : ℕ} (S : RallisSocleSlice n d) : ℕ := S.posSig + S.negSig

/-- Admissibility predicate for a finite $K$-type socle slice. -/
def IsAdmissibleSlice {n d : ℕ} (S : RallisSocleSlice n d) : Prop :=
  (∀ k : Fin d, IsAdmissibleWeight (sliceRank S) (S.weightChart k)) ∧
    Function.Injective S.weightChart ∧
    (∀ k : Fin d, 0 < S.modeWeight k)

/-- Canonical $\mathbb{C}$-linear embedding of a $d$-mode slice into the ambient packet space. -/
noncomputable def sliceEmbed {n d : ℕ} (S : RallisSocleSlice n d) :
    (Fin d → ℂ) →ₗ[ℂ] ((Fin n → ℤ) →₀ ℂ) where
  toFun v := ∑ k : Fin d, Finsupp.single (S.weightChart k) (v k)
  map_add' u v := by simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.smul_single',
      Finset.smul_sum]

/-- Every embedded slice vector lies in the principal series submodule of rank $p + q$. -/
theorem sliceEmbed_mem_principal {n d : ℕ} {S : RallisSocleSlice n d}
    (hS : IsAdmissibleSlice S) (v : Fin d → ℂ) :
    sliceEmbed S v ∈ principalSubmodule (sliceRank S) n := by
  change (∑ k : Fin d, Finsupp.single (S.weightChart k) (v k)) ∈
    principalSubmodule (sliceRank S) n
  exact Submodule.sum_mem _ (fun k _ ↦ single_mem_principal (hS.1 k) (v k))

private theorem sliceEmbed_eval_chart {n d : ℕ} {S : RallisSocleSlice n d}
    (hinj : Function.Injective S.weightChart) (v : Fin d → ℂ) (k : Fin d) :
    sliceEmbed S v (S.weightChart k) = v k := by
  have hlap := map_sum (Finsupp.lapply (R := ℂ) (S.weightChart k))
    (fun j : Fin d ↦ Finsupp.single (S.weightChart j) (v j)) Finset.univ
  simp only [Finsupp.lapply_apply] at hlap
  change (∑ j : Fin d, Finsupp.single (S.weightChart j) (v j)) (S.weightChart k) = v k
  rw [hlap, Finset.sum_eq_single k]
  · exact Finsupp.single_eq_same
  · intro j _ hjk
    exact Finsupp.single_eq_of_ne (fun heq ↦ hjk (hinj heq.symm))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ k))

/-- Injectivity of the linear embedding for any admissible socle slice. -/
theorem sliceEmbed_injective {n d : ℕ} {S : RallisSocleSlice n d}
    (hS : IsAdmissibleSlice S) : Function.Injective (sliceEmbed S) := by
  intro u v huv
  ext k
  rw [← sliceEmbed_eval_chart hS.2.1 u k, ← sliceEmbed_eval_chart hS.2.1 v k, huv]

/-- Finite-dimensional Rallis cone submodule cut out inside $\mathbb{C}^d$ by a socle slice. -/
noncomputable def sliceSubmodule {n d : ℕ} (S : RallisSocleSlice n d) : Submodule ℂ (Fin d → ℂ) :=
  (rallisSubmodule n S.posSig S.negSig).comap (sliceEmbed S)

/-- Coordinate characterization of membership in the slice Rallis submodule. -/
theorem mem_sliceSubmodule_iff {n d : ℕ} {S : RallisSocleSlice n d}
    (hS : IsAdmissibleSlice S) {v : Fin d → ℂ} :
    v ∈ sliceSubmodule S ↔
      ∀ k : Fin d, v k ≠ 0 → InRallisCone S.posSig S.negSig (S.weightChart k) := by
  rw [sliceSubmodule, Submodule.mem_comap, mem_rallis_iff]
  refine ⟨fun hv k hvk ↦ ?_, fun hk μ hμ ↦ ?_⟩
  · apply hv (S.weightChart k)
    rw [Finsupp.mem_support_iff, sliceEmbed_eval_chart hS.2.1 v k]
    exact hvk
  · have hne : sliceEmbed S v μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    have hex : ∃ k : Fin d, (Finsupp.single (S.weightChart k) (v k)) μ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      have hlap := map_sum (Finsupp.lapply (R := ℂ) μ)
        (fun j : Fin d ↦ Finsupp.single (S.weightChart j) (v j)) Finset.univ
      simp only [Finsupp.lapply_apply] at hlap
      change (∑ j : Fin d, Finsupp.single (S.weightChart j) (v j)) μ = 0
      rw [hlap]
      exact Finset.sum_eq_zero (fun j _ ↦ hall j)
    obtain ⟨k, hkne⟩ := hex
    have hμeq : μ = S.weightChart k := by
      by_contra hneq
      exact hkne (Finsupp.single_eq_of_ne hneq)
    have hvk : v k ≠ 0 := by
      intro hv0
      rw [hv0, Finsupp.single_zero, Finsupp.zero_apply] at hkne
      exact hkne rfl
    rw [hμeq]
    exact hk k hvk

/-- Weighted sesquilinear Hermitian pairing on a $d$-mode socle slice. -/
noncomputable def sliceInner {n d : ℕ} (S : RallisSocleSlice n d) (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, (S.modeWeight k : ℂ) * starRingEnd ℂ (u k) * v k

/-- Strict positive-definiteness of the weighted Hermitian pairing on an admissible slice. -/
theorem sliceInner_pos_of_ne_zero {n d : ℕ} {S : RallisSocleSlice n d}
    (hS : IsAdmissibleSlice S) {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < (sliceInner S v v).re := by
  have hex : ∃ k : Fin d, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  simp only [sliceInner, Complex.re_sum]
  have hterm : ∀ k : Fin d,
      ((S.modeWeight k : ℂ) * starRingEnd ℂ (v k) * v k).re =
        S.modeWeight k * (starRingEnd ℂ (v k) * v k).re := by
    intro k
    rw [mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpos_k₀ : 0 < ((S.modeWeight k₀ : ℂ) * starRingEnd ℂ (v k₀) * v k₀).re := by
    rw [hterm k₀]
    exact mul_pos (hS.2.2 k₀) (conj_mul_re_pos hk₀)
  have hle : ((S.modeWeight k₀ : ℂ) * starRingEnd ℂ (v k₀) * v k₀).re ≤
      ∑ k : Fin d, ((S.modeWeight k : ℂ) * starRingEnd ℂ (v k) * v k).re := by
    apply Finset.single_le_sum ?_ (Finset.mem_univ k₀)
    intro k _
    rw [hterm k]
    exact mul_nonneg (le_of_lt (hS.2.2 k)) (conj_mul_re_nonneg (v k))
  linarith
end SubmoduleSocle

/-! ### Closed ground verifications on $\mathrm{U}(1, 1)$, $\mathrm{U}(2, 2)$, and
$\mathrm{U}(3, 3)$ -/

section GroundVerifications
private theorem chart_inj_of_coord {n d : ℕ} (w : Fin d → Fin n → ℤ) (i₀ : Fin n)
    (hanti : ∀ k₁ k₂ : Fin d, k₁ < k₂ → w k₂ i₀ < w k₁ i₀) :
    Function.Injective w := by
  intro k₁ k₂ heq
  have hi := congr_fun heq i₀
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso
    have h := hanti k₁ k₂ hlt
    omega
  · rfl
  · exfalso
    have h := hanti k₂ k₁ hgt
    omega

/-- Closed $\mathrm{U}(1, 1)$ verification: $|\Sigma_1| = 2$ and $s_0(1, 1) = 0$. -/
theorem u11_sig_and_point :
    sigSet 1 = {(0, 1), (1, 0)} ∧ (sigSet 1).card = 2 ∧ rallisPoint 1 1 = (0 : ℝ) := by
  refine ⟨?_, card_sigSet 1, rallisPoint_self 1⟩
  ext ⟨p, q⟩
  simp only [mem_sigSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Closed verification of the opposite Weil shifts $+1$ and $-1$ on $\mathrm{U}(1, 1)$. -/
theorem u11_weilShift_dichotomy : weilShift 1 0 = 1 ∧ weilShift 0 1 = -1 := by
  simp only [weilShift]
  omega

/-- Closed ground verification of dominance on $\mathrm{U}(2, 2)$ for $(4, -2)$. -/
theorem isDomTuple_u22_ground : IsDomTuple (![4, -2] : Fin 2 → ℤ) := by
  unfold IsDomTuple
  decide

/-- Closed ground verification of the relative $(1, 1)$ cone on $\mathrm{U}(2, 2)$ for $(2, -1)$. -/
theorem inRelativeCone_u22_ground : InRelativeCone 1 1 (![2, -1] : Fin 2 → ℤ) := by
  unfold InRelativeCone
  decide

/-- Closed ground verification of the parity-$2$ condition on $\mathrm{U}(2, 2)$ for $(4, -2)$. -/
theorem hasParityShift_u22_ground : HasParityShift 2 (![4, -2] : Fin 2 → ℤ) := by
  unfold HasParityShift
  decide

/-- Closed ground verification of weight admissibility on $\mathrm{U}(2, 2)$ for $(4, -2)$. -/
theorem isAdmissible_u22_ground : IsAdmissibleWeight 2 (![4, -2] : Fin 2 → ℤ) :=
  ⟨isDomTuple_u22_ground, hasParityShift_u22_ground⟩

/-- Closed ground verification of membership in $C_2(1, 1)$ for $(4, -2)$. -/
theorem inRallisCone_u22_ground : InRallisCone 1 1 (![4, -2] : Fin 2 → ℤ) := by
  refine ⟨isAdmissible_u22_ground, ?_, ?_⟩
  · simp only [weilShift]
    decide
  · simp only [weilShift]
    decide

/-- Closed ground evaluation of positive and negative sign ranks on $\mathrm{U}(2, 2)$. -/
theorem posRank_negRank_u22_ground :
    posRank (![4, -2] : Fin 2 → ℤ) = 1 ∧ negRank (![4, -2] : Fin 2 → ℤ) = 1 := by
  simp only [posRank, negRank]
  decide

/-- Closed $\mathrm{U}(2, 2)$ verification of $R_2(2, 0) \oplus R_2(1, 1) \oplus R_2(0, 2)$. -/
theorem u22_crit_three_cones :
    (posCut (![4, 2] : Fin 2 → ℤ), negCut (![4, 2] : Fin 2 → ℤ)) = (2, 0) ∧
      (posCut (![4, -2] : Fin 2 → ℤ), negCut (![4, -2] : Fin 2 → ℤ)) = (1, 1) ∧
      (posCut (![-2, -4] : Fin 2 → ℤ), negCut (![-2, -4] : Fin 2 → ℤ)) = (0, 2) := by
  simp only [posCut, negCut]
  decide

/-- Closed $\mathrm{U}(2, 2)$ verification of $s_0(1, 2) = -1/2$ and admissibility of $(1, -1)$. -/
theorem u22_subcrit_point_and_adm :
    rallisPoint 1 2 = (-1 / 2 : ℝ) ∧ IsAdmissibleWeight 1 (![1, -1] : Fin 2 → ℤ) := by
  refine ⟨?_, ?_⟩
  · simp only [rallisPoint]
    norm_num
  · unfold IsAdmissibleWeight IsDomTuple HasParityShift
    decide

/-- Closed $\mathrm{U}(2, 2)$ verification that $(1, -1) \notin C_2(1, 0) \cup C_2(0, 1)$. -/
theorem u22_subcrit_quotient_mode :
    ¬ InRallisCone 1 0 (![1, -1] : Fin 2 → ℤ) ∧ ¬ InRallisCone 0 1 (![1, -1] : Fin 2 → ℤ) := by
  refine ⟨?_, ?_⟩
  · intro hc
    have hge := hc.2.2 1 (by omega)
    simp only [weilShift, Matrix.cons_val_one, Matrix.cons_val_zero] at hge
    omega
  · intro hc
    have hle := hc.2.1 0 (by omega)
    simp only [weilShift, Matrix.cons_val_zero] at hle
    omega

/-- Closed ground verification of $L^2(K)$ unitary positivity on $R_2(1, 1)$. -/
theorem isUnitaryPositive_u22_ground : IsUnitaryPositive (rallisSubmodule 2 1 1) :=
  isUnitaryPositive_rallis 2 1 1

/-- Supercritical $m = 3$ ($p = 2, q = 1$) closed socle slice on $\mathrm{U}(2, 2)$. -/
def u22SuperSlice : RallisSocleSlice 2 3 where
  posSig := 2
  negSig := 1
  weightChart := ![![3, 1], ![1, -1], ![-1, -3]]
  modeWeight := ![2, 3, 5]

/-- Critical $m = 3$ ($p = 2, q = 1$, $s_0 = 0$) closed socle slice on $\mathrm{U}(3, 3)$. -/
def u33CritSlice : RallisSocleSlice 3 4 where
  posSig := 2
  negSig := 1
  weightChart := ![![5, 3, 3], ![5, 1, -1], ![3, -1, -3], ![-3, -5, -7]]
  modeWeight := ![2, 5, 7, 11]

/-- Closed ground admissibility verification for the supercritical $\mathrm{U}(2, 2)$ slice. -/
theorem isAdmissibleSlice_u22Super : IsAdmissibleSlice u22SuperSlice := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sliceRank IsAdmissibleWeight IsDomTuple HasParityShift u22SuperSlice
    decide
  · apply chart_inj_of_coord u22SuperSlice.weightChart 0
    simp only [u22SuperSlice]
    decide
  · intro k
    fin_cases k
    · change (0 : ℝ) < 2
      norm_num
    · change (0 : ℝ) < 3
      norm_num
    · change (0 : ℝ) < 5
      norm_num

/-- Closed evaluation of rank, embedding, and Hermitian norm on the $\mathrm{U}(2, 2)$ slice. -/
theorem u22SuperSlice_eval : sliceRank u22SuperSlice = 3 ∧
      sliceEmbed u22SuperSlice ![1, 2, 0] (u22SuperSlice.weightChart 1) = 2 ∧
      sliceInner u22SuperSlice ![1, 2, 0] ![1, 2, 0] = 14 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [sliceEmbed_eval_chart isAdmissibleSlice_u22Super.2.1]
    rfl
  · simp only [sliceInner, u22SuperSlice, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_ofNat]
    norm_num

/-- Closed ground admissibility verification for the critical $\mathrm{U}(3, 3)$ slice. -/
theorem isAdmissibleSlice_u33Crit : IsAdmissibleSlice u33CritSlice := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sliceRank IsAdmissibleWeight IsDomTuple HasParityShift u33CritSlice
    decide
  · apply chart_inj_of_coord u33CritSlice.weightChart 1
    simp only [u33CritSlice]
    decide
  · intro k
    fin_cases k
    · change (0 : ℝ) < 2
      norm_num
    · change (0 : ℝ) < 5
      norm_num
    · change (0 : ℝ) < 7
      norm_num
    · change (0 : ℝ) < 11
      norm_num

/-- Closed $\mathrm{U}(3, 3)$ verification for $|\Sigma_3| = 4$ and summands $(3, 0), (2, 1)$. -/
theorem u33CritSlice_four_summands : (sigSet 3).card = 4 ∧
      (posCut (u33CritSlice.weightChart 0), negCut (u33CritSlice.weightChart 0)) = (3, 0) ∧
      (posCut (u33CritSlice.weightChart 1), negCut (u33CritSlice.weightChart 1)) = (2, 1) := by
  refine ⟨card_sigSet 3, ?_, ?_⟩
  · simp only [posCut, negCut, u33CritSlice]
    decide
  · simp only [posCut, negCut, u33CritSlice]
    decide

/-- Closed $\mathrm{U}(3, 3)$ verification for $(1, 2), (0, 3)$ and slice submodule membership. -/
theorem u33CritSlice_conj_summands :
    (posCut (u33CritSlice.weightChart 2), negCut (u33CritSlice.weightChart 2)) = (1, 2) ∧
      (posCut (u33CritSlice.weightChart 3), negCut (u33CritSlice.weightChart 3)) = (0, 3) ∧
      (![0, 1, 0, 0] : Fin 4 → ℂ) ∈ sliceSubmodule u33CritSlice := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [posCut, negCut, u33CritSlice]
    decide
  · simp only [posCut, negCut, u33CritSlice]
    decide
  · rw [mem_sliceSubmodule_iff isAdmissibleSlice_u33Crit]
    intro k hvk
    fin_cases k
    · exact False.elim (hvk rfl)
    · have hadm : IsAdmissibleWeight 3 (u33CritSlice.weightChart 1) :=
        isAdmissibleSlice_u33Crit.1 1
      have hcut := u33CritSlice_four_summands.2.2
      have hpq : (2, 1) ∈ sigSet 3 := by
        rw [mem_sigSet]
        decide
      exact (inRallisCone_crit_iff hpq hadm).mpr hcut.symm
    · exact False.elim (hvk rfl)
    · exact False.elim (hvk rfl)

/-- Non-emptiness of admissible $4$-mode critical socle slices on $\mathrm{U}(3, 3)$. -/
theorem exists_admissibleSlice_u33 :
    ∃ S : RallisSocleSlice 3 4, IsAdmissibleSlice S ∧ sliceRank S = 3 :=
  ⟨u33CritSlice, isAdmissibleSlice_u33Crit, rfl⟩
end GroundVerifications
end RepresentationTheory.RealReductive.ArchimedeanRallisSocle
