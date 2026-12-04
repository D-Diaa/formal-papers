module

public import PaperLib.GroupTheory.FiniteAbelian.Olson
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The Baker–Schmidt Theorem for Zero-One Polynomial Systems over Finite Abelian $p$-Groups

This module proves the **Baker–Schmidt theorem** (R. Baker & W. Schmidt, *Diophantine problems in
variables restricted to the values $0$ and $1$*, J. Number Theory 12(4) (1980), 460–486,
Theorem 2) in full generality under standard Lean axioms, together with its degree-$1$
linear-system specializations and an explicit sharpness counterexample at $s = d\,(D(G) - 1)$.

Given a prime $p$, a finite family $(G_i)_{i \in \iota}$ of finite additive abelian $p$-groups,
and multivariate polynomials $\mathcal{F}_i \in G_i[x_1, \dots, x_s]$ of total degree at most
$d_i$, if the number of $\{0, 1\}$-variables satisfies
$$s \;\ge\; \sum_{i \in \iota} d_i\,(D(G_i) - 1) + 1,$$
then the numbers $A(\mathcal{F})$ and $B(\mathcal{F})$ of even-weight and odd-weight Boolean
solutions $\varepsilon \in \{0, 1\}^s$ to $\mathcal{F}_i(\varepsilon) = 0$ ($\forall i \in \iota$)
satisfy $A(\mathcal{F}) \equiv B(\mathcal{F}) \pmod{p}$.

## Main declarations

* **Multivariate polynomials over additive commutative monoids and $\{0, 1\}$-evaluations**:
  `PaperLib.AddCommMonoid.polyTotalDegree`, `PaperLib.AddCommMonoid.polyTotalDegree_def`,
  `PaperLib.AddCommMonoid.polyTotalDegree_le_iff`,
  `PaperLib.AddCommMonoid.polyTotalDegree_mapRange_le`,
  `PaperLib.AddCommMonoid.polyEval`, `PaperLib.AddCommMonoid.polyEval_def`,
  `PaperLib.AddCommMonoid.polyEval_mapRange`,
  `PaperLib.AddCommMonoid.boolVecToNat`, `PaperLib.AddCommMonoid.boolVecToNat_def`,
  `PaperLib.AddCommMonoid.boolWeight`, `PaperLib.AddCommMonoid.boolWeight_def`,
  `PaperLib.AddCommMonoid.evenWeightSolCount`, `PaperLib.AddCommMonoid.evenWeightSolCount_def`,
  `PaperLib.AddCommMonoid.evenWeightSolCount_eq_card_filter`,
  `PaperLib.AddCommMonoid.oddWeightSolCount`, `PaperLib.AddCommMonoid.oddWeightSolCount_def`,
  `PaperLib.AddCommMonoid.oddWeightSolCount_eq_card_filter`,
  `PaperLib.AddCommMonoid.evenWeightSolCount_sub_oddWeightSolCount_eq_sum`,
  `PaperLib.AddCommMonoid.linearPoly`, `PaperLib.AddCommMonoid.linearPoly_def`,
  `PaperLib.AddCommMonoid.polyTotalDegree_linearPoly_le`,
  `PaperLib.AddCommMonoid.polyEval_linearPoly`.
* **Baker–Schmidt alternating sum and congruence**:
  `PaperLib.AddCommGroup.sum_neg_one_pow_boolWeight_filter_polyEval_zmod_eq_zero`,
  `PaperLib.AddCommGroup.sum_neg_one_pow_boolWeight_filter_polyEval_eq_zero`,
  `PaperLib.AddCommGroup.bakerSchmidt`.
* **Degree-$1$ linear-system specializations and benchmarks**:
  `PaperLib.AddCommGroup.bakerSchmidt_linear`,
  `PaperLib.AddCommGroup.bakerSchmidt_two_linear`,
  `PaperLib.AddCommGroup.bakerSchmidt_two_linear_of_decidableEq`,
  `PaperLib.AddCommGroup.bakerSchmidt_witness_klein_four`,
  `PaperLib.AddCommGroup.not_bakerSchmidt_at_threshold_zmod_three`.
-/

public section

namespace PaperLib

/-! ### 1. Multivariate polynomials over additive commutative monoids and $\{0, 1\}$-evaluations -/

namespace AddCommMonoid

section BoolVectors

/-- Embed a Boolean vector $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}^s$ into
$\{0, 1\}^s \subseteq \mathbb{N}^s$. -/
@[expose] def boolVecToNat {s : ℕ} (ε : Fin s → Bool) : Fin s → ℕ :=
  fun j ↦ if ε j then 1 else 0

/-- Definitional unfolding of `PaperLib.AddCommMonoid.boolVecToNat`. -/
theorem boolVecToNat_def {s : ℕ} (ε : Fin s → Bool) :
    boolVecToNat ε = fun j ↦ if ε j then 1 else 0 := rfl

@[simp]
theorem boolVecToNat_apply {s : ℕ} (ε : Fin s → Bool) (j : Fin s) :
    boolVecToNat ε j = if ε j then 1 else 0 := rfl

/-- The Hamming weight $|\{j \in \mathrm{Fin}\,s \mid \varepsilon_j = \mathrm{true}\}|$ of a
Boolean vector $\varepsilon : \mathrm{Fin}\,s \to \mathrm{Bool}$. -/
@[expose] def boolWeight {s : ℕ} (ε : Fin s → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin s ↦ ε j = true)).card

/-- Definitional unfolding of `PaperLib.AddCommMonoid.boolWeight`. -/
theorem boolWeight_def {s : ℕ} (ε : Fin s → Bool) :
    boolWeight ε = (Finset.univ.filter (fun j : Fin s ↦ ε j = true)).card := rfl

@[simp]
theorem boolWeight_false {s : ℕ} : boolWeight (fun _ : Fin s ↦ false) = 0 := by
  simp [boolWeight_def]

@[simp]
theorem boolWeight_true {s : ℕ} : boolWeight (fun _ : Fin s ↦ true) = s := by
  simp [boolWeight_def]

@[simp]
theorem boolWeight_fin_zero (ε : Fin 0 → Bool) : boolWeight ε = 0 := by
  simp [boolWeight_def]

/-- The Hamming weight of $\varepsilon : \mathrm{Fin}\,s \to \mathrm{Bool}$ is at most $s$. -/
theorem boolWeight_le {s : ℕ} (ε : Fin s → Bool) : boolWeight ε ≤ s := by
  rw [boolWeight_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)

/-- The coordinate sum of `boolVecToNat ε` equals `boolWeight ε`. -/
theorem sum_boolVecToNat {s : ℕ} (ε : Fin s → Bool) :
    ∑ j : Fin s, boolVecToNat ε j = boolWeight ε := by
  simp [boolWeight_def]

end BoolVectors

section PolyDefs

/-- Total degree of a multivariate polynomial $\mathcal{F} \in G[x_1, \dots, x_s]$ represented as
`F : (Fin s →₀ ℕ) →₀ G`, namely $\sup_{\alpha \in \mathrm{supp}(\mathcal{F})} \sum_j \alpha_j$
(taking $0$ on the zero polynomial). -/
@[expose] def polyTotalDegree {s : ℕ} {G : Type*} [Zero G] (F : (Fin s →₀ ℕ) →₀ G) : ℕ :=
  F.support.sup (fun α ↦ α.sum fun _ e ↦ e)

/-- Definitional unfolding of `PaperLib.AddCommMonoid.polyTotalDegree`. -/
theorem polyTotalDegree_def {s : ℕ} {G : Type*} [Zero G] (F : (Fin s →₀ ℕ) →₀ G) :
    polyTotalDegree F = F.support.sup (fun α ↦ α.sum fun _ e ↦ e) := rfl

@[simp]
theorem polyTotalDegree_zero {s : ℕ} {G : Type*} [Zero G] :
    polyTotalDegree (0 : (Fin s →₀ ℕ) →₀ G) = 0 := by
  simp [polyTotalDegree_def]

@[simp]
theorem polyTotalDegree_single {s : ℕ} {G : Type*} [Zero G] (α : Fin s →₀ ℕ) {c : G}
    (hc : c ≠ 0) :
    polyTotalDegree (Finsupp.single α c) = α.sum fun _ e ↦ e := by
  simp [polyTotalDegree_def, Finsupp.support_single, hc]

/-- Upper-bound characterization of `PaperLib.AddCommMonoid.polyTotalDegree`. -/
@[grind =]
theorem polyTotalDegree_le_iff {s : ℕ} {G : Type*} [Zero G] {F : (Fin s →₀ ℕ) →₀ G} {d : ℕ} :
    polyTotalDegree F ≤ d ↔ ∀ α ∈ F.support, (α.sum fun _ e ↦ e) ≤ d := by
  rw [polyTotalDegree_def, Finset.sup_le_iff]

/-- Every exponent multi-index in `F.support` has total degree at most `polyTotalDegree F`. -/
theorem sum_le_polyTotalDegree {s : ℕ} {G : Type*} [Zero G] {F : (Fin s →₀ ℕ) →₀ G}
    {α : Fin s →₀ ℕ} (hα : α ∈ F.support) :
    (α.sum fun _ e ↦ e) ≤ polyTotalDegree F :=
  Finset.le_sup (f := fun β : Fin s →₀ ℕ ↦ β.sum fun _ e ↦ e) hα

/-- Ultrametric degree bound for the sum of two polynomials. -/
theorem polyTotalDegree_add_le {s : ℕ} {G : Type*} [AddZeroClass G]
    (F₁ F₂ : (Fin s →₀ ℕ) →₀ G) :
    polyTotalDegree (F₁ + F₂) ≤ max (polyTotalDegree F₁) (polyTotalDegree F₂) := by
  rw [polyTotalDegree_le_iff]
  intro α hα
  rcases Finset.mem_union.mp (Finsupp.support_add hα) with h₁ | h₂
  · exact (sum_le_polyTotalDegree h₁).trans (le_max_left _ _)
  · exact (sum_le_polyTotalDegree h₂).trans (le_max_right _ _)

/-- Degree bound for a finite sum of polynomials. -/
theorem polyTotalDegree_sum_le {s : ℕ} {G : Type*} [AddCommMonoid G] {κ : Type*}
    (t : Finset κ) (f : κ → (Fin s →₀ ℕ) →₀ G) {d : ℕ}
    (hf : ∀ k ∈ t, polyTotalDegree (f k) ≤ d) :
    polyTotalDegree (∑ k ∈ t, f k) ≤ d := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.sum_insert hk]
    exact (polyTotalDegree_add_le _ _).trans
      (max_le (hf k (Finset.mem_insert_self k t))
        (ih fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk')))

/-- Mapping coefficients along a zero-preserving map does not increase `polyTotalDegree`. -/
theorem polyTotalDegree_mapRange_le {s : ℕ} {G H : Type*} [Zero G] [Zero H]
    (φ : G → H) (hφ : φ 0 = 0) (F : (Fin s →₀ ℕ) →₀ G) :
    polyTotalDegree (Finsupp.mapRange φ hφ F) ≤ polyTotalDegree F := by
  rw [polyTotalDegree_le_iff]
  intro α hα
  exact sum_le_polyTotalDegree (Finsupp.support_mapRange hα)

/-- Evaluation of a polynomial $\mathcal{F} \in G[x_1, \dots, x_s]$ at
$x : \mathrm{Fin}\,s \to \mathbb{N}$ by monomial substitution
$\sum_{\alpha} \bigl(\prod_{j \in \mathrm{supp}(\alpha)} x_j^{\alpha_j}\bigr)
\cdot \mathcal{F}_\alpha$. -/
@[expose] def polyEval {s : ℕ} {G : Type*} [AddCommMonoid G]
    (F : (Fin s →₀ ℕ) →₀ G) (x : Fin s → ℕ) : G :=
  F.sum fun α c ↦ (∏ j ∈ α.support, x j ^ α j) • c

/-- Definitional unfolding of `PaperLib.AddCommMonoid.polyEval`. -/
theorem polyEval_def {s : ℕ} {G : Type*} [AddCommMonoid G]
    (F : (Fin s →₀ ℕ) →₀ G) (x : Fin s → ℕ) :
    polyEval F x = F.sum fun α c ↦ (∏ j ∈ α.support, x j ^ α j) • c := rfl

@[simp]
theorem polyEval_zero {s : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin s → ℕ) :
    polyEval (0 : (Fin s →₀ ℕ) →₀ G) x = 0 := by
  simp [polyEval_def]

@[simp]
theorem polyEval_single {s : ℕ} {G : Type*} [AddCommMonoid G] (α : Fin s →₀ ℕ) (c : G)
    (x : Fin s → ℕ) :
    polyEval (Finsupp.single α c) x = (∏ j ∈ α.support, x j ^ α j) • c := by
  rw [polyEval_def, Finsupp.sum_single_index]
  simp

@[simp]
theorem polyEval_add {s : ℕ} {G : Type*} [AddCommMonoid G]
    (F₁ F₂ : (Fin s →₀ ℕ) →₀ G) (x : Fin s → ℕ) :
    polyEval (F₁ + F₂) x = polyEval F₁ x + polyEval F₂ x := by
  rw [polyEval_def, polyEval_def, polyEval_def, Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; simp [smul_add]

@[simp]
theorem polyEval_finsetSum {s : ℕ} {G : Type*} [AddCommMonoid G] {κ : Type*}
    (t : Finset κ) (f : κ → (Fin s →₀ ℕ) →₀ G) (x : Fin s → ℕ) :
    polyEval (∑ k ∈ t, f k) x = ∑ k ∈ t, polyEval (f k) x := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert k t hk ih => rw [Finset.sum_insert hk, polyEval_add, ih, Finset.sum_insert hk]

/-- Additive homomorphisms commute with `polyEval` via `Finsupp.mapRange`. -/
@[simp]
theorem polyEval_mapRange {s : ℕ} {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (φ : G →+ H) (F : (Fin s →₀ ℕ) →₀ G) (x : Fin s → ℕ) :
    polyEval (Finsupp.mapRange φ φ.map_zero F) x = φ (polyEval F x) := by
  rw [polyEval_def, polyEval_def, map_finsuppSum, Finsupp.sum_mapRange_index]
  · refine Finsupp.sum_congr fun α _ ↦ ?_
    simp [map_nsmul]
  · intro _; simp

/-- Number $A(\mathcal{F})$ of even-weight Boolean solutions $\varepsilon \in \{0, 1\}^s$ to the
polynomial system $\mathcal{F}_i(\varepsilon) = 0$ ($\forall i \in \iota$). -/
@[expose] noncomputable def evenWeightSolCount {s : ℕ} {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) : ℕ :=
  @Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
    (fun ε ↦ Even (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
    (Classical.decPred _) Finset.univ)

/-- Definitional unfolding of `PaperLib.AddCommMonoid.evenWeightSolCount`. -/
theorem evenWeightSolCount_def {s : ℕ} {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) :
    evenWeightSolCount F =
      @Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
        (fun ε ↦ Even (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ) := rfl

/-- Decidable-equality filter formula for `PaperLib.AddCommMonoid.evenWeightSolCount`. -/
theorem evenWeightSolCount_eq_card_filter {s : ℕ} {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, DecidableEq (G i)]
    (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) :
    evenWeightSolCount F =
      (Finset.univ.filter fun ε : Fin s → Bool ↦
        Even (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0).card := by
  rw [evenWeightSolCount_def]
  exact congrArg Finset.card (Finset.filter_congr_decidable Finset.univ _ (Classical.decPred _))

/-- Number $B(\mathcal{F})$ of odd-weight Boolean solutions $\varepsilon \in \{0, 1\}^s$ to the
polynomial system $\mathcal{F}_i(\varepsilon) = 0$ ($\forall i \in \iota$). -/
@[expose] noncomputable def oddWeightSolCount {s : ℕ} {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) : ℕ :=
  @Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
    (fun ε ↦ Odd (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
    (Classical.decPred _) Finset.univ)

/-- Definitional unfolding of `PaperLib.AddCommMonoid.oddWeightSolCount`. -/
theorem oddWeightSolCount_def {s : ℕ} {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) :
    oddWeightSolCount F =
      @Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
        (fun ε ↦ Odd (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ) := rfl

/-- Decidable-equality filter formula for `PaperLib.AddCommMonoid.oddWeightSolCount`. -/
theorem oddWeightSolCount_eq_card_filter {s : ℕ} {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, DecidableEq (G i)]
    (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) :
    oddWeightSolCount F =
      (Finset.univ.filter fun ε : Fin s → Bool ↦
        Odd (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0).card := by
  rw [oddWeightSolCount_def]
  exact congrArg Finset.card (Finset.filter_congr_decidable Finset.univ _ (Classical.decPred _))

/-- Inhomogeneous degree-$1$ polynomial $c_0 + \sum_{j=1}^s g_j x_j$ in $G[x_1, \dots, x_s]$. -/
@[expose] noncomputable def linearPoly {s : ℕ} {G : Type*} [AddCommMonoid G]
    (c₀ : G) (g : Fin s → G) : (Fin s →₀ ℕ) →₀ G := by
  classical
  exact Finsupp.single 0 c₀ + ∑ j : Fin s, Finsupp.single (Finsupp.single j 1) (g j)

/-- Definitional unfolding of `PaperLib.AddCommMonoid.linearPoly`. -/
theorem linearPoly_def {s : ℕ} {G : Type*} [AddCommMonoid G] (c₀ : G) (g : Fin s → G) :
    linearPoly c₀ g =
      Finsupp.single 0 c₀ + ∑ j : Fin s, Finsupp.single (Finsupp.single j 1) (g j) := rfl

/-- Every linear polynomial `linearPoly c₀ g` has total degree at most $1$. -/
theorem polyTotalDegree_linearPoly_le {s : ℕ} {G : Type*} [AddCommMonoid G]
    (c₀ : G) (g : Fin s → G) :
    polyTotalDegree (linearPoly c₀ g) ≤ 1 := by
  rw [linearPoly_def]
  refine (polyTotalDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [polyTotalDegree_le_iff]
    intro α hα
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    simp
  · refine polyTotalDegree_sum_le _ _ fun j _ ↦ ?_
    rw [polyTotalDegree_le_iff]
    intro α hα
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    simp

/-- Evaluation of `linearPoly c₀ g` at $x : \mathrm{Fin}\,s \to \mathbb{N}$ equals
$c_0 + \sum_j x_j \cdot g_j$. -/
@[simp]
theorem polyEval_linearPoly {s : ℕ} {G : Type*} [AddCommMonoid G]
    (c₀ : G) (g : Fin s → G) (x : Fin s → ℕ) :
    polyEval (linearPoly c₀ g) x = c₀ + ∑ j : Fin s, x j • g j := by
  rw [linearPoly_def, polyEval_add, polyEval_single, polyEval_finsetSum]
  simp only [Finsupp.support_zero, Finset.prod_empty, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyEval_single]
  classical
  simp

/-- Evaluation of `linearPoly c₀ g` on a Boolean vector sums $g_j$ over active coordinates. -/
theorem polyEval_linearPoly_boolVecToNat {s : ℕ} {G : Type*} [AddCommMonoid G]
    (c₀ : G) (g : Fin s → G) (ε : Fin s → Bool) :
    polyEval (linearPoly c₀ g) (boolVecToNat ε) =
      c₀ + ∑ j : Fin s with ε j = true, g j := by
  rw [polyEval_linearPoly]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases h : ε j <;> simp [h]

/-- Alternating-sum identity in $\mathbb{Z}/p\mathbb{Z}$: the signed solution difference
$A(\mathcal{F}) - B(\mathcal{F})$ equals
$\sum_{\mathcal{F}(\varepsilon) = 0} (-1)^{w(\varepsilon)}$. -/
theorem evenWeightSolCount_sub_oddWeightSolCount_eq_sum {p s : ℕ} {ι : Type*}
    {G : ι → Type*} [∀ i, AddCommMonoid (G i)] (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) :
    ((evenWeightSolCount F : ℤ) - (oddWeightSolCount F : ℤ) : ZMod p) =
      @Finset.sum (Fin s → Bool) (ZMod p) _
        (@Finset.filter (Fin s → Bool) (fun ε ↦ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
          (Classical.decPred _) Finset.univ)
        (fun ε ↦ (-1 : ZMod p) ^ boolWeight ε) := by
  classical
  let S : Finset (Fin s → Bool) :=
    @Finset.filter (Fin s → Bool) (fun ε ↦ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
      (Classical.decPred _) Finset.univ
  have heven : S.filter (fun ε ↦ Even (boolWeight ε)) =
      @Finset.filter (Fin s → Bool)
        (fun ε ↦ Even (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact and_comm
  have hodd : S.filter (fun ε ↦ ¬ Even (boolWeight ε)) =
      @Finset.filter (Fin s → Bool)
        (fun ε ↦ Odd (boolWeight ε) ∧ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Nat.not_even_iff_odd]
    exact and_comm
  have hsum :
      ∑ ε ∈ S, (-1 : ZMod p) ^ boolWeight ε =
        ∑ ε ∈ S.filter (fun ε ↦ Even (boolWeight ε)), (1 : ZMod p) +
          ∑ ε ∈ S.filter (fun ε ↦ ¬ Even (boolWeight ε)), (-1 : ZMod p) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun ε ↦ Even (boolWeight ε))]
    congr 1
    · refine Finset.sum_congr rfl fun ε hε ↦ ?_
      exact (Finset.mem_filter.mp hε).2.neg_one_pow
    · refine Finset.sum_congr rfl fun ε hε ↦ ?_
      exact (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hε).2).neg_one_pow
  change _ = ∑ ε ∈ S, (-1 : ZMod p) ^ boolWeight ε
  rw [hsum, Finset.sum_const, nsmul_one, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one,
    ← sub_eq_add_neg, heven, hodd, evenWeightSolCount_def, oddWeightSolCount_def]
  push_cast
  rfl

end PolyDefs

end AddCommMonoid

/-! ### 2. Combinatorial hypercube and group-algebra lemmas, and the Baker–Schmidt theorem -/

namespace AddCommGroup

open _root_.PaperLib.AddCommMonoid
open _root_.AddCommGroup

/-- **Step A (Alternating hypercube sum lemma)**: over any commutative ring $R$, for every subset
$U \subseteq \mathrm{Fin}\,s$ of cardinality $|U| < s$, the alternating sum of
$(-1)^{w(\varepsilon)}$ over all $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}^s$ with
$\varepsilon|_U \equiv \mathrm{true}$ vanishes. -/
private lemma sum_neg_one_pow_boolWeight_ite_forall_mem_eq_zero {R : Type*} [CommRing R]
    {s : ℕ} {U : Finset (Fin s)} (hU : U.card < s) :
    ∑ ε : Fin s → Bool, (-1 : R) ^ boolWeight ε * (if ∀ j ∈ U, ε j = true then 1 else 0) = 0 := by
  have hlt : U.card < (Finset.univ : Finset (Fin s)).card := by simpa using hU
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let g : Fin s → Bool → R := fun j b ↦
    if j ∈ U then (if b = true then (-1 : R) else 0) else (if b = true then (-1 : R) else 1)
  have hterm (ε : Fin s → Bool) :
      (-1 : R) ^ boolWeight ε * (if ∀ j ∈ U, ε j = true then 1 else 0) =
        ∏ j : Fin s, g j (ε j) := by
    by_cases hall : ∀ j ∈ U, ε j = true
    · rw [ite_eq_left hall, mul_one]
      have hprod : (∏ j : Fin s, g j (ε j)) = ∏ j : Fin s, if ε j = true then (-1 : R) else 1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ U
        · simp [g, hj, hall j hj]
        · simp [g, hj]
      rw [hprod, ← Finset.prod_filter, Finset.prod_const, ← boolWeight_def]
    · rw [ite_eq_right hall, mul_zero]
      push Not at hall
      obtain ⟨j₁, hj₁, hε₁⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
      simp [g, hj₁, hε₁]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [Fintype.sum_bool]
  simp [g, hj₀]

/-- **Step B ($0$–$1$ Vandermonde / subset-counting identity)**: for any finite index type $M$,
Boolean predicate $a : M \to \mathrm{Bool}$, and $r \in \mathbb{N}$, $\binom{|\{m \mid a_m\}|}{r}$
equals the number of $r$-element subsets $S \subseteq M$ on which $a$ is identically `true`. -/
private lemma choose_card_filter_bool_eq_sum_powersetCard {M : Type*} [Fintype M]
    (a : M → Bool) (r : ℕ) :
    ((Finset.univ.filter (fun m : M ↦ a m = true)).card).choose r =
      ∑ S ∈ (Finset.univ : Finset M).powersetCard r, if ∀ m ∈ S, a m = true then 1 else 0 := by
  classical
  let A : Finset M := Finset.univ.filter (fun m : M ↦ a m = true)
  have hiff (S : Finset M) : (∀ m ∈ S, a m = true) ↔ S ⊆ A := by
    simp [A, Finset.subset_iff]
  simp_rw [hiff]
  have hboole := Finset.sum_boole (R := ℕ) (· ⊆ A) ((Finset.univ : Finset M).powersetCard r)
  rw [Nat.cast_id] at hboole
  rw [hboole]
  have hflt : ((Finset.univ : Finset M).powersetCard r).filter (· ⊆ A) = A.powersetCard r := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hflt, Finset.card_powersetCard]

/-- Boolean monomial evaluation: for $\alpha : \mathrm{Fin}\,s \to_0 \mathbb{N}$ and
$\varepsilon : \mathrm{Fin}\,s \to \mathrm{Bool}$, the monomial value
$\prod_{j \in \mathrm{supp}(\alpha)} (\mathrm{boolVecToNat}\,\varepsilon\,j)^{\alpha_j}$ is $1$ if
$\varepsilon_j = \mathrm{true}$ for all $j \in \mathrm{supp}(\alpha)$, and $0$ otherwise. -/
private lemma prod_boolVecToNat_pow {s : ℕ} (α : Fin s →₀ ℕ) (ε : Fin s → Bool) :
    (∏ j ∈ α.support, boolVecToNat ε j ^ α j) =
      if ∀ j ∈ α.support, ε j = true then 1 else 0 := by
  by_cases hall : ∀ j ∈ α.support, ε j = true
  · rw [ite_eq_left hall]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [hall j hj]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j, hj, hε⟩ := hall
    refine Finset.prod_eq_zero hj ?_
    have hαj : α j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have h0 : boolVecToNat ε j = 0 := by simp [hε]
    rw [h0, zero_pow hαj]

/-- **Step C ($\mathbb{N}$-lift of polynomial evaluation in $\mathbb{Z}/p^e\mathbb{Z}$)**: every
polynomial $F : (\mathrm{Fin}\,s \to_0 \mathbb{N}) \to_0 \mathbb{Z}/p^e\mathbb{Z}$ of total degree
at most $d$ admits a finite index type $M$ and support family
$U : M \to \mathrm{Finset}\,(\mathrm{Fin}\,s)$ with $|U_m| \le d$ such that
$F(\varepsilon) = |\{m \in M \mid \forall j \in U_m,\, \varepsilon_j\}|$ in
$\mathbb{Z}/p^e\mathbb{Z}$ for every $\varepsilon : \mathrm{Fin}\,s \to \mathrm{Bool}$. -/
private lemma exists_nat_lift_polyEval_zmod {n s d : ℕ} [NeZero n]
    (F : (Fin s →₀ ℕ) →₀ ZMod n) (hdeg : polyTotalDegree F ≤ d) :
    ∃ (M : Type) (_ : Fintype M) (U : M → Finset (Fin s)),
      (∀ m : M, (U m).card ≤ d) ∧
      ∀ ε : Fin s → Bool,
        polyEval F (boolVecToNat ε) =
          (((Finset.univ.filter (fun m : M ↦ ∀ j ∈ U m, ε j = true)).card : ℕ) : ZMod n) := by
  let M := Σ α : F.support, Fin (F α.1).val
  let U : M → Finset (Fin s) := fun m ↦ m.1.1.support
  refine ⟨M, inferInstance, U, fun m ↦ ?_, fun ε ↦ ?_⟩
  · have hsum : (m.1.1.sum fun _ k ↦ k) ≤ d := (polyTotalDegree_le_iff.mp hdeg) m.1.1 m.1.2
    have hcard : m.1.1.support.card ≤ m.1.1.sum fun _ k ↦ k := by
      rw [Finset.card_eq_sum_ones, Finsupp.sum]
      exact Finset.sum_le_sum fun j hj ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    exact hcard.trans hsum
  · rw [polyEval_def, Finsupp.sum]
    have hcard :
        (Finset.univ.filter (fun m : M ↦ ∀ j ∈ U m, ε j = true)).card =
          ∑ α ∈ F.support, (if ∀ j ∈ α.support, ε j = true then 1 else 0) * (F α).val := by
      have hboole := Finset.sum_boole (R := ℕ) (fun m : M ↦ ∀ j ∈ U m, ε j = true) Finset.univ
      rw [Nat.cast_id] at hboole
      rw [← hboole, Fintype.sum_sigma, ← Finset.sum_attach F.support]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [U]
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [prod_boolVecToNat_pow, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]

private lemma prod_single_one_pi {ι A R : Type*} [AddCommMonoid A] [CommSemiring R]
    (s : Finset ι) (f : ι → A) :
    (∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : R)) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
      Finset.sum_insert ha]

private lemma one_sub_pow_eq_sum_range_of_pow_eq_zero {R : Type*} [CommRing R] {u : R}
    {M : ℕ} (hu : ∀ m : ℕ, M ≤ m → u ^ m = 0) (N : ℕ) :
    (1 - u) ^ N = ∑ r ∈ Finset.range M, ((-1 : R) ^ r * (N.choose r : R)) * u ^ r := by
  have hbin :
      (1 - u) ^ N = ∑ r ∈ Finset.range (N + 1), ((-1 : R) ^ r * (N.choose r : R)) * u ^ r := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  rw [hbin]
  rcases le_or_gt (N + 1) M with hle | hgt
  · refine Finset.sum_subset (Finset.range_mono hle) ?_
    intro r _ hrN
    have hlt : N < r := by rw [Finset.mem_range] at hrN; omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  · symm
    refine Finset.sum_subset (Finset.range_mono hgt.le) ?_
    intro r _ hrM
    have hleM : M ≤ r := by rw [Finset.mem_range] at hrM; omega
    rw [hu r hleM, mul_zero]

/-- **Step D (Baker–Schmidt alternating sum for prime-power cyclic products)**: for any prime $p$,
finite index type $\iota$, exponents $e : \iota \to \mathbb{N}$, degrees $d : \iota \to \mathbb{N}$,
and polynomials $F_i \in (\mathbb{Z}/p^{e_i}\mathbb{Z})[x_1, \dots, x_s]$ of total degree at most
$d_i$, if $\sum_{i \in \iota} d_i\,(p^{e_i} - 1) < s$, then
$\sum_{\forall i,\, F_i(\varepsilon) = 0} (-1)^{w(\varepsilon)} = 0$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem sum_neg_one_pow_boolWeight_filter_polyEval_zmod_eq_zero {p : ℕ} (hp : p.Prime)
    {ι : Type*} [Fintype ι] (e d : ι → ℕ) {s : ℕ}
    (F : ∀ i : ι, (Fin s →₀ ℕ) →₀ ZMod (p ^ e i))
    (hdeg : ∀ i : ι, polyTotalDegree (F i) ≤ d i)
    (hs : ∑ i : ι, d i * (p ^ e i - 1) < s) :
    (∑ ε ∈ Finset.univ.filter (fun ε : Fin s → Bool ↦
        ∀ i : ι, polyEval (F i) (boolVecToNat ε) = 0),
      (-1 : ZMod p) ^ boolWeight ε) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ∀ i : ι, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let A := ∀ i : ι, ZMod (p ^ e i)
  let R := AddMonoidAlgebra (ZMod p) A
  have : CharP R p := charP_of_injective_algebraMap AddMonoidAlgebra.single_right_injective p
  choose M hM_fin U hU_card hF_eval using fun i : ι ↦ exists_nat_lift_polyEval_zmod (F i) (hdeg i)
  let _ : ∀ i : ι, Fintype (M i) := hM_fin
  let N : (Fin s → Bool) → ι → ℕ :=
    fun ε i ↦ (Finset.univ.filter (fun m : M i ↦ ∀ j ∈ U i m, ε j = true)).card
  let u : ι → R := fun i ↦ 1 - AddMonoidAlgebra.single (Pi.single i 1) 1
  have hu_pow (i : ι) (m : ℕ) (hm : p ^ e i ≤ m) : u i ^ m = 0 := by
    have hpe : u i ^ p ^ e i = 0 := by
      rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
      have h0 : (p ^ e i) • (Pi.single i 1 : A) = 0 := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [nsmul_eq_mul]
        · simp [hki]
      rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
    rw [← Nat.add_sub_of_le hm, pow_add, hpe, zero_mul]
  have hsingle_ε (ε : Fin s → Bool) :
      AddMonoidAlgebra.single (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) (1 : ZMod p) =
        ∑ r ∈ Fintype.piFinset (fun i : ι ↦ Finset.range (p ^ e i)),
          (∏ i : ι, (-1 : ZMod p) ^ r i * ((N ε i).choose (r i) : ZMod p)) •
            ∏ i : ι, u i ^ r i := by
    have hlhs :
        AddMonoidAlgebra.single (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) (1 : ZMod p) =
          ∏ i : ι, (1 - u i) ^ N ε i := by
      have h1 (i : ι) : 1 - u i = AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p) :=
        sub_sub_cancel _ _
      have hpow (i : ι) : (1 - u i) ^ N ε i =
          AddMonoidAlgebra.single (N ε i • Pi.single i (1 : ZMod (p ^ e i))) (1 : ZMod p) := by
        rw [h1 i, AddMonoidAlgebra.single_pow, one_pow]
      simp_rw [hpow]
      rw [prod_single_one_pi]
      congr 1
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [hF_eval k ε, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      · intro i _ hik
        rw [Pi.smul_apply, Pi.single_eq_of_ne hik.symm, smul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hlhs]
    have hexp (i : ι) :
        (1 - u i) ^ N ε i =
          ∑ r ∈ Finset.range (p ^ e i),
            ((-1 : ZMod p) ^ r * ((N ε i).choose r : ZMod p)) • u i ^ r := by
      rw [one_sub_pow_eq_sum_range_of_pow_eq_zero (hu_pow i) (N ε i)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcast :
          ((-1 : R) ^ r * ((N ε i).choose r : R)) =
            algebraMap (ZMod p) R ((-1 : ZMod p) ^ r * ((N ε i).choose r : ZMod p)) := by
        simp
      rw [hcast, Algebra.smul_def]
    simp_rw [hexp]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.prod_smul]
  have hsum_R :
      (∑ ε : Fin s → Bool,
        (-1 : ZMod p) ^ boolWeight ε •
          AddMonoidAlgebra.single (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) (1 : ZMod p)) =
        0 := by
    simp_rw [hsingle_ε, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp_rw [← Finset.sum_smul]
    suffices hcoef :
        (∑ ε : Fin s → Bool,
          (-1 : ZMod p) ^ boolWeight ε *
            ∏ i : ι, (-1 : ZMod p) ^ r i * ((N ε i).choose (r i) : ZMod p)) = 0 by
      rw [hcoef, zero_smul]
    have hr_lt (i : ι) : r i < p ^ e i := Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i)
    have hprod_expand (ε : Fin s → Bool) :
        (∏ i : ι, (-1 : ZMod p) ^ r i * ((N ε i).choose (r i) : ZMod p)) =
          (∏ i : ι, (-1 : ZMod p) ^ r i) *
            ∑ S ∈ Fintype.piFinset (fun i : ι ↦ (Finset.univ : Finset (M i)).powersetCard (r i)),
              if ∀ j ∈ Finset.univ.biUnion (fun i : ι ↦ (S i).biUnion (U i)), ε j = true
              then (1 : ZMod p) else 0 := by
      rw [Finset.prod_mul_distrib]
      congr 1
      have hch (i : ι) :
          ((N ε i).choose (r i) : ZMod p) =
            ∑ T ∈ (Finset.univ : Finset (M i)).powersetCard (r i),
              if ∀ m ∈ T, ∀ j ∈ U i m, ε j = true then (1 : ZMod p) else 0 := by
        have hnat := choose_card_filter_bool_eq_sum_powersetCard
          (fun m : M i ↦ decide (∀ j ∈ U i m, ε j = true)) (r i)
        have hN_eq :
            (Finset.univ.filter (fun m : M i ↦ decide (∀ j ∈ U i m, ε j = true) = true)).card =
              N ε i := by dsimp only [N]; congr 2; ext m; simp
        rw [← hN_eq, hnat, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      simp_rw [hch]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hall : ∀ i : ι, ∀ m ∈ S i, ∀ j ∈ U i m, ε j = true
      · have hprod1 :
            (∏ i : ι, if ∀ m ∈ S i, ∀ j ∈ U i m, ε j = true then (1 : ZMod p) else 0) = 1 :=
          Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
        have hall_bi : ∀ j ∈ Finset.univ.biUnion (fun i : ι ↦ (S i).biUnion (U i)), ε j = true := by
          intro j hj
          rcases Finset.mem_biUnion.mp hj with ⟨i, _, hji⟩
          rcases Finset.mem_biUnion.mp hji with ⟨m, hm, hjm⟩
          exact hall i m hm j hjm
        rw [hprod1, ite_eq_left hall_bi]
      · push Not at hall
        rcases hall with ⟨i₀, m₀, hm₀, j₀, hj₀, hε₀⟩
        have hnot_i₀ : ¬ (∀ m ∈ S i₀, ∀ j ∈ U i₀ m, ε j = true) := by
          push Not; exact ⟨m₀, hm₀, j₀, hj₀, hε₀⟩
        have hnot_bi : ¬ (∀ j ∈ Finset.univ.biUnion (fun i : ι ↦ (S i).biUnion (U i)),
            ε j = true) := fun hall' ↦
          hε₀ (hall' j₀ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀,
            Finset.mem_biUnion.mpr ⟨m₀, hm₀, hj₀⟩⟩))
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot_i₀), ite_eq_right hnot_bi]
    simp_rw [hprod_expand, ← mul_assoc, mul_comm _ (∏ i : ι, (-1 : ZMod p) ^ r i), mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    let W : Finset (Fin s) := Finset.univ.biUnion (fun i : ι ↦ (S i).biUnion (U i))
    have hW_lt : W.card < s := by
      have h1 : W.card ≤ ∑ i : ι, ((S i).biUnion (U i)).card := Finset.card_biUnion_le
      have h2 : ∑ i : ι, ((S i).biUnion (U i)).card ≤ ∑ i : ι, d i * (p ^ e i - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hSi_card : (S i).card = r i :=
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS i)).2
        have hbi : ((S i).biUnion (U i)).card ≤ (S i).card * d i :=
          Finset.card_biUnion_le_card_mul (S i) (U i) (d i) fun m _ ↦ hU_card i m
        have hri_le : r i ≤ p ^ e i - 1 := by have := hr_lt i; omega
        calc ((S i).biUnion (U i)).card
            ≤ r i * d i := by simpa [hSi_card] using hbi
          _ = d i * r i := mul_comm _ _
          _ ≤ d i * (p ^ e i - 1) := Nat.mul_le_mul_left (d i) hri_le
      exact (h1.trans h2).trans_lt hs
    exact sum_neg_one_pow_boolWeight_ite_forall_mem_eq_zero hW_lt
  let evalZero : R →+ ZMod p :=
    { toFun := fun f ↦ f.coeff 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have h0 : ∑ ε : Fin s → Bool,
      evalZero ((-1 : ZMod p) ^ boolWeight ε •
        AddMonoidAlgebra.single (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) (1 : ZMod p)) =
      0 := by
    rw [← map_sum evalZero, hsum_R, map_zero]
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun ε _ ↦ ?_).trans h0
  have hrhs :
      evalZero ((-1 : ZMod p) ^ boolWeight ε •
        AddMonoidAlgebra.single (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) (1 : ZMod p)) =
      if (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) = 0
      then (-1 : ZMod p) ^ boolWeight ε else 0 := by
    change ((-1 : ZMod p) ^ boolWeight ε •
      Finsupp.single (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) (1 : ZMod p)) 0 = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, eq_comm]
  rw [hrhs]
  by_cases hall : ∀ i : ι, polyEval (F i) (boolVecToNat ε) = 0
  · have hfn : (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) = (0 : A) := funext hall
    rw [ite_eq_left hall, ite_eq_left hfn]
  · have hfn : (fun i : ι ↦ polyEval (F i) (boolVecToNat ε)) ≠ (0 : A) :=
      fun h ↦ hall (congrFun h)
    rw [ite_eq_right hall, ite_eq_right hfn]

private lemma exists_addEquiv_pi_zmod_prime_pow_of_isAddPGroup {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → ℕ),
      Nonempty (G ≃+ ∀ k : κ, ZMod (p ^ f k)) ∧
      davenportConstant G - 1 = ∑ k : κ, (p ^ f k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hcard⟩ := IsAddPGroup.iff_card.mp hG
  set dL := invariantFactors G
  have hprod : dL.prod = p ^ m := (prod_invariantFactors G).trans hcard
  have hdvd : ∀ k : Fin dL.length, ∃ u : ℕ, dL[k] = p ^ u := fun k ↦ by
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).mp (hprod ▸ List.dvd_prod (List.getElem_mem k.2))
    exact ⟨u, hu⟩
  choose f hf using hdvd
  obtain ⟨eG⟩ := nonempty_addEquiv_invariantFactors G
  have : ∀ k : Fin dL.length, NeZero (p ^ f k) := fun k ↦ ⟨pow_ne_zero (f k) hp.ne_zero⟩
  let eG' : G ≃+ ∀ k : Fin dL.length, ZMod (p ^ f k) :=
    eG.trans (AddEquiv.piCongrRight fun k ↦ (ZMod.ringEquivCongr (hf k)).toAddEquiv)
  refine ⟨Fin dL.length, inferInstance, f, ⟨eG'⟩, ?_⟩
  rw [davenportConstant_congr eG', davenportConstant_pi_zmod_prime_pow hp f]
  omega

/-- **Step E (Alternating-sum Baker–Schmidt theorem for finite abelian $p$-groups)**: if $p$ is
prime, $(G_i)_{i \in \iota}$ is a finite family of finite additive abelian $p$-groups,
$F_i \in G_i[x_1, \dots, x_s]$ has total degree at most $d_i$, and
$s \ge \sum_{i \in \iota} d_i\,(D(G_i) - 1) + 1$, then the alternating sum
$\sum_{\forall i,\, F_i(\varepsilon) = 0} (-1)^{w(\varepsilon)}$ vanishes in
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem sum_neg_one_pow_boolWeight_filter_polyEval_eq_zero {p : ℕ} (hp : p.Prime)
    {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)]
    (hG : ∀ i, IsAddPGroup p (G i)) {s : ℕ} (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) (d : ι → ℕ)
    (hdeg : ∀ i, polyTotalDegree (F i) ≤ d i)
    (hs : ∑ i : ι, d i * (davenportConstant (G i) - 1) + 1 ≤ s) :
    (@Finset.sum (Fin s → Bool) (ZMod p) _
      (@Finset.filter (Fin s → Bool) (fun ε ↦ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ)
      (fun ε ↦ (-1 : ZMod p) ^ boolWeight ε)) = 0 := by
  choose κ hκ_fin f heG hD_eq using fun i : ι ↦
    exists_addEquiv_pi_zmod_prime_pow_of_isAddPGroup hp (hG i)
  let _ : ∀ i : ι, Fintype (κ i) := hκ_fin
  let eG : ∀ i : ι, G i ≃+ ∀ k : κ i, ZMod (p ^ f i k) := fun i ↦ (heG i).some
  let I := Σ i : ι, κ i
  let eI : I → ℕ := fun x ↦ f x.1 x.2
  let dI : I → ℕ := fun x ↦ d x.1
  let φ : ∀ x : I, G x.1 →+ ZMod (p ^ eI x) :=
    fun x ↦ (Pi.evalAddMonoidHom (fun k : κ x.1 ↦ ZMod (p ^ f x.1 k)) x.2).comp
      (eG x.1).toAddMonoidHom
  let FI : ∀ x : I, (Fin s →₀ ℕ) →₀ ZMod (p ^ eI x) :=
    fun x ↦ Finsupp.mapRange (φ x) (φ x).map_zero (F x.1)
  have hdegI (x : I) : polyTotalDegree (FI x) ≤ dI x :=
    (polyTotalDegree_mapRange_le (φ x) (φ x).map_zero (F x.1)).trans (hdeg x.1)
  have hsI : ∑ x : I, dI x * (p ^ eI x - 1) < s := by
    have hsum :
        ∑ x : I, dI x * (p ^ eI x - 1) = ∑ i : ι, d i * (davenportConstant (G i) - 1) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [dI, eI]
      rw [← Finset.mul_sum, hD_eq i]
    omega
  have hvan := sum_neg_one_pow_boolWeight_filter_polyEval_zmod_eq_zero hp eI dI FI hdegI hsI
  have hFI_eval (x : I) (ε : Fin s → Bool) :
      polyEval (FI x) (boolVecToNat ε) = eG x.1 (polyEval (F x.1) (boolVecToNat ε)) x.2 :=
    polyEval_mapRange (φ x) (F x.1) (boolVecToNat ε)
  have hflt :
      (@Finset.filter (Fin s → Bool) (fun ε ↦ ∀ i, polyEval (F i) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun ε : Fin s → Bool ↦
        ∀ x : I, polyEval (FI x) (boolVecToNat ε) = 0) := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h x ↦ ?_, fun h i ↦ ?_⟩
    · rw [hFI_eval x ε, h x.1, map_zero, Pi.zero_apply]
    · apply (eG i).injective
      rw [map_zero]
      ext k
      exact (hFI_eval ⟨i, k⟩ ε).symm.trans (h ⟨i, k⟩)
  rw [hflt]
  exact hvan

/-- **Baker–Schmidt Theorem** (Baker–Schmidt 1980, Theorem 2): let $p$ be a prime,
$(G_i)_{i \in \iota}$ be a finite family of finite additive abelian $p$-groups, and
$\mathcal{F}_i \in G_i[x_1, \dots, x_s]$ have total degree at most $d_i$. If
$s \ge \sum_{i \in \iota} d_i\,(D(G_i) - 1) + 1$, then the counts of even-weight and odd-weight
Boolean solutions satisfy $A(\mathcal{F}) - B(\mathcal{F}) \equiv 0 \pmod{p}$. -/
theorem bakerSchmidt {p : ℕ} (hp : p.Prime) {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsAddPGroup p (G i))
    {s : ℕ} (F : ∀ i, (Fin s →₀ ℕ) →₀ G i) (d : ι → ℕ)
    (hdeg : ∀ i, polyTotalDegree (F i) ≤ d i)
    (hs : ∑ i : ι, d i * (davenportConstant (G i) - 1) + 1 ≤ s) :
    ((evenWeightSolCount F : ℤ) - (oddWeightSolCount F : ℤ)) ≡ 0 [ZMOD p] := by
  rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    evenWeightSolCount_sub_oddWeightSolCount_eq_sum (p := p) F]
  exact sum_neg_one_pow_boolWeight_filter_polyEval_eq_zero hp hG F d hdeg hs

/-! ### 3. Degree-$1$ linear-system specializations and sharpness counterexample -/

/-- **Degree-$1$ linear-system Baker–Schmidt specialization**: for a finite family
$(G_i)_{i \in \iota}$ of finite additive abelian $p$-groups, constants $c_i \in G_i$, and
coefficients $g_i : \mathrm{Fin}\,s \to G_i$, if $s \ge \sum_{i \in \iota} (D(G_i) - 1) + 1$,
then the even-weight and odd-weight solution counts of the inhomogeneous linear system
$c_i + \sum_{j=1}^s x_j g_{i,j} = 0$ ($\forall i \in \iota$, $x_j \in \{0, 1\}$) are congruent
modulo $p$. -/
theorem bakerSchmidt_linear {p : ℕ} (hp : p.Prime) {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsAddPGroup p (G i))
    {s : ℕ} (c₀ : ∀ i, G i) (g : ∀ i, Fin s → G i)
    (hs : ∑ i : ι, (davenportConstant (G i) - 1) + 1 ≤ s) :
    ((evenWeightSolCount (fun i ↦ linearPoly (c₀ i) (g i)) : ℤ) -
      (oddWeightSolCount (fun i ↦ linearPoly (c₀ i) (g i)) : ℤ)) ≡ 0 [ZMOD p] := by
  refine bakerSchmidt hp hG (fun i ↦ linearPoly (c₀ i) (g i)) (fun _ ↦ 1)
    (fun i ↦ polyTotalDegree_linearPoly_le (c₀ i) (g i)) ?_
  simpa using hs

/-- **Two-group linear Baker–Schmidt specialization**: for two finite additive abelian $p$-groups
$G_1, G_2$, constants $c_1 \in G_1$, $c_2 \in G_2$, and coefficients
$g_1 : \mathrm{Fin}\,s \to G_1$, $g_2 : \mathrm{Fin}\,s \to G_2$, if
$D(G_1) + D(G_2) - 1 \le s$, then the simultaneous $\{0, 1\}$-linear system
$c_1 + \sum_j x_j g_{1,j} = 0$, $c_2 + \sum_j x_j g_{2,j} = 0$ satisfies
$A - B \equiv 0 \pmod{p}$. -/
theorem bakerSchmidt_two_linear.{u, v} {p : ℕ} (hp : p.Prime)
    {G₁ : Type u} {G₂ : Type v} [AddCommGroup G₁] [Finite G₁] [AddCommGroup G₂] [Finite G₂]
    (hG₁ : IsAddPGroup p G₁) (hG₂ : IsAddPGroup p G₂)
    {s : ℕ} (c₁ : G₁) (c₂ : G₂) (g₁ : Fin s → G₁) (g₂ : Fin s → G₂)
    (hs : davenportConstant G₁ + davenportConstant G₂ - 1 ≤ s) :
    ((@Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
        (fun ε ↦ Even (boolWeight ε) ∧
          c₁ + ∑ j : Fin s with ε j = true, g₁ j = 0 ∧
          c₂ + ∑ j : Fin s with ε j = true, g₂ j = 0)
        (Classical.decPred _) Finset.univ) : ℤ) -
      (@Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
        (fun ε ↦ Odd (boolWeight ε) ∧
          c₁ + ∑ j : Fin s with ε j = true, g₁ j = 0 ∧
          c₂ + ∑ j : Fin s with ε j = true, g₂ j = 0)
        (Classical.decPred _) Finset.univ) : ℤ)) ≡ 0 [ZMOD p] := by
  let G : Bool → Type (max u v) := fun b ↦ if b then ULift.{v, u} G₁ else ULift.{u, v} G₂
  let instACG : ∀ b : Bool, AddCommGroup (G b) := fun b ↦ by
    cases b <;> dsimp [G] <;> infer_instance
  let instFin : ∀ b : Bool, Finite (G b) := fun b ↦ by
    cases b <;> dsimp [G] <;> infer_instance
  let e₁ : G₁ ≃+ ULift.{v, u} G₁ :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e₂ : G₂ ≃+ ULift.{u, v} G₂ :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hG : ∀ b : Bool, @IsAddPGroup p (G b) (instACG b).toAddGroup := fun
    | false => hG₂.of_equiv e₂
    | true => hG₁.of_equiv e₁
  let c₀ : ∀ b : Bool, G b := fun
    | false => ULift.up c₂
    | true => ULift.up c₁
  let g : ∀ b : Bool, Fin s → G b := fun
    | false, j => ULift.up (g₂ j)
    | true, j => ULift.up (g₁ j)
  have hsum : @Finset.sum Bool ℕ _ Finset.univ
      (fun b ↦ @davenportConstant (G b) (instACG b) - 1) + 1 ≤ s := by
    rw [Fintype.sum_bool]
    have hd₁ : @davenportConstant (G true) (instACG true) = davenportConstant G₁ :=
      (davenportConstant_congr e₁).symm
    have hd₂ : @davenportConstant (G false) (instACG false) = davenportConstant G₂ :=
      (davenportConstant_congr e₂).symm
    have h1 := one_le_davenportConstant G₁
    have h2 := one_le_davenportConstant G₂
    omega
  have hbs := @bakerSchmidt_linear p hp Bool _ G instACG instFin hG s c₀ g hsum
  have hiff (ε : Fin s → Bool) :
      (∀ b : Bool, @polyEval s (G b) (instACG b).toAddCommMonoid
        (@linearPoly s (G b) (instACG b).toAddCommMonoid (c₀ b) (g b)) (boolVecToNat ε) = 0) ↔
      (c₁ + ∑ j : Fin s with ε j = true, g₁ j = 0 ∧
        c₂ + ∑ j : Fin s with ε j = true, g₂ j = 0) := by
    rw [Bool.forall_bool, and_comm]
    refine and_congr ?_ ?_
    · rw [@polyEval_linearPoly_boolVecToNat s (G true) (instACG true).toAddCommMonoid]
      change e₁ c₁ + ∑ j : Fin s with ε j = true, e₁ (g₁ j) = 0 ↔ _
      rw [← map_sum, ← map_add, map_eq_zero_iff e₁ e₁.injective]
    · rw [@polyEval_linearPoly_boolVecToNat s (G false) (instACG false).toAddCommMonoid]
      change e₂ c₂ + ∑ j : Fin s with ε j = true, e₂ (g₂ j) = 0 ↔ _
      rw [← map_sum, ← map_add, map_eq_zero_iff e₂ e₂.injective]
  have hcard (P : (Fin s → Bool) → Prop) :
      @Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
        (fun ε ↦ P ε ∧ ∀ b : Bool, @polyEval s (G b) (instACG b).toAddCommMonoid
          (@linearPoly s (G b) (instACG b).toAddCommMonoid (c₀ b) (g b)) (boolVecToNat ε) = 0)
        (Classical.decPred _) Finset.univ) =
      @Finset.card (Fin s → Bool) (@Finset.filter (Fin s → Bool)
        (fun ε ↦ P ε ∧ c₁ + ∑ j : Fin s with ε j = true, g₁ j = 0 ∧
          c₂ + ∑ j : Fin s with ε j = true, g₂ j = 0)
        (Classical.decPred _) Finset.univ) := by
    congr 1; ext ε
    simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ hiff ε
  rw [@evenWeightSolCount_def s Bool G (fun b ↦ (instACG b).toAddCommMonoid),
    @oddWeightSolCount_def s Bool G (fun b ↦ (instACG b).toAddCommMonoid),
    hcard (fun ε ↦ Even (boolWeight ε)), hcard (fun ε ↦ Odd (boolWeight ε))] at hbs
  exact hbs

/-- Decidable-equality version of `PaperLib.AddCommGroup.bakerSchmidt_two_linear` stated directly
with `Finset.univ.filter`. -/
theorem bakerSchmidt_two_linear_of_decidableEq {p : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [AddCommGroup G₁] [Finite G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Finite G₂] [DecidableEq G₂]
    (hG₁ : IsAddPGroup p G₁) (hG₂ : IsAddPGroup p G₂)
    {s : ℕ} (c₁ : G₁) (c₂ : G₂) (g₁ : Fin s → G₁) (g₂ : Fin s → G₂)
    (hs : davenportConstant G₁ + davenportConstant G₂ - 1 ≤ s) :
    (((Finset.univ.filter fun ε : Fin s → Bool ↦
        Even (boolWeight ε) ∧
          c₁ + ∑ j : Fin s with ε j = true, g₁ j = 0 ∧
          c₂ + ∑ j : Fin s with ε j = true, g₂ j = 0).card : ℤ) -
      ((Finset.univ.filter fun ε : Fin s → Bool ↦
        Odd (boolWeight ε) ∧
          c₁ + ∑ j : Fin s with ε j = true, g₁ j = 0 ∧
          c₂ + ∑ j : Fin s with ε j = true, g₂ j = 0).card : ℤ)) ≡ 0 [ZMOD p] := by
  have hbs := bakerSchmidt_two_linear hp hG₁ hG₂ c₁ c₂ g₁ g₂ hs
  rwa [Finset.filter_congr_decidable Finset.univ _ (Classical.decPred _),
    Finset.filter_congr_decidable Finset.univ _ (Classical.decPred _)] at hbs

/-- **Positive non-cyclic $p$-group witness**: on the Klein four-group
$G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($p = 2$, $D(G) = 3$, non-cyclic),
for a degree-$2$ polynomial $\mathcal{F}(x_1, \dots, x_5) = (x_1 x_2 + x_3, x_4 x_5 + x_3)$ in
$s = 2 \cdot (3 - 1) + 1 = 5$ Boolean variables, all hypotheses of
`PaperLib.AddCommGroup.bakerSchmidt` hold jointly and
$A(\mathcal{F}) - B(\mathcal{F}) \equiv 0 \pmod{2}$. -/
theorem bakerSchmidt_witness_klein_four :
    let G := ZMod 2 × ZMod 2
    let m12 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let m3 : Fin 5 →₀ ℕ := Finsupp.single 2 1
    let m45 : Fin 5 →₀ ℕ := Finsupp.single 3 1 + Finsupp.single 4 1
    let F : Fin 1 → (Fin 5 →₀ ℕ) →₀ G := fun _ ↦
      Finsupp.single m12 (1, 0) + Finsupp.single m3 (1, 1) + Finsupp.single m45 (0, 1)
    Nat.Prime 2 ∧
      ¬ IsAddCyclic G ∧
      IsAddPGroup 2 G ∧
      polyTotalDegree (F 0) ≤ 2 ∧
      2 * (davenportConstant G - 1) + 1 ≤ 5 ∧
      ((evenWeightSolCount F : ℤ) - (oddWeightSolCount F : ℤ)) ≡ 0 [ZMOD 2] := by
  intro G m12 m3 m45 F
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hG : IsAddPGroup 2 G := IsAddPGroup.of_card (p := 2) (n := 2) (by simp [G])
  have hdeg : ∀ i : Fin 1, polyTotalDegree (F i) ≤ 2 := fun _ ↦ by
    dsimp only [F, m12, m3, m45]
    refine (polyTotalDegree_add_le _ _).trans (max_le ((polyTotalDegree_add_le _ _).trans
      (max_le ?_ ?_)) ?_) <;>
    · rw [polyTotalDegree_le_iff]; intro α hα
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
      try rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp
  have hs : ∑ _ : Fin 1, 2 * (davenportConstant G - 1) + 1 ≤ 5 := by simp [G]
  exact ⟨hp2, not_isAddCyclic_zmod_two_prod_zmod_two, hG, hdeg 0, by simp [G],
    bakerSchmidt hp2 (fun _ ↦ hG) F (fun _ ↦ 2) hdeg hs⟩

/-- **Sharpness counterexample at the threshold $s = d\,(D(G) - 1)$**: for $p = 3$,
$G = \mathbb{Z}/3\mathbb{Z}$ ($D(G) = 3$), $d = 1$, and $s = 1 \cdot (3 - 1) = 2$, the linear
polynomial $\mathcal{F}(x_1, x_2) = x_1 + x_2 \in (\mathbb{Z}/3\mathbb{Z})[x_1, x_2]$ satisfies all
group and degree hypotheses of `PaperLib.AddCommGroup.bakerSchmidt` except the strict variable
bound $s \ge 3$, and has $A(\mathcal{F}) = 1$ (namely $(0, 0)$) and $B(\mathcal{F}) = 0$, so
$A(\mathcal{F}) - B(\mathcal{F}) = 1 \not\equiv 0 \pmod{3}$. -/
theorem not_bakerSchmidt_at_threshold_zmod_three :
    let F : Fin 1 → (Fin 2 →₀ ℕ) →₀ ZMod 3 := fun _ ↦ linearPoly 0 (fun _ ↦ 1)
    Nat.Prime 3 ∧
      IsAddPGroup 3 (ZMod 3) ∧
      (∀ i : Fin 1, polyTotalDegree (F i) ≤ 1) ∧
      1 * (davenportConstant (ZMod 3) - 1) = 2 ∧
      ¬ (((evenWeightSolCount F : ℤ) - (oddWeightSolCount F : ℤ)) ≡ 0 [ZMOD 3]) := by
  intro F
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  refine ⟨hp3, IsAddPGroup.of_card (p := 3) (n := 1) (by simp),
    fun _ ↦ polyTotalDegree_linearPoly_le 0 _, by simp [davenportConstant_zmod], ?_⟩
  have hev : evenWeightSolCount F = 1 := by
    rw [evenWeightSolCount_eq_card_filter]
    refine Finset.card_eq_one.mpr ⟨fun _ ↦ false, Finset.ext fun ε ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.forall_fin_one, F, polyEval_linearPoly_boolVecToNat, zero_add]
    revert ε; decide
  have hod : oddWeightSolCount F = 0 := by
    rw [oddWeightSolCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_one, F,
      polyEval_linearPoly_boolVecToNat, zero_add]
    revert ε; decide
  rw [hev, hod]; decide

end AddCommGroup

end PaperLib

end
