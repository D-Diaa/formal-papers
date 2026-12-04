/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Defs

/-!
# Graphical Sierpiński Carpets in Arbitrary Dimension

Construction and standard weighted graph regularity of $d$-dimensional graphical Sierpiński carpets
$\mathrm{SC}_{d, k_0} \subseteq \mathbb{N}^d$ from an arbitrary initial ternary scale
$k_0 \in \mathbb{N}$, together with the standard scale-$1$ specialization
$\mathrm{SC}_d = \mathrm{SC}_{d, 1}$:

* Base-$3$ digit extraction $\tau_k(n) = \lfloor n / 3^k \rfloor \bmod 3$ (`ternaryDigit`),
  scale-$k$ central forbidden ternary sets (`carpetForbidden`), and the $3^{k_0}$-cube blowup
  characterization `mem_sierpinskiCarpetAt_iff_div_mem_zero` relating $\mathrm{SC}_{d, k_0}$ to the
  unit-cell carpet $\mathrm{SC}_{d, 0}$;
* General-scale vertex sets `SierpinskiCarpetAt d k₀` and `SierpinskiCarpet d`, inherited squared
  Euclidean lattice distances `carpetSqDistAt` and `carpetSqDist`, lazy nearest-neighbor
  conductances `carpetWeightAt` and `carpetWeight`, and origin vertices `carpetOriginAt` and
  `carpetOrigin`;
* Uniform two-sided vertex weight bounds $1 \le \mu_{\mathrm{SC}, d, k_0}(x) \le 2d + 1$
  (`vertexWeight_carpetWeightAt_bounds`, `vertexWeight_carpetWeight_bounds`) as well as weighted
  graph structure, uniform laziness, and controlled weights in all dimensions;
* Multi-scale ternary block connectedness and full `IsStandardWeightedGraph` regularity for every
  dimension $d \ge 2$ and initial scale $k_0 \in \mathbb{N}$
  (`isStandardWeightedGraph_carpetWeightAt`, `isStandardWeightedGraph_carpetWeight`);
* Sharpness of the dimension threshold $d \ge 2$: at $d = 1$, removing the scale-$k_0$ middle
  ternary interval $[3^{k_0}, 2 \cdot 3^{k_0} - 1]$ disconnects $0$ from $2 \cdot 3^{k_0}$
  (`not_connected_carpetWeightAt_one`, `not_isStandardWeightedGraph_carpetWeightAt_one`).

## Main declarations

* **Ternary digits & graphical carpet carriers**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.ternaryDigit`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetForbidden`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.SierpinskiCarpetAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.SierpinskiCarpet`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.mem_sierpinskiCarpetAt_iff_div_mem_zero`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetOriginAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetOrigin`.
* **Euclidean lattice distance & lazy carpet conductance**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetSqDistAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetSqDist`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetWeightAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.carpetWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_carpetWeightAt_bounds`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.vertexWeight_carpetWeight_bounds`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasBoundedRatio_vertexWeight_carpetWeightAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isWeightedGraph_carpetWeightAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isUniformlyLazy_carpetWeightAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasControlledWeights_carpetWeightAt`.
* **Standard weighted graph regularity & $d \ge 2$ sharpness**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_carpetWeightAt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isStandardWeightedGraph_carpetWeight`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_connected_carpetWeightAt_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isStandardWeightedGraph_carpetWeightAt_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_connected_carpetWeight_one`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_isStandardWeightedGraph_carpetWeight_one`.

## References

* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, London Math. Soc. Lecture Note Ser.
  438, Cambridge Univ. Press, 2017. `doi:10.1017/9781107415690`.
* M. T. Barlow and R. F. Bass, *Random walks on graphical Sierpinski carpets*, in Random Walks
  and Discrete Potential Theory (Cortona, 1997), Symposia Mathematica XXXIX, Cambridge Univ.
  Press, 1999, pp. 26–55. ISBN 978-0-521-77312-6.
* M. T. Barlow and R. F. Bass, *Brownian motion and harmonic analysis on Sierpinski carpets*,
  Canad. J. Math. 51(4) (1999), 673–744. `doi:10.4153/CJM-1999-031-4`.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., De Gruyter Studies in Mathematics 19, De Gruyter, 2010. `doi:10.1515/9783110218091`.
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Ternary Digits, Forbidden Subcubes, and General-Scale Carpet Carriers -/

section CarpetDefs

/-- The $k$-th base-$3$ digit of a natural number $n$:
$\tau_k(n) = \lfloor n / 3^k \rfloor \bmod 3$. -/
def ternaryDigit (n k : ℕ) : ℕ := (n / 3 ^ k) % 3

lemma ternaryDigit_def (n k : ℕ) : ternaryDigit n k = (n / 3 ^ k) % 3 := by rfl

@[simp, grind =]
lemma ternaryDigit_zero (k : ℕ) : ternaryDigit 0 k = 0 := by
  simp [ternaryDigit_def]

/-- Every base-$3$ digit lies strictly below $3$. -/
theorem ternaryDigit_lt_three (n k : ℕ) : ternaryDigit n k < 3 :=
  Nat.mod_lt _ (by norm_num)

/-- When $n < 3^k$, the $k$-th base-$3$ digit of $n$ vanishes. -/
theorem ternaryDigit_eq_zero_of_lt {n k : ℕ} (h : n < 3 ^ k) : ternaryDigit n k = 0 := by
  rw [ternaryDigit_def, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- Forbidden scale-$k$ central ternary set in $\mathbb{N}^d$: points whose $k$-th base-$3$ digit
is $1$ in every coordinate simultaneously. -/
def carpetForbidden (d k : ℕ) : Set (Fin d → ℕ) :=
  {x : Fin d → ℕ | ∀ i : Fin d, ternaryDigit (x i) k = 1}

lemma carpetForbidden_def (d k : ℕ) :
    carpetForbidden d k = {x : Fin d → ℕ | ∀ i : Fin d, ternaryDigit (x i) k = 1} := by rfl

@[grind =]
lemma mem_carpetForbidden_iff (d k : ℕ) (x : Fin d → ℕ) :
    x ∈ carpetForbidden d k ↔ ∀ i : Fin d, ternaryDigit (x i) k = 1 := Iff.rfl

/-- Vertex set $\mathrm{SC}_{d, k_0}$ of the $d$-dimensional graphical Sierpiński carpet from
initial ternary scale $k_0 \in \mathbb{N}$: points in $\mathbb{N}^d$ avoiding central ternary
subcubes at all scales $k \ge k_0$. -/
abbrev SierpinskiCarpetAt (d k₀ : ℕ) : Type :=
  {x : Fin d → ℕ // ∀ k : ℕ, k₀ ≤ k → x ∉ carpetForbidden d k}

/-- Vertex set $\mathrm{SC}_d = \mathrm{SC}_{d, 1}$ of the standard $d$-dimensional graphical
Sierpiński carpet avoiding central ternary subcubes at all scales $k \ge 1$. -/
abbrev SierpinskiCarpet (d : ℕ) : Type := SierpinskiCarpetAt d 1

/-- Scale-$k_0$ blowup characterization: $x \in \mathbb{N}^d$ avoids forbidden central cubes at all
scales $k \ge k_0$ if and only if the quotient tuple $i \mapsto \lfloor x_i / 3^{k_0} \rfloor$
belongs to the unit-cell carpet $\mathrm{SC}_{d, 0}$. -/
theorem mem_sierpinskiCarpetAt_iff_div_mem_zero (d k₀ : ℕ) (x : Fin d → ℕ) :
    (∀ k : ℕ, k₀ ≤ k → x ∉ carpetForbidden d k) ↔
      ∀ m : ℕ, 0 ≤ m → (fun i ↦ x i / 3 ^ k₀) ∉ carpetForbidden d m := by
  have hshift : ∀ (n m : ℕ), ternaryDigit (n / 3 ^ k₀) m = ternaryDigit n (k₀ + m) := fun n m ↦ by
    rw [ternaryDigit_def, ternaryDigit_def, Nat.div_div_eq_div_mul, ← pow_add]
  refine ⟨fun hx m _ hforb ↦ hx (k₀ + m) (Nat.le_add_right k₀ m) fun i ↦ ?_,
    fun hq k hk hforb ↦ hq (k - k₀) (Nat.zero_le _) fun i ↦ ?_⟩
  · rw [← hshift]; exact hforb i
  · rw [hshift, Nat.add_sub_of_le hk]; exact hforb i

/-- Squared Euclidean distance on `SierpinskiCarpetAt d k₀` inherited from $\mathbb{Z}^d$. -/
def carpetSqDistAt (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) : ℕ :=
  ∑ i : Fin d, ((x.1 i : ℤ) - (y.1 i : ℤ)).natAbs ^ 2

lemma carpetSqDistAt_def (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) :
    carpetSqDistAt d k₀ x y = ∑ i : Fin d, ((x.1 i : ℤ) - (y.1 i : ℤ)).natAbs ^ 2 := by rfl

/-- Symmetry of squared Euclidean distance on `SierpinskiCarpetAt d k₀`. -/
theorem carpetSqDistAt_comm (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) :
    carpetSqDistAt d k₀ x y = carpetSqDistAt d k₀ y x :=
  Finset.sum_congr rfl fun i _ ↦ by rw [← neg_sub (y.1 i : ℤ) (x.1 i : ℤ), Int.natAbs_neg]

/-- Squared Euclidean distance from any vertex of `SierpinskiCarpetAt d k₀` to itself is $0$. -/
@[simp, grind =]
theorem carpetSqDistAt_self (d k₀ : ℕ) (x : SierpinskiCarpetAt d k₀) :
    carpetSqDistAt d k₀ x x = 0 := by
  simp [carpetSqDistAt_def]

/-- Squared Euclidean distance on `SierpinskiCarpet d` inherited from $\mathbb{Z}^d$. -/
abbrev carpetSqDist (d : ℕ) (x y : SierpinskiCarpet d) : ℕ := carpetSqDistAt d 1 x y

lemma carpetSqDist_def (d : ℕ) (x y : SierpinskiCarpet d) :
    carpetSqDist d x y = ∑ i : Fin d, ((x.1 i : ℤ) - (y.1 i : ℤ)).natAbs ^ 2 := by rfl

/-- Symmetry of squared Euclidean distance on `SierpinskiCarpet d`. -/
theorem carpetSqDist_comm (d : ℕ) (x y : SierpinskiCarpet d) :
    carpetSqDist d x y = carpetSqDist d y x :=
  carpetSqDistAt_comm d 1 x y

/-- Squared Euclidean distance from any vertex of `SierpinskiCarpet d` to itself is $0$. -/
theorem carpetSqDist_self (d : ℕ) (x : SierpinskiCarpet d) : carpetSqDist d x x = 0 :=
  carpetSqDistAt_self d 1 x

/-- Restricted lazy nearest-neighbor conductance $\mu_{\mathrm{SC}, d, k_0}$ on
`SierpinskiCarpetAt d k₀`: $\mu(x, y) = 1$ if $\|x - y\|_2^2 \le 1$, and $0$ otherwise. -/
noncomputable def carpetWeightAt (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) : ℝ :=
  if carpetSqDistAt d k₀ x y ≤ 1 then 1 else 0

lemma carpetWeightAt_def (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) :
    carpetWeightAt d k₀ x y = if carpetSqDistAt d k₀ x y ≤ 1 then 1 else 0 := by rfl

/-- Self-loop conductance $\mu_{\mathrm{SC}, d, k_0}(x, x) = 1$ on `SierpinskiCarpetAt d k₀`. -/
@[simp, grind =]
theorem carpetWeightAt_self (d k₀ : ℕ) (x : SierpinskiCarpetAt d k₀) :
    carpetWeightAt d k₀ x x = 1 := by
  simp [carpetWeightAt_def]

/-- Symmetry of the edge conductance $\mu_{\mathrm{SC}, d, k_0}(x, y) =
\mu_{\mathrm{SC}, d, k_0}(y, x)$. -/
theorem carpetWeightAt_symm (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) :
    carpetWeightAt d k₀ x y = carpetWeightAt d k₀ y x := by
  simp [carpetWeightAt_def, carpetSqDistAt_comm]

/-- Restricted lazy nearest-neighbor conductance $\mu_{\mathrm{SC}, d} = \mu_{\mathrm{SC}, d, 1}$
on `SierpinskiCarpet d`. -/
noncomputable abbrev carpetWeight (d : ℕ) (x y : SierpinskiCarpet d) : ℝ :=
  carpetWeightAt d 1 x y

lemma carpetWeight_def (d : ℕ) (x y : SierpinskiCarpet d) :
    carpetWeight d x y = if carpetSqDist d x y ≤ 1 then 1 else 0 := by rfl

/-- Self-loop conductance $\mu_{\mathrm{SC}, d}(x, x) = 1$ on `SierpinskiCarpet d`. -/
theorem carpetWeight_self (d : ℕ) (x : SierpinskiCarpet d) : carpetWeight d x x = 1 :=
  carpetWeightAt_self d 1 x

/-- Symmetry of the edge conductance $\mu_{\mathrm{SC}, d}(x, y) = \mu_{\mathrm{SC}, d}(y, x)$ on
`SierpinskiCarpet d`. -/
theorem carpetWeight_symm (d : ℕ) (x y : SierpinskiCarpet d) :
    carpetWeight d x y = carpetWeight d y x :=
  carpetWeightAt_symm d 1 x y

/-- The origin $0 \in \mathrm{SC}_{d, k_0}$ belongs to the graphical Sierpiński carpet for every
$d \ge 1$ and $k_0 \in \mathbb{N}$. -/
def carpetOriginAt (d k₀ : ℕ) (hd : 1 ≤ d) : SierpinskiCarpetAt d k₀ :=
  ⟨0, fun k _ hforb ↦ by have h0 := hforb ⟨0, by omega⟩; simp at h0⟩

lemma carpetOriginAt_def (d k₀ : ℕ) (hd : 1 ≤ d) :
    carpetOriginAt d k₀ hd =
      ⟨0, fun k _ hforb ↦ by have h0 := hforb ⟨0, by omega⟩; simp at h0⟩ := by rfl

@[simp, grind =]
lemma carpetOriginAt_coe (d k₀ : ℕ) (hd : 1 ≤ d) :
    (carpetOriginAt d k₀ hd : Fin d → ℕ) = 0 := by rfl

/-- The origin $0 \in \mathrm{SC}_d$ belongs to the standard graphical Sierpiński carpet for every
$d \ge 1$. -/
abbrev carpetOrigin (d : ℕ) (hd : 1 ≤ d) : SierpinskiCarpet d := carpetOriginAt d 1 hd

end CarpetDefs

/-! ### Section 2: Lattice Neighborhood Bounds and Weighted Graph Regularity -/

section VertexWeightBounds

private def latticeUnitNbhd (d : ℕ) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  insert x ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
    {Function.update x i (x i + 1), Function.update x i (x i - 1)})

private lemma mem_latticeUnitNbhd_iff (d : ℕ) (x y : Fin d → ℤ) :
    y ∈ latticeUnitNbhd d x ↔ ∑ i : Fin d, (x i - y i).natAbs ^ 2 ≤ 1 := by
  simp only [latticeUnitNbhd, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨i₀, rfl | rfl⟩)
    · simp
    · rw [← Finset.add_sum_erase (s := Finset.univ)
        (f := fun j ↦ (x j - Function.update x i₀ (x i₀ + 1) j).natAbs ^ 2) (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀,
          (x j - Function.update x i₀ (x i₀ + 1) j).natAbs ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; simp
      rw [hrest, add_zero, Function.update_self]; simp
    · rw [← Finset.add_sum_erase (s := Finset.univ)
        (f := fun j ↦ (x j - Function.update x i₀ (x i₀ - 1) j).natAbs ^ 2) (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀,
          (x j - Function.update x i₀ (x i₀ - 1) j).natAbs ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; simp
      rw [hrest, add_zero, Function.update_self]; simp
  · intro hle
    by_cases h0 : ∀ i : Fin d, x i = y i
    · exact Or.inl (funext fun i ↦ (h0 i).symm)
    · push Not at h0
      obtain ⟨i₀, hi₀⟩ := h0
      have hpos : 1 ≤ (x i₀ - y i₀).natAbs :=
        Nat.pos_of_ne_zero fun h ↦ hi₀ (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h))
      have hsplit : (x i₀ - y i₀).natAbs ^ 2 +
          ∑ j ∈ Finset.univ.erase i₀, (x j - y j).natAbs ^ 2 =
          ∑ j : Fin d, (x j - y j).natAbs ^ 2 :=
        Finset.add_sum_erase Finset.univ (fun j ↦ (x j - y j).natAbs ^ 2) (Finset.mem_univ i₀)
      have hterm_ge1 : 1 ≤ (x i₀ - y i₀).natAbs ^ 2 := by nlinarith
      have hother0 : ∀ j : Fin d, j ≠ i₀ → y j = x j := fun j hj ↦ by
        have hle0 := Finset.single_le_sum (f := fun k ↦ (x k - y k).natAbs ^ 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hsq0 : (x j - y j).natAbs ^ 2 = 0 := by omega
        exact (sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by nlinarith [hsq0]))).symm
      have hle1 : (x i₀ - y i₀).natAbs ^ 2 ≤ 1 := by omega
      have hi₀_eq1 : (x i₀ - y i₀).natAbs = 1 := by nlinarith
      refine Or.inr ⟨i₀, ?_⟩
      by_cases hp : y i₀ = x i₀ + 1
      · refine Or.inl (funext fun j ↦ ?_)
        by_cases hj : j = i₀
        · subst hj; simpa using hp
        · rw [Function.update_of_ne hj, hother0 j hj]
      · refine Or.inr (funext fun j ↦ ?_)
        by_cases hj : j = i₀
        · subst hj; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hj, hother0 j hj]

private lemma card_latticeUnitNbhd (d : ℕ) (x : Fin d → ℤ) :
    (latticeUnitNbhd d x).card = 2 * d + 1 := by
  have hx_not : x ∉ (Finset.univ : Finset (Fin d)).biUnion fun i ↦
      {Function.update x i (x i + 1), Function.update x i (x i - 1)} := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_exists, not_or]
    intro i; constructor <;> intro h <;> have h1 := congrFun h i <;>
      rw [Function.update_self] at h1 <;> omega
  rw [latticeUnitNbhd, Finset.card_insert_of_notMem hx_not, Finset.card_biUnion]
  · have hpair : ∀ i : Fin d, ({Function.update x i (x i + 1),
        Function.update x i (x i - 1)} : Finset (Fin d → ℤ)).card = 2 := fun i ↦
      Finset.card_pair fun h ↦ by
        have h1 := congrFun h i; simp only [Function.update_self] at h1; omega
    simp [hpair, mul_comm]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun y hyi hyj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyi hyj
    have h1 : y i ≠ x i := by rcases hyi with rfl | rfl <;> simp
    have h2 : y i = x i := by rcases hyj with rfl | rfl <;> simp [Function.update_of_ne hij]
    exact h1 h2

private noncomputable def carpetUnitNbhdAt (d k₀ : ℕ) (x : SierpinskiCarpetAt d k₀) :
    Finset (SierpinskiCarpetAt d k₀) := by
  classical
  let emb : SierpinskiCarpetAt d k₀ → (Fin d → ℤ) := fun y i ↦ (y.1 i : ℤ)
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext <| funext fun i ↦ Int.ofNat.inj (congrFun hab i)
  exact (latticeUnitNbhd d (emb x)).preimage emb hemb_inj.injOn

private lemma mem_carpetUnitNbhdAt_iff (d k₀ : ℕ) (x y : SierpinskiCarpetAt d k₀) :
    y ∈ carpetUnitNbhdAt d k₀ x ↔ carpetSqDistAt d k₀ x y ≤ 1 := by
  classical
  dsimp only [carpetUnitNbhdAt]
  exact Finset.mem_preimage.trans (mem_latticeUnitNbhd_iff d _ _)

private lemma card_carpetUnitNbhdAt_le (d k₀ : ℕ) (x : SierpinskiCarpetAt d k₀) :
    (carpetUnitNbhdAt d k₀ x).card ≤ 2 * d + 1 := by
  let emb : SierpinskiCarpetAt d k₀ → (Fin d → ℤ) := fun y i ↦ (y.1 i : ℤ)
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext <| funext fun i ↦ Int.ofNat.inj (congrFun hab i)
  have hmaps : Set.MapsTo emb (carpetUnitNbhdAt d k₀ x) (latticeUnitNbhd d (emb x)) :=
    fun y hy ↦ (mem_latticeUnitNbhd_iff d (emb x) (emb y)).mpr
      ((mem_carpetUnitNbhdAt_iff d k₀ x y).mp hy)
  exact (Finset.card_le_card_of_injOn emb hmaps hemb_inj.injOn).trans_eq
    (card_latticeUnitNbhd d (emb x))

/-- Every vertex $x \in \mathrm{SC}_{d, k_0}$ has vertex weight bounded uniformly by
$1 \le \mu_{\mathrm{SC}, d, k_0}(x) \le 2 d + 1$. -/
theorem vertexWeight_carpetWeightAt_bounds (d k₀ : ℕ) (x : SierpinskiCarpetAt d k₀) :
    1 ≤ vertexWeight (carpetWeightAt d k₀) x ∧
      vertexWeight (carpetWeightAt d k₀) x ≤ 2 * (d : ℝ) + 1 := by
  let F := carpetUnitNbhdAt d k₀ x
  have hsum_eq : vertexWeight (carpetWeightAt d k₀) x = (F.card : ℝ) := by
    rw [vertexWeight_def, tsum_eq_sum (s := F)]
    · have h1 : ∀ y ∈ F, carpetWeightAt d k₀ x y = 1 := fun y hy ↦ by
        rw [carpetWeightAt_def, ite_eq_left_iff]
        exact fun hnot ↦ absurd ((mem_carpetUnitNbhdAt_iff d k₀ x y).mp hy) hnot
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro y hy; rw [carpetWeightAt_def, ite_eq_right_iff]
      exact fun hle ↦ absurd ((mem_carpetUnitNbhdAt_iff d k₀ x y).mpr hle) hy
  have hxF : x ∈ F := (mem_carpetUnitNbhdAt_iff d k₀ x x).mpr (by simp)
  rw [hsum_eq]
  exact ⟨by exact_mod_cast Finset.card_pos.mpr ⟨x, hxF⟩,
    by exact_mod_cast card_carpetUnitNbhdAt_le d k₀ x⟩

/-- Every vertex $x \in \mathrm{SC}_d$ has vertex weight bounded uniformly by
$1 \le \mu_{\mathrm{SC}, d}(x) \le 2 d + 1$. -/
theorem vertexWeight_carpetWeight_bounds (d : ℕ) (x : SierpinskiCarpet d) :
    1 ≤ vertexWeight (carpetWeight d) x ∧
      vertexWeight (carpetWeight d) x ≤ 2 * (d : ℝ) + 1 :=
  vertexWeight_carpetWeightAt_bounds d 1 x

/-- The vertex weight function on $\mathrm{SC}_{d, k_0}$ has uniformly bounded positive ratio. -/
theorem hasBoundedRatio_vertexWeight_carpetWeightAt (d k₀ : ℕ) :
    HasBoundedRatio (vertexWeight (carpetWeightAt d k₀)) :=
  (hasBoundedRatio_iff _).mpr
    ⟨1, 2 * (d : ℝ) + 1, zero_lt_one, by positivity, vertexWeight_carpetWeightAt_bounds d k₀⟩

/-- For every dimension $d \in \mathbb{N}$ and initial scale $k_0 \in \mathbb{N}$,
$(\mathrm{SC}_{d, k_0}, \mu_{\mathrm{SC}, d, k_0})$ is a weighted graph. -/
theorem isWeightedGraph_carpetWeightAt (d k₀ : ℕ) :
    IsWeightedGraph (carpetWeightAt d k₀) := by
  rw [isWeightedGraph_iff]
  refine ⟨fun _ _ ↦ by rw [carpetWeightAt_def]; split_ifs <;> norm_num,
    carpetWeightAt_symm d k₀, fun x ↦ ?_,
    fun x ↦ lt_of_lt_of_le zero_lt_one (vertexWeight_carpetWeightAt_bounds d k₀ x).1⟩
  refine summable_of_hasFiniteSupport <| (carpetUnitNbhdAt d k₀ x).finite_toSet.subset fun y hy ↦ ?_
  rw [Finset.mem_coe, mem_carpetUnitNbhdAt_iff]
  by_contra hnot
  exact hy (by rw [carpetWeightAt_def, ite_eq_right_iff]; exact fun h ↦ absurd h hnot)

/-- For every dimension $d \in \mathbb{N}$ and initial scale $k_0 \in \mathbb{N}$,
$\mu_{\mathrm{SC}, d, k_0}$ is uniformly lazy with parameter $(2 d + 1)^{-1}$. -/
theorem isUniformlyLazy_carpetWeightAt (d k₀ : ℕ) :
    IsUniformlyLazy (carpetWeightAt d k₀) :=
  (isUniformlyLazy_iff _).mpr ⟨1 / (2 * (d : ℝ) + 1), by positivity, fun x ↦ by
    rw [markovKernel_def, carpetWeightAt_self]
    exact one_div_le_one_div_of_le
      (lt_of_lt_of_le zero_lt_one (vertexWeight_carpetWeightAt_bounds d k₀ x).1)
      (vertexWeight_carpetWeightAt_bounds d k₀ x).2⟩

/-- For every dimension $d \in \mathbb{N}$ and initial scale $k_0 \in \mathbb{N}$,
$\mu_{\mathrm{SC}, d, k_0}$ has controlled weights. -/
theorem hasControlledWeights_carpetWeightAt (d k₀ : ℕ) :
    HasControlledWeights (carpetWeightAt d k₀) := by
  rw [hasControlledWeights_iff]
  refine ⟨2 * (d : ℝ) + 2, by linarith [Nat.cast_nonneg (α := ℝ) d], fun x y hxy ↦ ?_⟩
  rw [graphAdj_adj_iff] at hxy
  have hpos : 0 < carpetWeightAt d k₀ x y := hxy.2.1
  have h1 : carpetWeightAt d k₀ x y = 1 := by
    rw [carpetWeightAt_def] at hpos ⊢; split_ifs at hpos ⊢ <;> [rfl; linarith]
  rw [markovKernel_def, h1]
  exact one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (vertexWeight_carpetWeightAt_bounds d k₀ x).1)
    (by linarith [(vertexWeight_carpetWeightAt_bounds d k₀ x).2])

end VertexWeightBounds

/-! ### Section 3: Multi-Scale Ternary Block Connectedness for $d \ge 2$ -/

section Connectedness

private lemma mem_carpetAt_of_exists_zero {d : ℕ} (k₀ : ℕ) {x : Fin d → ℕ}
    (hz : ∃ j : Fin d, x j = 0) :
    ∀ k : ℕ, k₀ ≤ k → x ∉ carpetForbidden d k := fun _ _ hforb ↦ by
  obtain ⟨j, hj⟩ := hz; have h1 := hforb j; simp [hj] at h1

private lemma ternaryDigit_add_mul_three_pow {a b N k : ℕ} (hb : b < 3 ^ N) :
    (k < N → ternaryDigit (a * 3 ^ N + b) k = ternaryDigit b k) ∧
    (k = N → ternaryDigit (a * 3 ^ N + b) k = a % 3) ∧
    (N < k → ternaryDigit (a * 3 ^ N + b) k = ternaryDigit a (k - N)) := by
  have h3p : ∀ n : ℕ, 0 < 3 ^ n := fun n ↦ Nat.pow_pos (by norm_num)
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hdiv : 3 ^ N = 3 ^ (N - k) * 3 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.le]
    rcases dvd_pow_self 3 (by omega : N - k ≠ 0) with ⟨m, hm⟩
    have hq : (a * 3 ^ N + b) / 3 ^ k = a * (3 * m) + b / 3 ^ k := by
      rw [hdiv, hm, ← mul_assoc, mul_comm (a * (3 * m)) (3 ^ k), Nat.mul_add_div (h3p k)]
    rw [ternaryDigit_def, hq, ternaryDigit_def, show a * (3 * m) = 3 * (a * m) by ring,
      Nat.mul_add_mod]
  · subst hk
    rw [ternaryDigit_def, mul_comm a (3 ^ k), Nat.mul_add_div (h3p k), Nat.div_eq_of_lt hb,
      add_zero]
  · have hdiv : 3 ^ k = 3 ^ N * 3 ^ (k - N) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    rw [ternaryDigit_def, hdiv, ← Nat.div_div_eq_div_mul, mul_comm a (3 ^ N),
      Nat.mul_add_div (h3p N), Nat.div_eq_of_lt hb, add_zero, ternaryDigit_def]

private lemma carpetAt_shift_mem {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ) (c : Fin d → ℕ)
    (hc : ∀ i, c i < 3) (hne1 : ∃ j, c j ≠ 1) (u : SierpinskiCarpetAt d k₀)
    (hu : ∀ i, u.1 i < 3 ^ N) :
    ∀ k, k₀ ≤ k → (fun i ↦ c i * 3 ^ N + u.1 i) ∉ carpetForbidden d k := by
  intro k hk hforb
  by_cases hkN : k < N
  · exact u.2 k hk fun i ↦ by
      rw [← (ternaryDigit_add_mul_three_pow (a := c i) (b := u.1 i) (hu i)).1 hkN]; exact hforb i
  · by_cases hkeq : k = N
    · obtain ⟨j, hj⟩ := hne1
      have h1 := (ternaryDigit_add_mul_three_pow (a := c j) (b := u.1 j) (hu j)).2.1 hkeq
      have h2 := hforb j; rw [h1, Nat.mod_eq_of_lt (hc j)] at h2; exact hj h2
    · have h1 := (ternaryDigit_add_mul_three_pow (a := c ⟨0, by omega⟩)
        (b := u.1 ⟨0, by omega⟩) (hu ⟨0, by omega⟩)).2.2 (by omega : N < k)
      have h2 := hforb ⟨0, by omega⟩
      have h3p : 3 ≤ 3 ^ (k - N) :=
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (k - N) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h1, ternaryDigit_eq_zero_of_lt (lt_of_lt_of_le (hc _) h3p)] at h2
      omega

private lemma carpetAt_walk_lift {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ) (c : Fin d → ℕ)
    (hc : ∀ i, c i < 3) (hne1 : ∃ j, c j ≠ 1) {u v : SierpinskiCarpetAt d k₀}
    (hu : ∀ i, u.1 i < 3 ^ N) (hv : ∀ i, v.1 i < 3 ^ N)
    (p : (graphAdj (carpetWeightAt d k₀)).Walk u v)
    (hp : ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ N) :
    ∃ q : (graphAdj (carpetWeightAt d k₀)).Walk
      ⟨fun i ↦ c i * 3 ^ N + u.1 i, carpetAt_shift_mem hd k₀ N c hc hne1 u hu⟩
      ⟨fun i ↦ c i * 3 ^ N + v.1 i, carpetAt_shift_mem hd k₀ N c hc hne1 v hv⟩,
      ∀ w ∈ q.support, ∀ i, w.1 i < 3 ^ (N + 1) := by
  induction p with
  | @nil a =>
    refine ⟨SimpleGraph.Walk.nil, fun w hw i ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    have hweq : w.1 i = c i * 3 ^ N + a.1 i := congrFun (congrArg Subtype.val hw) i
    have hci : c i ≤ 2 := by have := hc i; omega
    have hai := hu i; rw [hweq, pow_succ']
    nlinarith [Nat.pow_pos (show 0 < 3 by norm_num : 0 < 3) (n := N)]
  | @cons a b z hab p' ihp =>
    have ha := hp a (SimpleGraph.Walk.start_mem_support _)
    have hb := hp b (by simp)
    obtain ⟨q', hq'⟩ := ihp hb hv fun w hw ↦ hp w (by simp [hw])
    let a' : SierpinskiCarpetAt d k₀ :=
      ⟨fun i ↦ c i * 3 ^ N + a.1 i, carpetAt_shift_mem hd k₀ N c hc hne1 a ha⟩
    let b' : SierpinskiCarpetAt d k₀ :=
      ⟨fun i ↦ c i * 3 ^ N + b.1 i, carpetAt_shift_mem hd k₀ N c hc hne1 b hb⟩
    rw [graphAdj_adj_iff] at hab
    have hadj' : (graphAdj (carpetWeightAt d k₀)).Adj a' b' := by
      rw [graphAdj_adj_iff]
      refine ⟨fun heq ↦ hab.1 (Subtype.ext <| funext fun i ↦ ?_), ?_⟩
      · have h1 : a'.1 i = b'.1 i := congrFun (congrArg Subtype.val heq) i
        dsimp only [a', b'] at h1; omega
      · have hdist : carpetSqDistAt d k₀ a' b' = carpetSqDistAt d k₀ a b :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [a', b']
            rw [show ((c i * 3 ^ N + a.1 i : ℕ) : ℤ) - ((c i * 3 ^ N + b.1 i : ℕ) : ℤ) =
              (a.1 i : ℤ) - (b.1 i : ℤ) by push_cast; ring]
        have hw1 : carpetWeightAt d k₀ a' b' = carpetWeightAt d k₀ a b := by
          rw [carpetWeightAt_def, carpetWeightAt_def, hdist]
        rw [carpetWeightAt_symm d k₀ b' a', hw1]; exact ⟨hab.2.1, hab.2.1⟩
    refine ⟨SimpleGraph.Walk.cons hadj' q', fun w hw i ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with hw0 | hq
    · have hweq : w.1 i = c i * 3 ^ N + a.1 i := congrFun (congrArg Subtype.val hw0) i
      have hci : c i ≤ 2 := by have := hc i; omega
      have hai := ha i; rw [hweq, pow_succ']
      nlinarith [Nat.pow_pos (show 0 < 3 by norm_num : 0 < 3) (n := N)]
    · exact hq' w hq i

private lemma carpetAt_walk_lt_base {d : ℕ} (hd : 2 ≤ d) (k₀ : ℕ)
    (x : SierpinskiCarpetAt d k₀) (hx : ∀ i, x.1 i < 3 ^ k₀) :
    ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk x (carpetOriginAt d k₀ (by omega)),
      ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ k₀ := by
  let o : SierpinskiCarpetAt d k₀ := carpetOriginAt d k₀ (by omega)
  suffices ∀ (m : ℕ) (u : SierpinskiCarpetAt d k₀), (∀ i, u.1 i < 3 ^ k₀) →
      (∑ i : Fin d, u.1 i) = m →
      ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk u o,
        ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ k₀ from
    this _ x hx rfl
  intro m; induction m with
  | zero =>
    intro u hu hsum
    have huo : u = o := Subtype.ext <| funext fun i ↦ by
      have hle := Finset.single_le_sum (f := fun j ↦ u.1 j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have ho0 : o.1 i = 0 := by simp [o]
      omega
    subst huo
    exact ⟨SimpleGraph.Walk.nil, fun w hw ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; exact hu⟩
  | succ m ih =>
    intro u hu hsum
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, 0 < u.1 i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin d, u.1 i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    let u'val : Fin d → ℕ := Function.update u.1 i₀ (u.1 i₀ - 1)
    have hu'_lt : ∀ i, u'val i < 3 ^ k₀ := fun i ↦ by
      dsimp only [u'val]; by_cases hi : i = i₀
      · subst hi; rw [Function.update_self]; have := hu i; omega
      · rw [Function.update_of_ne hi]; exact hu i
    have hu'_mem : ∀ k, k₀ ≤ k → u'val ∉ carpetForbidden d k := fun k hk hforb ↦ by
      have h1 := hforb ⟨0, by omega⟩
      have hpow : 3 ^ k₀ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [ternaryDigit_eq_zero_of_lt (lt_of_lt_of_le (hu'_lt _) hpow)] at h1
      omega
    let u' : SierpinskiCarpetAt d k₀ := ⟨u'val, hu'_mem⟩
    have hsum' : ∑ i : Fin d, u'.1 i = m := by
      have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦ u.1 j) (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦ u'.1 j) (Finset.mem_univ i₀)
      have hrest : ∑ j ∈ Finset.univ.erase i₀, u'.1 j = ∑ j ∈ Finset.univ.erase i₀, u.1 j :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [u', u'val]; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hi0' : u'.1 i₀ = u.1 i₀ - 1 := by dsimp only [u', u'val]; simp
      omega
    have hadj : (graphAdj (carpetWeightAt d k₀)).Adj u u' := by
      rw [graphAdj_adj_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have h1 : u.1 i₀ = u'.1 i₀ := congrFun (congrArg Subtype.val h) i₀
        dsimp only [u', u'val] at h1; rw [Function.update_self] at h1; omega
      · have hsq : carpetSqDistAt d k₀ u u' = 1 := by
          rw [carpetSqDistAt_def, ← Finset.add_sum_erase (s := Finset.univ)
            (f := fun j ↦ ((u.1 j : ℤ) - (u'.1 j : ℤ)).natAbs ^ 2) (Finset.mem_univ i₀)]
          have hrest0 : ∑ j ∈ Finset.univ.erase i₀,
              ((u.1 j : ℤ) - (u'.1 j : ℤ)).natAbs ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
            dsimp only [u', u'val]; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; simp
          rw [hrest0, add_zero]; dsimp only [u', u'val]; rw [Function.update_self]
          rw [show (u.1 i₀ : ℤ) - ((u.1 i₀ - 1 : ℕ) : ℤ) = 1 by omega]; norm_num
        have hw1 : carpetWeightAt d k₀ u u' = 1 := by rw [carpetWeightAt_def, hsq]; simp
        rw [hw1, carpetWeightAt_symm, hw1]; exact ⟨zero_lt_one, zero_lt_one⟩
    obtain ⟨p, hp⟩ := ih u' hu'_lt hsum'
    refine ⟨SimpleGraph.Walk.cons hadj p, fun w hw ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwp; exacts [hu, hp w hwp]

private lemma carpetAt_corner_mem {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ) (c : Fin d → ℕ)
    (hc : ∀ i, c i < 3) (hne1 : ∃ j, c j ≠ 1) :
    ∀ k, k₀ ≤ k → (fun i ↦ c i * 3 ^ N) ∉ carpetForbidden d k := by
  let o : SierpinskiCarpetAt d k₀ := carpetOriginAt d k₀ (by omega)
  simpa [o] using carpetAt_shift_mem hd k₀ N c hc hne1 o fun i ↦ by
    simp only [o, carpetOriginAt_coe, Pi.zero_apply]; positivity

private lemma carpetAt_corner_step {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ)
    (ih : ∀ x : SierpinskiCarpetAt d k₀, (∀ i, x.1 i < 3 ^ N) →
      ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk x (carpetOriginAt d k₀ (by omega)),
        ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ N)
    (c : Fin d → ℕ) (hc : ∀ i, c i < 3) (hne1 : ∃ j, c j ≠ 1)
    (i₀ : Fin d) (hci₀ : 0 < c i₀)
    (hne1' : ∃ j, Function.update c i₀ (c i₀ - 1) j ≠ 1) :
    ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk
      ⟨fun i ↦ c i * 3 ^ N, carpetAt_corner_mem hd k₀ N c hc hne1⟩
      ⟨fun i ↦ Function.update c i₀ (c i₀ - 1) i * 3 ^ N,
        carpetAt_corner_mem hd k₀ N _ (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; rw [Function.update_self]; have := hc i; omega
          · rw [Function.update_of_ne hi]; exact hc i) hne1'⟩,
      ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ (N + 1) := by
  let o : SierpinskiCarpetAt d k₀ := carpetOriginAt d k₀ (by omega)
  let c' : Fin d → ℕ := Function.update c i₀ (c i₀ - 1)
  have hc' : ∀ i, c' i < 3 := fun i ↦ by
    dsimp only [c']; by_cases hi : i = i₀
    · subst hi; rw [Function.update_self]; have := hc i; omega
    · rw [Function.update_of_ne hi]; exact hc i
  let rval : Fin d → ℕ := fun i ↦ if i = i₀ then 3 ^ N - 1 else 0
  have hr_lt : ∀ i, rval i < 3 ^ N := fun i ↦ by
    dsimp only [rval]; split_ifs <;> [exact Nat.sub_lt (by positivity) zero_lt_one; positivity]
  have hr_mem : ∀ k, k₀ ≤ k → rval ∉ carpetForbidden d k := by
    obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin d) = i₀
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have hval := congrArg Fin.val (h.trans h0.symm); simp at hval⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    exact mem_carpetAt_of_exists_zero k₀ ⟨j, by dsimp only [rval]; simp [hj]⟩
  let r : SierpinskiCarpetAt d k₀ := ⟨rval, hr_mem⟩
  let mid : SierpinskiCarpetAt d k₀ :=
    ⟨fun i ↦ c' i * 3 ^ N + r.1 i, carpetAt_shift_mem hd k₀ N c' hc' hne1' r hr_lt⟩
  have h3p : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by norm_num)
  have hmul : (c i₀ - 1) * 3 ^ N + 3 ^ N = c i₀ * 3 ^ N := by
    linarith [show (c i₀ - 1 + 1) * 3 ^ N = c i₀ * 3 ^ N by rw [Nat.sub_add_cancel hci₀]]
  let p₀ : SierpinskiCarpetAt d k₀ := ⟨fun i ↦ c i * 3 ^ N, carpetAt_corner_mem hd k₀ N c hc hne1⟩
  have hadj_mid : (graphAdj (carpetWeightAt d k₀)).Adj p₀ mid := by
    rw [graphAdj_adj_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 : c i₀ * 3 ^ N = mid.1 i₀ := congrFun (congrArg Subtype.val h) i₀
      dsimp only [mid, c', r, rval] at h1
      rw [Function.update_self, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h1; omega
    · have hsq : carpetSqDistAt d k₀ p₀ mid = 1 := by
        rw [carpetSqDistAt_def, ← Finset.add_sum_erase (s := Finset.univ) (f := fun j ↦
          ((p₀.1 j : ℤ) - (mid.1 j : ℤ)).natAbs ^ 2) (Finset.mem_univ i₀)]
        have hrest0 : ∑ j ∈ Finset.univ.erase i₀, ((p₀.1 j : ℤ) - (mid.1 j : ℤ)).natAbs ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            dsimp only [p₀, mid, c', r, rval]
            rw [Function.update_of_ne hne, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp
        rw [hrest0, add_zero]; dsimp only [p₀, mid, c', r, rval]
        rw [Function.update_self, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
        rw [show ((c i₀ * 3 ^ N : ℕ) : ℤ) - (((c i₀ - 1) * 3 ^ N + (3 ^ N - 1) : ℕ) : ℤ) = 1
          by omega]; norm_num
      have hw1 : carpetWeightAt d k₀ p₀ mid = 1 := by
        rw [carpetWeightAt_def, ite_eq_left_iff]; exact fun hnot ↦ absurd hsq.le hnot
      rw [hw1, carpetWeightAt_symm, hw1]; exact ⟨zero_lt_one, zero_lt_one⟩
  obtain ⟨pr, hpr⟩ := ih r hr_lt
  have ho_lt : ∀ i, o.1 i < 3 ^ N := fun i ↦ by
    simp only [o, carpetOriginAt_coe, Pi.zero_apply]; positivity
  obtain ⟨q, hq⟩ := carpetAt_walk_lift hd k₀ N c' hc' hne1' hr_lt ho_lt pr hpr
  have hdest_eq : (⟨fun i ↦ c' i * 3 ^ N + o.1 i,
      carpetAt_shift_mem hd k₀ N c' hc' hne1' o ho_lt⟩ : SierpinskiCarpetAt d k₀) =
      ⟨fun i ↦ c' i * 3 ^ N, carpetAt_corner_mem hd k₀ N c' hc' hne1'⟩ :=
    Subtype.ext <| funext fun i ↦ by simp [o]
  refine ⟨SimpleGraph.Walk.cons hadj_mid (hdest_eq ▸ q), fun w hw i ↦ ?_⟩
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
  rcases hw with hw0 | hqw
  · have hweq : w.1 i = c i * 3 ^ N := congrFun (congrArg Subtype.val hw0) i
    have hci : c i ≤ 2 := by have := hc i; omega
    rw [hweq, pow_succ']; nlinarith [Nat.pow_pos (show 0 < 3 by norm_num : 0 < 3) (n := N)]
  · exact (by rintro u₁ _ rfl q₀ hq₀; exact hq₀ :
      ∀ (u₁ u₂ : SierpinskiCarpetAt d k₀) (heq : u₁ = u₂)
        (q₀ : (graphAdj (carpetWeightAt d k₀)).Walk mid u₁),
        (∀ w ∈ q₀.support, ∀ i, w.1 i < 3 ^ (N + 1)) →
        ∀ w ∈ (heq ▸ q₀).support, ∀ i, w.1 i < 3 ^ (N + 1)) _ _ hdest_eq q hq w hqw i

private lemma carpetAt_walk_nil_of_eq {d k₀ N : ℕ} {a b : SierpinskiCarpetAt d k₀} (hab : a = b)
    (ha : ∀ i, a.1 i < 3 ^ (N + 1)) :
    ∃ q : (graphAdj (carpetWeightAt d k₀)).Walk a b,
      ∀ w ∈ q.support, ∀ i, w.1 i < 3 ^ (N + 1) := by
  subst hab
  exact ⟨SimpleGraph.Walk.nil, fun w hw i ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; exact ha i⟩

private lemma carpetAt_walk_cast {d k₀ N : ℕ} {u₁ u₂ v₁ v₂ : SierpinskiCarpetAt d k₀}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (q : (graphAdj (carpetWeightAt d k₀)).Walk u₁ v₁)
    (hq : ∀ w ∈ q.support, ∀ i, w.1 i < 3 ^ (N + 1)) :
    ∃ q' : (graphAdj (carpetWeightAt d k₀)).Walk u₂ v₂,
      ∀ w ∈ q'.support, ∀ i, w.1 i < 3 ^ (N + 1) := by subst hu hv; exact ⟨q, hq⟩

private lemma carpetAt_corner_zero_others {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ)
    (ih : ∀ x : SierpinskiCarpetAt d k₀, (∀ i, x.1 i < 3 ^ N) →
      ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk x (carpetOriginAt d k₀ (by omega)),
        ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ N)
    (j₀ : Fin d) (m : ℕ) (c₁ : Fin d → ℕ) (hc₁ : ∀ i, c₁ i < 3)
    (hj₁ : c₁ j₀ ≠ 1) (hsum : ∑ j ∈ Finset.univ.erase j₀, c₁ j = m) :
    ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk
      ⟨fun i ↦ c₁ i * 3 ^ N, carpetAt_corner_mem hd k₀ N c₁ hc₁ ⟨j₀, hj₁⟩⟩
      ⟨fun i ↦ (if i = j₀ then c₁ j₀ else 0) * 3 ^ N,
        carpetAt_corner_mem hd k₀ N (fun i ↦ if i = j₀ then c₁ j₀ else 0)
          (fun i ↦ by have := hc₁ j₀; split_ifs <;> omega) ⟨j₀, by simp [hj₁]⟩⟩,
      ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ (N + 1) := by
  induction m generalizing c₁ with
  | zero =>
    have heq_c : c₁ = fun i ↦ if i = j₀ then c₁ j₀ else 0 := funext fun i ↦ by
      by_cases hi : i = j₀
      · subst hi; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        have := Finset.single_le_sum (f := fun j ↦ c₁ j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩); omega
    refine carpetAt_walk_nil_of_eq (Subtype.ext <| funext fun i ↦
      congrArg (· * 3 ^ N) (congrFun heq_c i)) fun i ↦ ?_
    have hci : c₁ i ≤ 2 := by have := hc₁ i; omega
    dsimp only; rw [pow_succ']
    nlinarith [Nat.pow_pos (show 0 < 3 by norm_num : 0 < 3) (n := N)]
  | succ m ihm =>
    obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i ∈ Finset.univ.erase j₀, 0 < c₁ i := by
      by_contra hall; push Not at hall
      have h0 := Finset.sum_eq_zero fun j hj ↦ show c₁ j = 0 by have := hall j hj; omega
      omega
    have hi₀_ne : i₀ ≠ j₀ := (Finset.mem_erase.mp hi₀_mem).1
    let c₂ : Fin d → ℕ := Function.update c₁ i₀ (c₁ i₀ - 1)
    have hc₂ : ∀ i, c₂ i < 3 := fun i ↦ by
      dsimp only [c₂]; by_cases hi : i = i₀
      · subst hi; rw [Function.update_self]; have := hc₁ i; omega
      · rw [Function.update_of_ne hi]; exact hc₁ i
    have hj₂ : c₂ j₀ ≠ 1 := by dsimp only [c₂]; rw [Function.update_of_ne hi₀_ne.symm]; exact hj₁
    have hsum₂ : ∑ j ∈ Finset.univ.erase j₀, c₂ j = m := by
      have h1 := Finset.add_sum_erase (s := Finset.univ.erase j₀) (f := fun j ↦ c₁ j) hi₀_mem
      have h2 := Finset.add_sum_erase (s := Finset.univ.erase j₀) (f := fun j ↦ c₂ j) hi₀_mem
      have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase i₀, c₂ j =
          ∑ j ∈ (Finset.univ.erase j₀).erase i₀, c₁ j := Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [c₂]; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hi0' : c₂ i₀ = c₁ i₀ - 1 := by dsimp only [c₂]; simp
      omega
    obtain ⟨p₁, hp₁⟩ := carpetAt_corner_step hd k₀ N ih c₁ hc₁ ⟨j₀, hj₁⟩ i₀ hi₀_pos ⟨j₀, hj₂⟩
    obtain ⟨p₂, hp₂⟩ := ihm c₂ hc₂ hj₂ hsum₂
    obtain ⟨p₂', hp₂'⟩ := carpetAt_walk_cast rfl
      (v₂ := ⟨fun i ↦ (if i = j₀ then c₁ j₀ else 0) * 3 ^ N,
        carpetAt_corner_mem hd k₀ N (fun i ↦ if i = j₀ then c₁ j₀ else 0)
          (fun i ↦ by have := hc₁ j₀; split_ifs <;> omega) ⟨j₀, by simp [hj₁]⟩⟩)
      (Subtype.ext <| funext fun i ↦ by dsimp only [c₂]; rw [Function.update_of_ne hi₀_ne.symm])
      p₂ hp₂
    refine ⟨p₁.append p₂', fun w hw i ↦ ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw
    exact hw.elim (fun h1 ↦ hp₁ w h1 i) (fun h2 ↦ hp₂' w h2 i)

private lemma carpetAt_corner_to_origin {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ)
    (ih : ∀ x : SierpinskiCarpetAt d k₀, (∀ i, x.1 i < 3 ^ N) →
      ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk x (carpetOriginAt d k₀ (by omega)),
        ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ N)
    (c : Fin d → ℕ) (hc : ∀ i, c i < 3) (hne1 : ∃ j, c j ≠ 1) :
    ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk
      ⟨fun i ↦ c i * 3 ^ N, carpetAt_corner_mem hd k₀ N c hc hne1⟩
      (carpetOriginAt d k₀ (by omega)),
      ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ (N + 1) := by
  let o : SierpinskiCarpetAt d k₀ := carpetOriginAt d k₀ (by omega)
  rcases hne1 with ⟨j₀, hj₀⟩
  obtain ⟨j₁, hj₁_ne⟩ : ∃ j₁ : Fin d, j₁ ≠ j₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin d) = j₀
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have hval := congrArg Fin.val (h.trans h0.symm); simp at hval⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hzero_j₀ : ∀ (m : ℕ) (hm : m < 3),
      ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk
        ⟨fun i ↦ (if i = j₀ then m else 0) * 3 ^ N,
          carpetAt_corner_mem hd k₀ N (fun i ↦ if i = j₀ then m else 0)
            (fun i ↦ by split_ifs <;> omega) ⟨j₁, by simp [hj₁_ne]⟩⟩ o,
        ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ (N + 1) := by
    intro m; induction m with
    | zero =>
      intro _
      refine carpetAt_walk_nil_of_eq (Subtype.ext <| funext fun i ↦ by simp [o])
        fun i ↦ by simp only [ite_self, zero_mul]; positivity
    | succ m ihm =>
      intro hm
      let c_m1 : Fin d → ℕ := fun i ↦ if i = j₀ then m + 1 else 0
      have hc_m1 : ∀ i, c_m1 i < 3 := fun i ↦ by dsimp [c_m1]; split_ifs <;> omega
      have hupd_eq : Function.update c_m1 j₀ (c_m1 j₀ - 1) =
          fun i ↦ if i = j₀ then m else 0 := funext fun i ↦ by
        dsimp only [c_m1]; by_cases hi : i = j₀ <;> simp [hi]
      obtain ⟨p₁, hp₁⟩ := carpetAt_corner_step hd k₀ N ih c_m1 hc_m1 ⟨j₁, by simp [c_m1, hj₁_ne]⟩
        j₀ (by simp [c_m1]) ⟨j₁, by rw [hupd_eq]; simp [hj₁_ne]⟩
      obtain ⟨p₂, hp₂⟩ := ihm (by omega)
      obtain ⟨p₁', hp₁'⟩ := carpetAt_walk_cast rfl
        (v₂ := ⟨fun i ↦ (if i = j₀ then m else 0) * 3 ^ N,
          carpetAt_corner_mem hd k₀ N (fun i ↦ if i = j₀ then m else 0)
            (fun i ↦ by split_ifs <;> omega) ⟨j₁, by simp [hj₁_ne]⟩⟩)
        (Subtype.ext <| funext fun i ↦ congrArg (· * 3 ^ N) (congrFun hupd_eq i)) p₁ hp₁
      refine ⟨p₁'.append p₂, fun w hw i ↦ ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      exact hw.elim (fun h1 ↦ hp₁' w h1 i) (fun h2 ↦ hp₂ w h2 i)
  obtain ⟨p₁, hp₁⟩ := carpetAt_corner_zero_others hd k₀ N ih j₀ _ c hc hj₀ rfl
  obtain ⟨p₂, hp₂⟩ := hzero_j₀ (c j₀) (hc j₀)
  refine ⟨p₁.append p₂, fun w hw i ↦ ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hw
  exact hw.elim (fun h1 ↦ hp₁ w h1 i) (fun h2 ↦ hp₂ w h2 i)

private lemma carpetAt_walk_lt {d : ℕ} (hd : 2 ≤ d) (k₀ N : ℕ) (hNk : k₀ ≤ N)
    (x : SierpinskiCarpetAt d k₀) (hx : ∀ i, x.1 i < 3 ^ N) :
    ∃ p : (graphAdj (carpetWeightAt d k₀)).Walk x (carpetOriginAt d k₀ (by omega)),
      ∀ w ∈ p.support, ∀ i, w.1 i < 3 ^ N := by
  induction N, hNk using Nat.le_induction generalizing x with
  | base => exact carpetAt_walk_lt_base hd k₀ x hx
  | succ N hNk ih =>
    let o : SierpinskiCarpetAt d k₀ := carpetOriginAt d k₀ (by omega)
    let c : Fin d → ℕ := fun i ↦ x.1 i / 3 ^ N
    let rval : Fin d → ℕ := fun i ↦ x.1 i % 3 ^ N
    have hc : ∀ i, c i < 3 := fun i ↦ by
      dsimp only [c]; rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact hx i
    have hr_lt : ∀ i, rval i < 3 ^ N := fun i ↦ Nat.mod_lt _ (by positivity)
    have hdecomp : ∀ i, x.1 i = c i * 3 ^ N + rval i := fun i ↦ by
      dsimp only [c, rval]
      linarith [Nat.div_add_mod (x.1 i) (3 ^ N), mul_comm (3 ^ N) (x.1 i / 3 ^ N)]
    have hne1 : ∃ j, c j ≠ 1 := by
      by_contra hall; push Not at hall
      exact x.2 N hNk fun i ↦ by
        rw [hdecomp i, (ternaryDigit_add_mul_three_pow (hr_lt i)).2.1 rfl, Nat.mod_eq_of_lt (hc i)]
        exact hall i
    have hr_mem : ∀ k, k₀ ≤ k → rval ∉ carpetForbidden d k := fun k hk hforb ↦ by
      by_cases hkN : k < N
      · exact x.2 k hk fun i ↦ by
          rw [hdecomp i, (ternaryDigit_add_mul_three_pow (hr_lt i)).1 hkN]; exact hforb i
      · have h1 := hforb ⟨0, by omega⟩
        rw [ternaryDigit_eq_zero_of_lt (lt_of_lt_of_le (hr_lt _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h1
        omega
    obtain ⟨pr, hpr⟩ := ih ⟨rval, hr_mem⟩ hr_lt
    have ho_lt : ∀ i, o.1 i < 3 ^ N := fun i ↦ by
      simp only [o, carpetOriginAt_coe, Pi.zero_apply]; positivity
    obtain ⟨q₁, hq₁⟩ := carpetAt_walk_lift hd k₀ N c hc hne1 hr_lt ho_lt pr hpr
    obtain ⟨q₂, hq₂⟩ := carpetAt_corner_to_origin hd k₀ N ih c hc hne1
    obtain ⟨q₁f, hq₁f⟩ := carpetAt_walk_cast (u₂ := x)
      (v₂ := ⟨fun i ↦ c i * 3 ^ N, carpetAt_corner_mem hd k₀ N c hc hne1⟩)
      (Subtype.ext <| funext fun i ↦ (hdecomp i).symm)
      (Subtype.ext <| funext fun i ↦ by simp [o]) q₁ hq₁
    refine ⟨q₁f.append q₂, fun w hw i ↦ ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw
    exact hw.elim (fun h1 ↦ hq₁f w h1 i) (fun h2 ↦ hq₂ w h2 i)

/-- For every integer $d \ge 2$ and initial scale $k_0 \in \mathbb{N}$, the graphical Sierpiński
carpet $(\mathrm{SC}_{d, k_0}, \mu_{\mathrm{SC}, d, k_0})$ is a standard weighted graph. -/
theorem isStandardWeightedGraph_carpetWeightAt {d : ℕ} (hd : 2 ≤ d) (k₀ : ℕ) :
    IsStandardWeightedGraph (carpetWeightAt d k₀) := by
  rw [isStandardWeightedGraph_iff]
  have hconn : (graphAdj (carpetWeightAt d k₀)).Connected := by
    let o : SierpinskiCarpetAt d k₀ := carpetOriginAt d k₀ (by omega)
    have : Nonempty (SierpinskiCarpetAt d k₀) := ⟨o⟩
    have hreach_o : ∀ x : SierpinskiCarpetAt d k₀,
        (graphAdj (carpetWeightAt d k₀)).Reachable x o := fun x ↦ by
      let M : ℕ := max k₀ ((Finset.univ : Finset (Fin d)).sup (fun i ↦ x.1 i) + 1)
      have hlt : ∀ i, x.1 i < 3 ^ M := fun i ↦ lt_of_lt_of_le
        (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ x.1 j)
          (Finset.mem_univ i))) (le_max_right k₀ _))
        (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) M))
      obtain ⟨p, _⟩ := carpetAt_walk_lt hd k₀ M (le_max_left _ _) x hlt
      exact ⟨p⟩
    exact ⟨fun x y ↦ (hreach_o x).trans (hreach_o y).symm⟩
  have hinf : Infinite (SierpinskiCarpetAt d k₀) := Infinite.of_injective
    (fun n : ℕ ↦ ⟨fun i ↦ if i.1 = 0 then n else 0,
      mem_carpetAt_of_exists_zero k₀ ⟨⟨1, by omega⟩, by simp⟩⟩)
    fun a b hab ↦ by simpa using congrFun (congrArg Subtype.val hab) ⟨0, by omega⟩
  exact ⟨isWeightedGraph_carpetWeightAt d k₀, hinf, hconn,
    hasControlledWeights_carpetWeightAt d k₀, isUniformlyLazy_carpetWeightAt d k₀⟩

/-- For every integer $d \ge 2$, the standard graphical Sierpiński carpet
$(\mathrm{SC}_d, \mu_{\mathrm{SC}, d})$ is a standard weighted graph. -/
theorem isStandardWeightedGraph_carpetWeight {d : ℕ} (hd : 2 ≤ d) :
    IsStandardWeightedGraph (carpetWeight d) :=
  isStandardWeightedGraph_carpetWeightAt hd 1

end Connectedness

/-! ### Section 4: Sharpness of $d \ge 2$ at Dimension $d = 1$ -/

section DimensionOneSharpness

private lemma coord_ne_three_pow_of_mem_carpetAt_one (k₀ : ℕ) (u : SierpinskiCarpetAt 1 k₀) :
    u.1 0 ≠ 3 ^ k₀ := fun heq ↦
  u.2 k₀ le_rfl <| (mem_carpetForbidden_iff 1 k₀ u.1).mpr fun i ↦ by
    rw [Fin.eq_zero i, heq, ternaryDigit_def, Nat.div_self (by positivity)]

private lemma coord_lt_three_pow_of_adj_carpetWeightAt_one {k₀ : ℕ}
    {u v : SierpinskiCarpetAt 1 k₀} (hadj : (graphAdj (carpetWeightAt 1 k₀)).Adj u v)
    (hu : u.1 0 < 3 ^ k₀) : v.1 0 < 3 ^ k₀ := by
  rw [graphAdj_adj_iff] at hadj
  have hpos : 0 < carpetWeightAt 1 k₀ u v := hadj.2.1
  have hsq : carpetSqDistAt 1 k₀ u v ≤ 1 := by
    by_contra hnot
    rw [carpetWeightAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hpos
    linarith
  have hsq0 : ((u.1 0 : ℤ) - (v.1 0 : ℤ)).natAbs ^ 2 ≤ 1 := by
    rw [carpetSqDistAt_def] at hsq
    exact le_trans
      (Finset.single_le_sum (f := fun i : Fin 1 ↦ ((u.1 i : ℤ) - (v.1 i : ℤ)).natAbs ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)) hsq
  have hdiff : ((u.1 0 : ℤ) - (v.1 0 : ℤ)).natAbs ≤ 1 := by nlinarith
  have hne : v.1 0 ≠ 3 ^ k₀ := coord_ne_three_pow_of_mem_carpetAt_one k₀ v
  omega

private lemma coord_lt_three_pow_of_walk_carpetWeightAt_one {k₀ : ℕ}
    {u v : SierpinskiCarpetAt 1 k₀} (p : (graphAdj (carpetWeightAt 1 k₀)).Walk u v)
    (hu : u.1 0 < 3 ^ k₀) : v.1 0 < 3 ^ k₀ := by
  induction p with
  | nil => exact hu
  | cons hab _ ih => exact ih (coord_lt_three_pow_of_adj_carpetWeightAt_one hab hu)

/-- Sharpness of $d \ge 2$: at dimension $d = 1$, the graphical Sierpiński carpet
$(\mathrm{SC}_{1, k_0}, \mu_{\mathrm{SC}, 1, k_0})$ is disconnected for every initial scale
$k_0 \in \mathbb{N}$, since the forbidden point $3^{k_0}$ separates $0$ from $2 \cdot 3^{k_0}$. -/
theorem not_connected_carpetWeightAt_one (k₀ : ℕ) :
    ¬ (graphAdj (carpetWeightAt 1 k₀)).Connected := by
  intro hconn
  let o : SierpinskiCarpetAt 1 k₀ := carpetOriginAt 1 k₀ le_rfl
  have hfar_mem : ∀ k : ℕ, k₀ ≤ k → (fun _ : Fin 1 ↦ 2 * 3 ^ k₀) ∉ carpetForbidden 1 k := by
    intro k hk hforb
    have h0 := (mem_carpetForbidden_iff 1 k _).mp hforb 0
    have h3p : 0 < 3 ^ k₀ := by positivity
    have hrewrite_eq : 2 * 3 ^ k₀ = 2 * 3 ^ k₀ + 0 := rfl
    by_cases hkeq : k = k₀
    · rw [hkeq, hrewrite_eq, (ternaryDigit_add_mul_three_pow h3p).2.1 rfl] at h0
      omega
    · have hlt : 2 < 3 ^ (k - k₀) := lt_of_lt_of_le (by norm_num : 2 < 3 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hrewrite_eq, (ternaryDigit_add_mul_three_pow h3p).2.2 (by omega),
        ternaryDigit_eq_zero_of_lt hlt] at h0
      omega
  let p : SierpinskiCarpetAt 1 k₀ := ⟨fun _ ↦ 2 * 3 ^ k₀, hfar_mem⟩
  obtain ⟨w⟩ := hconn o p
  have ho_lt : o.1 0 < 3 ^ k₀ := by
    simp only [o, carpetOriginAt_coe, Pi.zero_apply]; positivity
  have hp_lt : p.1 0 < 3 ^ k₀ := coord_lt_three_pow_of_walk_carpetWeightAt_one w ho_lt
  have h3p : 0 < 3 ^ k₀ := by positivity
  change 2 * 3 ^ k₀ < 3 ^ k₀ at hp_lt
  omega

/-- At dimension $d = 1$, $(\mathrm{SC}_{1, k_0}, \mu_{\mathrm{SC}, 1, k_0})$ is not a standard
weighted graph for any initial scale $k_0 \in \mathbb{N}$. -/
theorem not_isStandardWeightedGraph_carpetWeightAt_one (k₀ : ℕ) :
    ¬ IsStandardWeightedGraph (carpetWeightAt 1 k₀) :=
  fun h ↦ not_connected_carpetWeightAt_one k₀ h.connected

/-- At dimension $d = 1$, the standard graphical Sierpiński carpet
$(\mathrm{SC}_1, \mu_{\mathrm{SC}, 1})$ is disconnected. -/
theorem not_connected_carpetWeight_one : ¬ (graphAdj (carpetWeight 1)).Connected :=
  not_connected_carpetWeightAt_one 1

/-- At dimension $d = 1$, the standard graphical Sierpiński carpet
$(\mathrm{SC}_1, \mu_{\mathrm{SC}, 1})$ is not a standard weighted graph. -/
theorem not_isStandardWeightedGraph_carpetWeight_one :
    ¬ IsStandardWeightedGraph (carpetWeight 1) :=
  not_isStandardWeightedGraph_carpetWeightAt_one 1

end DimensionOneSharpness

end PaperLib.ProbabilityTheory.WeightedGraphWalk
