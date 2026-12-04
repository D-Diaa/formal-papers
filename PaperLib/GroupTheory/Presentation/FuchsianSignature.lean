module

public import TauCeti.GroupTheory.TriangleGroup.Signatures

import TauCeti.Algebra.Order.Field.OrbifoldDeficit

/-!
# Cocompact Fuchsian Signatures, Minimum Hyperbolic Area, and Hurwitz Bounds

This module formalizes cocompact Fuchsian signatures $\sigma = (g_0; [m_1, \dots, m_r])$,
ramification defects $\delta(m) = 1 - 1/m$, normalized hyperbolic Euler measure $\mu(\sigma)$ and
orbifold Euler characteristic $\chi_{\mathrm{orb}}(\sigma)$ bridged to `TauCeti.orbifoldEulerChar`
and `TauCeti.Data.Rat.BranchDeficit`, Poincaré's $1/42$ minimum hyperbolic area inequality and
$1/24$ second-minimum gap, the Riemann--Hurwitz relation and Hurwitz's $84(g - 1)$ automorphism
bound, Breuer's signature bounds for large automorphism orders, and explicit signature witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FuchsianSignature`, `PaperLib.FuchsianSignature.IsOrdered`,
  `PaperLib.FuchsianSignature.ofRaw`, `PaperLib.FuchsianSignature.hurwitz`,
  `PaperLib.FuchsianSignature.unramified`, `PaperLib.FuchsianSignature.elementaryTwo`:
  cocompact Fuchsian signatures, ordered period sequences, sorting constructor, and canonical
  families.
- `PaperLib.FuchsianSignature.ramificationDefect`, `PaperLib.FuchsianSignature.eulerMeasure`,
  `PaperLib.FuchsianSignature.orbifoldEulerChar`, `PaperLib.FuchsianSignature.IsHyperbolic`:
  totalized-value safe ramification defect, normalized hyperbolic Euler measure, orbifold Euler
  characteristic, and hyperbolicity predicate.
- `PaperLib.FuchsianSignature.SatisfiesRiemannHurwitz`,
  `PaperLib.FuchsianSignature.IsLargeAutomorphismOrder`: Riemann--Hurwitz relation and Breuer's
  large-automorphism order predicate.

## Main results

- `PaperLib.FuchsianSignature.orbifoldEulerChar_zero_three_eq`: bridge from genus-zero three-period
  signatures to `TauCeti.orbifoldEulerChar`.
- `PaperLib.FuchsianSignature.one_div_42_le_eulerMeasure_of_isHyperbolic`,
  `PaperLib.FuchsianSignature.one_div_24_le_eulerMeasure_of_ne_hurwitz`,
  `PaperLib.FuchsianSignature.eulerMeasure_eq_one_div_42_iff_eq_hurwitz`: Poincaré's $1/42$ minimum
  hyperbolic area inequality, $1/24$ second-minimum gap, and Hurwitz equality characterization.
- `PaperLib.FuchsianSignature.satisfiesRiemannHurwitz_iff_zmod_cleared`,
  `PaperLib.FuchsianSignature.order_le_84_mul_genus_sub_one`,
  `PaperLib.FuchsianSignature.order_eq_84_mul_genus_sub_one_iff_eq_hurwitz`: cleared-denominator
  Riemann--Hurwitz relation, Hurwitz's $84(g - 1)$ bound, and Breuer's large-automorphism signature
  bounds.

## References

- A. Hurwitz, *Ueber algebraische Gebilde mit eindeutigen Transformationen in sich*,
  Mathematische Annalen, 1892, doi:10.1007/bf01443420.
- C. L. Siegel, *Some remarks on discontinuous groups*, Annals of Mathematics, 1945,
  doi:10.2307/1969206.
- H. Zieschang, E. Vogt, and H.-D. Coldewey, *Surfaces and Planar Discontinuous Groups*,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0089692.
- A. F. Beardon, *The Geometry of Discrete Groups*, Springer-Verlag, New York, 1983,
  doi:10.1007/978-1-4612-1146-4.
-/

public section

namespace PaperLib

section FuchsianSignaturesAndEulerMeasure

/-- Cocompact Fuchsian signature $\sigma = (g_0; [m_1, \dots, m_r])$ consisting of an orbit genus
$g_0 \in \mathbb{N}$ and a list of elliptic branch periods $[m_1, \dots, m_r]$. -/
@[ext]
structure FuchsianSignature where
  /-- Orbit genus $g_0 \in \mathbb{N}$ of the quotient orbifold $\mathbb{H}/\Gamma$. -/
  orbitGenus : ℕ
  /-- List $[m_1, \dots, m_r]$ of elliptic branch periods. -/
  branchPeriods : List ℕ

namespace FuchsianSignature

/-- The orbit genus projection of `PaperLib.FuchsianSignature.mk g₀ periods` is `g₀`. -/
@[simp]
lemma mk_orbitGenus (g₀ : ℕ) (periods : List ℕ) :
    (FuchsianSignature.mk g₀ periods).orbitGenus = g₀ := rfl

/-- The branch-period list projection of `PaperLib.FuchsianSignature.mk g₀ periods` is
`periods`. -/
@[simp]
lemma mk_branchPeriods (g₀ : ℕ) (periods : List ℕ) :
    (FuchsianSignature.mk g₀ periods).branchPeriods = periods := rfl

/-- Decidable equality on `PaperLib.FuchsianSignature` by comparing orbit genera and period
lists. -/
@[expose, instance_reducible]
def instDecidableEq : DecidableEq FuchsianSignature :=
  fun x y ↦ decidable_of_iff (x.orbitGenus = y.orbitGenus ∧ x.branchPeriods = y.branchPeriods)
    ⟨fun ⟨ha, hb⟩ ↦ FuchsianSignature.ext ha hb, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

attribute [instance] instDecidableEq

/-- Default `Inhabited` instance on `PaperLib.FuchsianSignature` given by $(0; [])$. -/
instance instInhabited : Inhabited FuchsianSignature := ⟨⟨0, []⟩⟩

/-- Cocompact Fuchsian signatures form a nontrivial type. -/
instance instNontrivial : Nontrivial FuchsianSignature := ⟨⟨0, []⟩, ⟨1, []⟩, by decide⟩

/-- Mixin class stating that $\sigma = (g_0; [m_1, \dots, m_r])$ is an ordered cocompact Fuchsian
signature: every branch period satisfies $m_j \ge 2$ and the branch periods are non-decreasing. -/
class IsOrdered (σ : FuchsianSignature) : Prop where
  /-- Every elliptic branch period satisfies $m_j \ge 2$. -/
  two_le_mem : ∀ m ∈ σ.branchPeriods, 2 ≤ m
  /-- The elliptic branch periods are ordered non-decreasingly. -/
  pairwise_le : σ.branchPeriods.Pairwise (· ≤ ·)

/-- Unfolding characterization of `PaperLib.FuchsianSignature.IsOrdered`. -/
@[grind =]
theorem isOrdered_iff (σ : FuchsianSignature) :
    σ.IsOrdered ↔ (∀ m ∈ σ.branchPeriods, 2 ≤ m) ∧ σ.branchPeriods.Pairwise (· ≤ ·) :=
  ⟨fun h ↦ ⟨h.two_le_mem, h.pairwise_le⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Decidability of `PaperLib.FuchsianSignature.IsOrdered`. -/
@[expose, instance_reducible]
def instDecidableIsOrdered (σ : FuchsianSignature) : Decidable σ.IsOrdered :=
  decidable_of_iff ((∀ m ∈ σ.branchPeriods, 2 ≤ m) ∧ σ.branchPeriods.Pairwise (· ≤ ·))
    (isOrdered_iff σ).symm

attribute [instance] instDecidableIsOrdered

/-- Canonical constructor sorting raw branch periods in non-decreasing order via insertion sort. -/
@[expose]
def ofRaw (g₀ : ℕ) (periods : List ℕ) : FuchsianSignature :=
  ⟨g₀, periods.insertionSort (· ≤ ·)⟩

/-- Definitional unfolding of `PaperLib.FuchsianSignature.ofRaw`. -/
lemma ofRaw_def (g₀ : ℕ) (periods : List ℕ) :
    ofRaw g₀ periods = ⟨g₀, periods.insertionSort (· ≤ ·)⟩ := rfl

/-- The orbit genus of `PaperLib.FuchsianSignature.ofRaw g₀ periods` is `g₀`. -/
@[simp, grind =]
lemma orbitGenus_ofRaw (g₀ : ℕ) (periods : List ℕ) :
    (ofRaw g₀ periods).orbitGenus = g₀ := rfl

/-- The branch-period list of `PaperLib.FuchsianSignature.ofRaw g₀ periods` is the
insertion-sorted list `periods.insertionSort (· ≤ ·)`. -/
@[simp, grind =]
lemma branchPeriods_ofRaw (g₀ : ℕ) (periods : List ℕ) :
    (ofRaw g₀ periods).branchPeriods = periods.insertionSort (· ≤ ·) := rfl

/-- Sorting a list of branch periods each at least $2$ produces an ordered Fuchsian signature. -/
theorem isOrdered_ofRaw {g₀ : ℕ} {periods : List ℕ} (h : ∀ m ∈ periods, 2 ≤ m) :
    (ofRaw g₀ periods).IsOrdered :=
  ⟨fun m hm ↦ h m ((List.mem_insertionSort (· ≤ ·)).mp hm),
    List.pairwise_insertionSort (· ≤ ·) periods⟩

/-- Ordered signatures with equal orbit genus and permutation-equivalent period lists are equal. -/
theorem eq_of_isOrdered_of_perm {σ₁ σ₂ : FuchsianSignature} [h₁ : σ₁.IsOrdered] [h₂ : σ₂.IsOrdered]
    (hg : σ₁.orbitGenus = σ₂.orbitGenus) (hp : σ₁.branchPeriods.Perm σ₂.branchPeriods) :
    σ₁ = σ₂ := by
  ext1
  · exact hg
  · exact hp.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
      h₁.pairwise_le h₂.pairwise_le

/-- The Hurwitz Fuchsian signature $\sigma_{\mathrm{Hur}} = (0; [2, 3, 7])$. -/
@[expose]
def hurwitz : FuchsianSignature := ⟨0, [2, 3, 7]⟩

/-- Definitional unfolding of `PaperLib.FuchsianSignature.hurwitz`. -/
lemma hurwitz_def : hurwitz = ⟨0, [2, 3, 7]⟩ := rfl

/-- The orbit genus of `PaperLib.FuchsianSignature.hurwitz` is $0$. -/
@[simp, grind =]
lemma orbitGenus_hurwitz : hurwitz.orbitGenus = 0 := rfl

/-- The branch-period list of `PaperLib.FuchsianSignature.hurwitz` is `[2, 3, 7]`. -/
@[simp, grind =]
lemma branchPeriods_hurwitz : hurwitz.branchPeriods = [2, 3, 7] := rfl

/-- The Hurwitz signature $(0; [2, 3, 7])$ is ordered. -/
instance instIsOrderedHurwitz : hurwitz.IsOrdered := ⟨by decide, by decide⟩

/-- Unramified Fuchsian surface signature $(g_0; [])$ with orbit genus $g_0$. -/
@[expose]
def unramified (g₀ : ℕ) : FuchsianSignature := ⟨g₀, []⟩

/-- Definitional unfolding of `PaperLib.FuchsianSignature.unramified`. -/
lemma unramified_def (g₀ : ℕ) : unramified g₀ = ⟨g₀, []⟩ := rfl

/-- The orbit genus of `PaperLib.FuchsianSignature.unramified g₀` is `g₀`. -/
@[simp, grind =]
lemma orbitGenus_unramified (g₀ : ℕ) : (unramified g₀).orbitGenus = g₀ := rfl

/-- The branch-period list of `PaperLib.FuchsianSignature.unramified g₀` is empty. -/
@[simp, grind =]
lemma branchPeriods_unramified (g₀ : ℕ) : (unramified g₀).branchPeriods = [] := rfl

/-- The number of branch points of `PaperLib.FuchsianSignature.unramified g₀` is $0$. -/
@[simp, grind =]
lemma length_branchPeriods_unramified (g₀ : ℕ) : (unramified g₀).branchPeriods.length = 0 := rfl

/-- Every unramified signature $(g_0; [])$ is ordered. -/
instance instIsOrderedUnramified (g₀ : ℕ) : (unramified g₀).IsOrdered where
  two_le_mem _ hm := nomatch hm
  pairwise_le := List.Pairwise.nil

/-- Elementary $2$-period signature $(0; [2, \dots, 2])$ of length $r$. -/
@[expose]
def elementaryTwo (r : ℕ) : FuchsianSignature := ⟨0, List.replicate r 2⟩

/-- Definitional unfolding of `PaperLib.FuchsianSignature.elementaryTwo`. -/
lemma elementaryTwo_def (r : ℕ) : elementaryTwo r = ⟨0, List.replicate r 2⟩ := rfl

/-- The orbit genus of `PaperLib.FuchsianSignature.elementaryTwo r` is $0$. -/
@[simp, grind =]
lemma orbitGenus_elementaryTwo (r : ℕ) : (elementaryTwo r).orbitGenus = 0 := rfl

/-- The branch-period list of `PaperLib.FuchsianSignature.elementaryTwo r` is
`List.replicate r 2`. -/
@[grind =]
lemma branchPeriods_elementaryTwo (r : ℕ) :
    (elementaryTwo r).branchPeriods = List.replicate r 2 := rfl

/-- The number of branch points of `PaperLib.FuchsianSignature.elementaryTwo r` is $r$. -/
@[simp, grind =]
lemma length_branchPeriods_elementaryTwo (r : ℕ) :
    (elementaryTwo r).branchPeriods.length = r := by
  simp [branchPeriods_elementaryTwo]

/-- Every indexed branch period of `PaperLib.FuchsianSignature.elementaryTwo r` equals $2$. -/
@[simp, grind =]
lemma getElem_branchPeriods_elementaryTwo (r : ℕ) (i : ℕ)
    (hi : i < (elementaryTwo r).branchPeriods.length) :
    (elementaryTwo r).branchPeriods[i] = 2 :=
  List.eq_of_mem_replicate (List.getElem_mem hi)

/-- Every `Fin`-indexed branch period of `PaperLib.FuchsianSignature.elementaryTwo r`
equals $2$. -/
@[grind =]
lemma get_branchPeriods_elementaryTwo (r : ℕ) (j : Fin (elementaryTwo r).branchPeriods.length) :
    (elementaryTwo r).branchPeriods.get j = 2 :=
  List.eq_of_mem_replicate (List.get_mem (elementaryTwo r).branchPeriods j)

/-- Every elementary $2$-period signature $(0; [2, \dots, 2])$ is ordered. -/
instance instIsOrderedElementaryTwo (r : ℕ) : (elementaryTwo r).IsOrdered :=
  ⟨fun _ hm ↦ le_of_eq (List.eq_of_mem_replicate hm).symm,
    List.pairwise_replicate.mpr (Or.inr le_rfl)⟩

/-- Orbifold ramification defect $\delta(m) = 1 - 1/m \in \mathbb{Q}$ for a branch period
$m \ge 1$, explicitly guarded at $m = 0$ with value $1$. -/
@[expose]
def ramificationDefect (m : ℕ) : ℚ :=
  if m = 0 then 1 else 1 - 1 / (m : ℚ)

/-- Definitional unfolding of `PaperLib.FuchsianSignature.ramificationDefect`. -/
lemma ramificationDefect_def (m : ℕ) :
    ramificationDefect m = if m = 0 then 1 else 1 - 1 / (m : ℚ) := rfl

/-- The orbifold ramification defect at $m = 0$ equals $1$. -/
@[simp, grind =]
lemma ramificationDefect_zero : ramificationDefect 0 = 1 := rfl

/-- For every nonzero natural number $m \ne 0$, `ramificationDefect m` equals $1 - 1/m$. -/
@[grind =]
lemma ramificationDefect_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    ramificationDefect m = 1 - 1 / (m : ℚ) := by
  simp [ramificationDefect_def, hm]

/-- Rational subtraction-of-reciprocal formula `1 - 1 / m` for `ramificationDefect m` for all
$m \in \mathbb{N}$. -/
theorem ramificationDefect_eq_one_sub_one_div (m : ℕ) :
    ramificationDefect m = 1 - 1 / (m : ℚ) := by
  by_cases hm : m = 0
  · subst hm
    norm_num [ramificationDefect_zero]
  · exact ramificationDefect_of_ne_zero hm

/-- The orbifold ramification defect at $m = 1$ equals $0$. -/
@[simp, grind =]
lemma ramificationDefect_one : ramificationDefect 1 = 0 := by
  norm_num [ramificationDefect_def]

/-- The orbifold ramification defect at $m = 2$ equals $1/2$. -/
@[simp, grind =]
lemma ramificationDefect_two : ramificationDefect 2 = 1 / 2 := by
  norm_num [ramificationDefect_def]

/-- Every branch period $m \ge 2$ has ramification defect at least $1/2$. -/
theorem one_div_two_le_ramificationDefect {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℚ) / 2 ≤ ramificationDefect m := by
  rw [ramificationDefect_eq_one_sub_one_div]
  exact TauCeti.half_le_one_sub_one_div (by omega)

/-- Every positive period $m > 0$ has ramification defect strictly less than $1$. -/
theorem ramificationDefect_lt_one {m : ℕ} (hm : 0 < m) :
    ramificationDefect m < 1 := by
  rw [ramificationDefect_of_ne_zero (Nat.ne_of_gt hm)]
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hpos : (0 : ℚ) < 1 / m := by positivity
  linarith

/-- Monotonicity of `ramificationDefect` on positive branch periods $0 < m_1 \le m_2$. -/
theorem ramificationDefect_mono {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂) :
    ramificationDefect m₁ ≤ ramificationDefect m₂ := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hle
  rw [ramificationDefect_of_ne_zero (Nat.ne_of_gt hm₁),
    ramificationDefect_of_ne_zero (Nat.ne_of_gt hm₂)]
  have hm₁Q : (0 : ℚ) < m₁ := by exact_mod_cast hm₁
  have hleQ : (m₁ : ℚ) ≤ m₂ := by exact_mod_cast hle
  have hdiv : (1 : ℚ) / m₂ ≤ 1 / m₁ := one_div_le_one_div_of_le hm₁Q hleQ
  linarith

/-- Normalized hyperbolic Euler measure $\mu(\sigma) = (2g_0 - 2) + \sum_{j=1}^r \delta(m_j)$. -/
@[expose]
def eulerMeasure (σ : FuchsianSignature) : ℚ :=
  (2 * (σ.orbitGenus : ℚ) - 2) + (σ.branchPeriods.map ramificationDefect).sum

/-- Definitional unfolding of `PaperLib.FuchsianSignature.eulerMeasure`. -/
lemma eulerMeasure_def (σ : FuchsianSignature) :
    σ.eulerMeasure =
      (2 * (σ.orbitGenus : ℚ) - 2) + (σ.branchPeriods.map ramificationDefect).sum := rfl

/-- Sorting branch periods via `ofRaw` preserves the normalized hyperbolic Euler measure. -/
@[simp, grind =]
theorem eulerMeasure_ofRaw (g₀ : ℕ) (periods : List ℕ) :
    (ofRaw g₀ periods).eulerMeasure = (⟨g₀, periods⟩ : FuchsianSignature).eulerMeasure := by
  simp only [eulerMeasure_def, orbitGenus_ofRaw, branchPeriods_ofRaw]
  rw [((List.perm_insertionSort (· ≤ ·) periods).map ramificationDefect).sum_eq]

/-- Orbifold Euler characteristic $\chi_{\mathrm{orb}}(\sigma) = -\mu(\sigma)$ of a cocompact
Fuchsian signature. -/
@[expose]
def orbifoldEulerChar (σ : FuchsianSignature) : ℚ := -σ.eulerMeasure

/-- Definitional unfolding of `PaperLib.FuchsianSignature.orbifoldEulerChar`. -/
lemma orbifoldEulerChar_def (σ : FuchsianSignature) :
    σ.orbifoldEulerChar = -σ.eulerMeasure := rfl

/-- The normalized hyperbolic Euler measure equals the negated orbifold Euler characteristic. -/
@[grind =]
theorem eulerMeasure_eq_neg_orbifoldEulerChar (σ : FuchsianSignature) :
    σ.eulerMeasure = -σ.orbifoldEulerChar := by
  rw [orbifoldEulerChar_def, neg_neg]

/-- For nonzero triangle periods $a, b, c$, the orbifold Euler characteristic of $(0; [a, b, c])$
agrees with `TauCeti.orbifoldEulerChar a b c`. -/
theorem orbifoldEulerChar_zero_three_eq {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (⟨0, [a, b, c]⟩ : FuchsianSignature).orbifoldEulerChar = TauCeti.orbifoldEulerChar a b c := by
  rw [orbifoldEulerChar_def, eulerMeasure_def, TauCeti.orbifoldEulerChar_def]
  simp only [Nat.cast_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ramificationDefect_of_ne_zero ha,
    ramificationDefect_of_ne_zero hb, ramificationDefect_of_ne_zero hc, one_div]
  ring

/-- A Fuchsian signature $\sigma$ is hyperbolic if $\mu(\sigma) > 0$. -/
@[expose]
def IsHyperbolic (σ : FuchsianSignature) : Prop := 0 < σ.eulerMeasure

/-- Unfolding characterization of `PaperLib.FuchsianSignature.IsHyperbolic`. -/
@[simp, grind =]
lemma isHyperbolic_iff (σ : FuchsianSignature) : σ.IsHyperbolic ↔ 0 < σ.eulerMeasure :=
  Iff.rfl

/-- Decidability of `PaperLib.FuchsianSignature.IsHyperbolic`. -/
instance instDecidableIsHyperbolic (σ : FuchsianSignature) : Decidable σ.IsHyperbolic :=
  inferInstanceAs (Decidable (0 < σ.eulerMeasure))

/-- Hyperbolicity $\mu(\sigma) > 0$ is equivalent to negative orbifold Euler characteristic
$\chi_{\mathrm{orb}}(\sigma) < 0$. -/
theorem isHyperbolic_iff_orbifoldEulerChar_lt_zero (σ : FuchsianSignature) :
    σ.IsHyperbolic ↔ σ.orbifoldEulerChar < 0 := by
  rw [isHyperbolic_iff, eulerMeasure_eq_neg_orbifoldEulerChar, Left.neg_pos_iff]

/-- The Euler measure of the Hurwitz signature $(0; [2, 3, 7])$ equals $1/42$. -/
@[simp, grind =]
theorem eulerMeasure_hurwitz : hurwitz.eulerMeasure = 1 / 42 := by
  rw [eulerMeasure_def, hurwitz_def]
  norm_num [ramificationDefect_def]

/-- The Hurwitz signature $(0; [2, 3, 7])$ is hyperbolic. -/
theorem isHyperbolic_hurwitz : hurwitz.IsHyperbolic := by
  rw [isHyperbolic_iff, eulerMeasure_hurwitz]
  norm_num

end FuchsianSignature

end FuchsianSignaturesAndEulerMeasure

section PoincareMinimumArea

namespace FuchsianSignature

private lemma sum_map_ramificationDefect_eq_multiset (l : List ℕ) :
    (l.map ramificationDefect).sum =
      ((l : Multiset ℕ).map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum := by
  have hfun : ramificationDefect = fun n : ℕ ↦ 1 - 1 / (n : ℚ) :=
    funext ramificationDefect_eq_one_sub_one_div
  rw [hfun, Multiset.map_coe, Multiset.sum_coe]

private lemma length_div_two_le_sum_ramificationDefect {l : List ℕ} (hl : ∀ m ∈ l, 2 ≤ m) :
    (l.length : ℚ) / 2 ≤ (l.map ramificationDefect).sum := by
  rw [sum_map_ramificationDefect_eq_multiset]
  simpa using TauCeti.card_div_two_le_sum_one_sub_one_div (K := ℚ) (e := (l : Multiset ℕ))
    (fun h1 ↦ absurd (hl 1 (Multiset.mem_coe.mp h1)) (by decide))

private lemma sum_ramificationDefect_le_length (l : List ℕ) :
    (l.map ramificationDefect).sum ≤ (l.length : ℚ) := by
  rw [sum_map_ramificationDefect_eq_multiset]
  simpa using Multiset.sum_one_sub_one_div_le_card (K := ℚ) (l : Multiset ℕ)

private lemma sub_one_div_le_ramificationDefect_of_le {m₀ m : ℕ} (hm₀ : 0 < m₀) (hle : m₀ ≤ m) :
    1 - 1 / (m₀ : ℚ) ≤ ramificationDefect m := by
  rw [← ramificationDefect_of_ne_zero (Nat.ne_of_gt hm₀)]
  exact ramificationDefect_mono hm₀ hle

/-- Any ordered hyperbolic signature of orbit genus $0$ has at least $3$ branch points. -/
theorem three_le_length_of_orbitGenus_eq_zero_of_isHyperbolic {σ : FuchsianSignature}
    [hσ : σ.IsOrdered] (hhyp : σ.IsHyperbolic) (hg : σ.orbitGenus = 0) :
    3 ≤ σ.branchPeriods.length := by
  by_contra! hlt
  have hpos : 0 < σ.eulerMeasure := hhyp
  rw [eulerMeasure_def, hg, Nat.cast_zero, mul_zero, zero_sub] at hpos
  rcases h : σ.branchPeriods with _ | ⟨m₁, l⟩
  · rw [h] at hpos
    norm_num at hpos
  · rw [h, List.map_cons, List.sum_cons] at hpos
    have hm1_ge : 2 ≤ m₁ := hσ.two_le_mem m₁ (by simp [h])
    have hm1 : ramificationDefect m₁ < 1 :=
      ramificationDefect_lt_one (lt_of_lt_of_le (by decide : 0 < 2) hm1_ge)
    have hrest : (l.map ramificationDefect).sum ≤ (l.length : ℚ) :=
      sum_ramificationDefect_le_length l
    have hlen : (l.length : ℚ) ≤ 1 := by
      rw [h, List.length_cons] at hlt
      exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hlt)
    linarith

/-- Any ordered hyperbolic signature with $g_0 > 0$ or $r \ge 5$ has $\mu(\sigma) \ge 1/2$. -/
theorem one_half_le_eulerMeasure_of_orbitGenus_pos_or_five_le_length {σ : FuchsianSignature}
    [hσ : σ.IsOrdered] (hhyp : σ.IsHyperbolic)
    (h : 0 < σ.orbitGenus ∨ 5 ≤ σ.branchPeriods.length) : (1 : ℚ) / 2 ≤ σ.eulerMeasure := by
  have hsum_ge := length_div_two_le_sum_ramificationDefect hσ.two_le_mem
  have hlen_nonneg : (0 : ℚ) ≤ (σ.branchPeriods.length : ℚ) / 2 := by positivity
  rcases h with hg_pos | hr5
  · by_cases hg2 : 2 ≤ σ.orbitGenus
    · have hg2' : (2 : ℚ) ≤ (σ.orbitGenus : ℚ) := by exact_mod_cast hg2
      rw [eulerMeasure_def]
      linarith
    · have hg1 : σ.orbitGenus = 1 := by omega
      have hpos : 0 < σ.eulerMeasure := hhyp
      rw [eulerMeasure_def, hg1] at hpos ⊢
      have hne : σ.branchPeriods.length ≠ 0 := fun h0 ↦ by
        rw [List.length_eq_zero_iff.mp h0] at hpos
        norm_num at hpos
      have hlen1 : (1 : ℚ) ≤ (σ.branchPeriods.length : ℚ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith
  · have hr5' : (5 : ℚ) ≤ (σ.branchPeriods.length : ℚ) := by exact_mod_cast hr5
    have hg0' : (0 : ℚ) ≤ (σ.orbitGenus : ℚ) := Nat.cast_nonneg _
    rw [eulerMeasure_def]
    linarith

/-- Any ordered hyperbolic signature of orbit genus $0$ with $r = 4$ branch points satisfies
$\mu(\sigma) \ge 1/6$. -/
theorem one_sixth_le_eulerMeasure_of_orbitGenus_eq_zero_of_length_eq_four {σ : FuchsianSignature}
    [hσ : σ.IsOrdered] (hhyp : σ.IsHyperbolic) (hg0 : σ.orbitGenus = 0)
    (hr4 : σ.branchPeriods.length = 4) : (1 : ℚ) / 6 ≤ σ.eulerMeasure := by
  have hpos : 0 < σ.eulerMeasure := hhyp
  obtain ⟨m₁, m₂, m₃, m₄, hlist⟩ : ∃ m₁ m₂ m₃ m₄, σ.branchPeriods = [m₁, m₂, m₃, m₄] := by
    rcases h : σ.branchPeriods with _ | ⟨m₁, _ | ⟨m₂, _ | ⟨m₃, _ | ⟨m₄, _ | _⟩⟩⟩⟩ <;> simp_all
  have hp := hσ.pairwise_le
  rw [hlist, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hp
  have h1 : 2 ≤ m₁ := hσ.two_le_mem m₁ (by simp [hlist])
  have h12 : m₁ ≤ m₂ := hp.1 m₂ (by simp)
  have h23 : m₂ ≤ m₃ := hp.2.1 m₃ (by simp)
  rw [eulerMeasure_def, hg0, hlist] at hpos ⊢
  simp only [Nat.cast_zero, mul_zero, zero_sub, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at hpos ⊢
  have hm4 : 3 ≤ m₄ := by
    by_contra! hlt
    have := hp.2.2.1 m₄ (by simp)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : m₁ = 2 ∧ m₂ = 2 ∧ m₃ = 2 ∧ m₄ = 2 := by omega
    norm_num [ramificationDefect_two] at hpos
  linarith [one_div_two_le_ramificationDefect h1,
    one_div_two_le_ramificationDefect (le_trans h1 h12),
    one_div_two_le_ramificationDefect (le_trans (le_trans h1 h12) h23),
    sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 3) hm4]

/-- Second-smallest hyperbolic area bound: any ordered hyperbolic $\sigma \ne (0; [2, 3, 7])$
satisfies $\mu(\sigma) \ge 1/24$. -/
theorem one_div_24_le_eulerMeasure_of_ne_hurwitz {σ : FuchsianSignature} [hσ : σ.IsOrdered]
    (hhyp : σ.IsHyperbolic) (hne : σ ≠ hurwitz) : (1 : ℚ) / 24 ≤ σ.eulerMeasure := by
  by_cases hbig : 0 < σ.orbitGenus ∨ 5 ≤ σ.branchPeriods.length
  · linarith [one_half_le_eulerMeasure_of_orbitGenus_pos_or_five_le_length hhyp hbig]
  · push Not at hbig
    have hg0 : σ.orbitGenus = 0 := Nat.le_zero.mp hbig.1
    by_cases hr4 : σ.branchPeriods.length = 4
    · linarith [one_sixth_le_eulerMeasure_of_orbitGenus_eq_zero_of_length_eq_four hhyp hg0 hr4]
    · have hr3_eq : σ.branchPeriods.length = 3 := by
        have := three_le_length_of_orbitGenus_eq_zero_of_isHyperbolic hhyp hg0
        omega
      obtain ⟨m₁, m₂, m₃, hlist⟩ : ∃ m₁ m₂ m₃, σ.branchPeriods = [m₁, m₂, m₃] := by
        rcases h : σ.branchPeriods with _ | ⟨m₁, _ | ⟨m₂, _ | ⟨m₃, _ | _⟩⟩⟩ <;> simp_all
      have hp := hlist ▸ hσ.pairwise_le
      rw [List.pairwise_cons, List.pairwise_cons] at hp
      have ⟨h1, h12, h23⟩ : 2 ≤ m₁ ∧ m₁ ≤ m₂ ∧ m₂ ≤ m₃ :=
        ⟨hσ.two_le_mem m₁ (by simp [hlist]), hp.1 m₂ (by simp), hp.2.1 m₃ (by simp)⟩
      have hpos : 0 < σ.eulerMeasure := hhyp
      rw [eulerMeasure_def, hg0, hlist] at hpos ⊢
      simp only [Nat.cast_zero, mul_zero, zero_sub, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hpos ⊢
      by_cases hm1 : 3 ≤ m₁
      · have hm3 : 4 ≤ m₃ := by
          by_contra! hlt
          obtain ⟨rfl, rfl, rfl⟩ : m₁ = 3 ∧ m₂ = 3 ∧ m₃ = 3 := by omega
          norm_num [ramificationDefect_def] at hpos
        linarith [sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 3) hm1,
          sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 3) (le_trans hm1 h12),
          sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 4) hm3]
      · obtain rfl : m₁ = 2 := by omega
        by_cases hm2 : 4 ≤ m₂
        · have hm3 : 5 ≤ m₃ := by
            by_contra! hlt
            obtain ⟨rfl, rfl⟩ : m₂ = 4 ∧ m₃ = 4 := by omega
            norm_num [ramificationDefect_def] at hpos
          linarith [ramificationDefect_two,
            sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 4) hm2,
            sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 5) hm3]
        · by_cases hm2_three : m₂ = 3
          · subst hm2_three
            have hm3_ge8 : 8 ≤ m₃ := by
              by_contra! hlt
              have : m₃ ≠ 7 := fun h7 ↦ hne (FuchsianSignature.ext hg0 (by rw [hlist, h7]; rfl))
              have hm3_pos : 0 < m₃ := lt_of_lt_of_le (by decide : 0 < 3) h23
              have h3 : ramificationDefect 3 = 2 / 3 := by norm_num [ramificationDefect_def]
              have h6 : ramificationDefect 6 = 5 / 6 := by norm_num [ramificationDefect_def]
              linarith [ramificationDefect_two, h3, h6,
                ramificationDefect_mono hm3_pos (show m₃ ≤ 6 by omega)]
            have h3 : ramificationDefect 3 = 2 / 3 := by norm_num [ramificationDefect_def]
            linarith [ramificationDefect_two, h3,
              sub_one_div_le_ramificationDefect_of_le (by decide : 0 < 8) hm3_ge8]
          · obtain rfl : m₂ = 2 := by omega
            have hm3_pos : 0 < m₃ := lt_of_lt_of_le (by decide : 0 < 2) h23
            linarith [ramificationDefect_two, ramificationDefect_lt_one hm3_pos]

/-- Poincaré's minimum area inequality: every ordered hyperbolic cocompact Fuchsian signature
$\sigma$ satisfies $\mu(\sigma) \ge 1/42$. -/
theorem one_div_42_le_eulerMeasure_of_isHyperbolic {σ : FuchsianSignature} [hσ : σ.IsOrdered]
    (hhyp : σ.IsHyperbolic) : (1 : ℚ) / 42 ≤ σ.eulerMeasure := by
  let _ := hσ
  have hpos : 0 < σ.eulerMeasure := hhyp
  rw [eulerMeasure_def, sum_map_ramificationDefect_eq_multiset] at hpos ⊢
  exact TauCeti.one_div_forty_two_le_hyperbolic_deficit hpos

/-- For an ordered cocompact Fuchsian signature $\sigma$, $\mu(\sigma) = 1/42$ holds if and only if
$\sigma = (0; [2, 3, 7])$ is the Hurwitz signature. -/
theorem eulerMeasure_eq_one_div_42_iff_eq_hurwitz {σ : FuchsianSignature} [σ.IsOrdered] :
    σ.eulerMeasure = 1 / 42 ↔ σ = hurwitz := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ eulerMeasure_hurwitz⟩
  by_contra hne
  have hhyp : σ.IsHyperbolic := by
    rw [isHyperbolic_iff, heq]
    norm_num
  linarith [one_div_24_le_eulerMeasure_of_ne_hurwitz hhyp hne]

end FuchsianSignature

end PoincareMinimumArea

section RiemannHurwitzAndHurwitzBound

namespace FuchsianSignature

/-- Riemann--Hurwitz relation $2g - 2 = n \cdot \mu(\sigma)$ in $\mathbb{Q}$. -/
@[expose]
def SatisfiesRiemannHurwitz (g n : ℕ) (σ : FuchsianSignature) : Prop :=
  (2 * (g : ℚ) - 2) = (n : ℚ) * σ.eulerMeasure

/-- Unfolding characterization of `PaperLib.FuchsianSignature.SatisfiesRiemannHurwitz`. -/
@[simp, grind =]
lemma satisfiesRiemannHurwitz_iff (g n : ℕ) (σ : FuchsianSignature) :
    σ.SatisfiesRiemannHurwitz g n ↔ (2 * (g : ℚ) - 2) = (n : ℚ) * σ.eulerMeasure := Iff.rfl

/-- Decidability of `PaperLib.FuchsianSignature.SatisfiesRiemannHurwitz`. -/
instance instDecidableSatisfiesRiemannHurwitz (g n : ℕ) (σ : FuchsianSignature) :
    Decidable (σ.SatisfiesRiemannHurwitz g n) :=
  inferInstanceAs (Decidable ((2 * (g : ℚ) - 2) = (n : ℚ) * σ.eulerMeasure))

/-- Sorting branch periods via `ofRaw` preserves `SatisfiesRiemannHurwitz`. -/
theorem satisfiesRiemannHurwitz_ofRaw_iff (g n g₀ : ℕ) (periods : List ℕ) :
    (ofRaw g₀ periods).SatisfiesRiemannHurwitz g n ↔
      (⟨g₀, periods⟩ : FuchsianSignature).SatisfiesRiemannHurwitz g n := by
  simp only [satisfiesRiemannHurwitz_iff, eulerMeasure_ofRaw]

private lemma mul_sum_map_ramificationDefect_eq_intCast (n : ℕ) :
    ∀ {l : List ℕ}, (∀ m ∈ l, 0 < m) → (∀ m ∈ l, m ∣ n) →
      (n : ℚ) * (l.map ramificationDefect).sum =
        (((l.map (fun m : ℕ ↦ (n : ℤ) - (n / m : ℕ))).sum : ℤ) : ℚ)
  | [], _, _ => by simp
  | m :: l, hpos, hdvd => by
    simp only [List.map_cons, List.sum_cons, mul_add, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    have hm_ne_nat : m ≠ 0 := Nat.ne_of_gt (hpos m List.mem_cons_self)
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne_nat
    have hdiv : ((n / m : ℕ) : ℚ) = (n : ℚ) / (m : ℚ) :=
      Nat.cast_div (hdvd m List.mem_cons_self) hm_ne
    have hterm : (n : ℚ) * ramificationDefect m =
        (n : ℚ) - ((n / m : ℕ) : ℚ) := by
      rw [ramificationDefect_of_ne_zero hm_ne_nat, hdiv]
      ring
    linarith [mul_sum_map_ramificationDefect_eq_intCast n
      (fun x hx ↦ hpos x (List.mem_cons_of_mem m hx))
      (fun x hx ↦ hdvd x (List.mem_cons_of_mem m hx))]

/-- Cleared-denominator integer formulation of Riemann--Hurwitz when every $m_j > 0$ divides $n$. -/
theorem satisfiesRiemannHurwitz_iff_zmod_cleared (g n : ℕ) (σ : FuchsianSignature)
    (hpos : ∀ m ∈ σ.branchPeriods, 0 < m) (hdvd : ∀ m ∈ σ.branchPeriods, m ∣ n) :
    σ.SatisfiesRiemannHurwitz g n ↔
      (2 * (g : ℤ) - 2) = (n : ℤ) * (2 * (σ.orbitGenus : ℤ) - 2) +
        (σ.branchPeriods.map (fun m : ℕ ↦ (n : ℤ) - (n / m : ℕ))).sum := by
  rw [satisfiesRiemannHurwitz_iff, eulerMeasure_def, mul_add,
    mul_sum_map_ramificationDefect_eq_intCast n hpos hdvd, ← @Int.cast_inj ℚ]
  push_cast
  rfl

/-- Hyperelliptic double-cover specialization: `(elementaryTwo b).SatisfiesRiemannHurwitz g 2`
holds if and only if $b = 2g + 2$. -/
theorem satisfiesRiemannHurwitz_elementaryTwo_two_iff (g b : ℕ) :
    (elementaryTwo b).SatisfiesRiemannHurwitz g 2 ↔ b = 2 * g + 2 := by
  rw [satisfiesRiemannHurwitz_iff_zmod_cleared g 2 (elementaryTwo b)
    (fun m hm ↦ by rw [List.eq_of_mem_replicate hm]; decide)
    (fun m hm ↦ by rw [List.eq_of_mem_replicate hm])]
  simp only [orbitGenus_elementaryTwo, branchPeriods_elementaryTwo, Nat.cast_ofNat, Nat.cast_zero,
    mul_zero, zero_sub, List.map_replicate, Nat.reduceDiv, List.sum_replicate, nsmul_eq_mul]
  omega

/-- If $g \ge 2$ and $\sigma$ satisfies Riemann--Hurwitz for $(g, n)$, then $n > 0$. -/
theorem order_pos_of_satisfiesRiemannHurwitz {g n : ℕ} {σ : FuchsianSignature}
    (hg : 2 ≤ g) (hrh : σ.SatisfiesRiemannHurwitz g n) : 0 < n := by
  by_contra! hn0
  have hn : n = 0 := Nat.le_zero.mp hn0
  have hg' : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
  have hrh' := hrh
  rw [satisfiesRiemannHurwitz_iff, hn, Nat.cast_zero, zero_mul] at hrh'
  linarith

/-- If $g \ge 2$ and $\sigma$ satisfies Riemann--Hurwitz for $(g, n)$, then $\sigma$ is
hyperbolic. -/
theorem isHyperbolic_of_satisfiesRiemannHurwitz {g n : ℕ} {σ : FuchsianSignature}
    (hg : 2 ≤ g) (hrh : σ.SatisfiesRiemannHurwitz g n) : σ.IsHyperbolic := by
  rw [isHyperbolic_iff]
  have hn' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast order_pos_of_satisfiesRiemannHurwitz hg hrh
  have hg' : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
  exact pos_of_mul_pos_right (by rw [← hrh]; linarith) (le_of_lt hn')

/-- Hurwitz's $84(g-1)$ automorphism bound: if $g \ge 2$ and $\sigma$ is ordered and satisfies
Riemann--Hurwitz for $(g, n)$, then $n \le 84(g - 1)$. -/
theorem order_le_84_mul_genus_sub_one {g n : ℕ} {σ : FuchsianSignature}
    (hg : 2 ≤ g) [hσ : σ.IsOrdered] (hrh : σ.SatisfiesRiemannHurwitz g n) :
    n ≤ 84 * (g - 1) := by
  let _ := hσ
  have hkey : (n : ℚ) * (2 * (σ.orbitGenus : ℚ) - 2 +
      ((σ.branchPeriods : Multiset ℕ).map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum) =
      2 * (g : ℚ) - 2 := by
    rw [← sum_map_ramificationDefect_eq_multiset, ← eulerMeasure_def]
    exact hrh.symm
  exact TauCeti.card_le_eighty_four_mul_sub_one hg hkey

/-- Equality $n = 84(g - 1)$ holds if and only if $\sigma = (0; [2, 3, 7])$ is the Hurwitz
signature. -/
theorem order_eq_84_mul_genus_sub_one_iff_eq_hurwitz {g n : ℕ} {σ : FuchsianSignature}
    (hg : 2 ≤ g) [σ.IsOrdered] (hrh : σ.SatisfiesRiemannHurwitz g n) :
    n = 84 * (g - 1) ↔ σ = hurwitz := by
  have hcast : ((84 * (g - 1) : ℕ) : ℚ) = 42 * (2 * (g : ℚ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hg)]
    ring
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast order_pos_of_satisfiesRiemannHurwitz hg hrh
  rw [← eulerMeasure_eq_one_div_42_iff_eq_hurwitz]
  refine ⟨fun heq ↦ ?_, fun hmu ↦ ?_⟩
  · have heq_q : (n : ℚ) = 42 * (2 * (g : ℚ) - 2) := by
      rw [← hcast]
      exact_mod_cast heq
    have hrh' : 2 * (g : ℚ) - 2 = (n : ℚ) * σ.eulerMeasure := hrh
    exact mul_left_cancel₀ (ne_of_gt hn_pos) (by linarith)
  · have hrh' : 2 * (g : ℚ) - 2 = (n : ℚ) * σ.eulerMeasure := hrh
    rw [hmu] at hrh'
    exact_mod_cast (by rw [hcast]; linarith : (n : ℚ) = ((84 * (g - 1) : ℕ) : ℚ))

/-- Breuer's large automorphism order predicate $4(g - 1) < n$, formulated over $\mathbb{Z}$ so
that $g = 0$ does not suffer natural-number subtraction clamping. -/
@[expose]
def IsLargeAutomorphismOrder (g n : ℕ) : Prop :=
  4 * ((g : ℤ) - 1) < (n : ℤ)

/-- Unfolding characterization of `PaperLib.FuchsianSignature.IsLargeAutomorphismOrder`. -/
@[simp, grind =]
theorem isLargeAutomorphismOrder_iff (g n : ℕ) :
    IsLargeAutomorphismOrder g n ↔ 4 * ((g : ℤ) - 1) < (n : ℤ) := Iff.rfl

/-- Natural-number characterization of `IsLargeAutomorphismOrder` when $g \ge 1$. -/
theorem isLargeAutomorphismOrder_iff_of_one_le {g n : ℕ} (hg : 1 ≤ g) :
    IsLargeAutomorphismOrder g n ↔ 4 * (g - 1) < n := by
  rw [isLargeAutomorphismOrder_iff]
  have hsub : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := Int.ofNat_sub hg
  rw [← hsub]
  exact_mod_cast Iff.rfl

/-- Decidability of `PaperLib.FuchsianSignature.IsLargeAutomorphismOrder`. -/
instance instDecidableIsLargeAutomorphismOrder (g n : ℕ) :
    Decidable (IsLargeAutomorphismOrder g n) :=
  inferInstanceAs (Decidable (4 * ((g : ℤ) - 1) < (n : ℤ)))

/-- For $g \ge 2$ and $4(g - 1) < n$ satisfying Riemann--Hurwitz with $\sigma$,
$\mu(\sigma) < 1/2$. -/
theorem eulerMeasure_lt_one_half_of_isLargeAutomorphismOrder {g n : ℕ} {σ : FuchsianSignature}
    (hg : 2 ≤ g) (hlarge : IsLargeAutomorphismOrder g n)
    (hrh : σ.SatisfiesRiemannHurwitz g n) : σ.eulerMeasure < 1 / 2 := by
  have hlarge_q : 4 * ((g : ℚ) - 1) < (n : ℚ) := by
    rw [isLargeAutomorphismOrder_iff] at hlarge
    exact_mod_cast hlarge
  have hrh' : 2 * (g : ℚ) - 2 = (n : ℚ) * σ.eulerMeasure := hrh
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast order_pos_of_satisfiesRiemannHurwitz hg hrh
  by_contra! hge
  linarith [mul_le_mul_of_nonneg_left hge (le_of_lt hn_pos)]

/-- Breuer's large-automorphism bound (orbit genus zero): if $g \ge 2$ and $4(g - 1) < n$, then
$\sigma.\mathrm{orbitGenus} = 0$. -/
theorem orbitGenus_eq_zero_of_isLargeAutomorphismOrder {g n : ℕ} {σ : FuchsianSignature}
    (hg : 2 ≤ g) (hlarge : IsLargeAutomorphismOrder g n) [σ.IsOrdered]
    (hrh : σ.SatisfiesRiemannHurwitz g n) : σ.orbitGenus = 0 := by
  by_contra hg_ne
  linarith [one_half_le_eulerMeasure_of_orbitGenus_pos_or_five_le_length
    (isHyperbolic_of_satisfiesRiemannHurwitz hg hrh) (Or.inl (Nat.pos_of_ne_zero hg_ne)),
    eulerMeasure_lt_one_half_of_isLargeAutomorphismOrder hg hlarge hrh]

/-- Breuer's large-automorphism bound ($r \ge 3$): if $g \ge 2$ and $4(g - 1) < n$, then
$3 \le \sigma.\mathrm{branchPeriods}.\mathrm{length}$. -/
theorem three_le_length_branchPeriods_of_isLargeAutomorphismOrder {g n : ℕ}
    {σ : FuchsianSignature} (hg : 2 ≤ g) (hlarge : IsLargeAutomorphismOrder g n) [σ.IsOrdered]
    (hrh : σ.SatisfiesRiemannHurwitz g n) : 3 ≤ σ.branchPeriods.length :=
  three_le_length_of_orbitGenus_eq_zero_of_isHyperbolic
    (isHyperbolic_of_satisfiesRiemannHurwitz hg hrh)
    (orbitGenus_eq_zero_of_isLargeAutomorphismOrder hg hlarge hrh)

/-- Breuer's large-automorphism bound ($r \le 4$): if $g \ge 2$ and $4(g - 1) < n$, then
$\sigma.\mathrm{branchPeriods}.\mathrm{length} \le 4$. -/
theorem length_branchPeriods_le_four_of_isLargeAutomorphismOrder {g n : ℕ}
    {σ : FuchsianSignature} (hg : 2 ≤ g) (hlarge : IsLargeAutomorphismOrder g n) [σ.IsOrdered]
    (hrh : σ.SatisfiesRiemannHurwitz g n) : σ.branchPeriods.length ≤ 4 := by
  by_contra! hr5
  linarith [one_half_le_eulerMeasure_of_orbitGenus_pos_or_five_le_length
    (isHyperbolic_of_satisfiesRiemannHurwitz hg hrh) (Or.inr hr5),
    eulerMeasure_lt_one_half_of_isLargeAutomorphismOrder hg hlarge hrh]

/-- Four-branch genus-zero automorphism bound: if $g \ge 2$ and $\sigma$ is ordered with
$g_0 = 0$ and $r = 4$ satisfying Riemann--Hurwitz for $(g, n)$, then $n \le 12(g - 1)$. -/
theorem order_le_12_mul_genus_sub_one_of_orbitGenus_eq_zero_of_length_eq_four {g n : ℕ}
    {σ : FuchsianSignature} (hg : 2 ≤ g) [σ.IsOrdered]
    (hrh : σ.SatisfiesRiemannHurwitz g n) (hg0 : σ.orbitGenus = 0)
    (hr4 : σ.branchPeriods.length = 4) : n ≤ 12 * (g - 1) := by
  have h6 := one_sixth_le_eulerMeasure_of_orbitGenus_eq_zero_of_length_eq_four
    (isHyperbolic_of_satisfiesRiemannHurwitz hg hrh) hg0 hr4
  have hmul := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg n)
  rw [← hrh] at hmul
  have hcast : ((12 * (g - 1) : ℕ) : ℚ) = 6 * (2 * (g : ℚ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hg)]
    ring
  exact_mod_cast (by rw [hcast]; linarith : (n : ℚ) ≤ ((12 * (g - 1) : ℕ) : ℚ))

end FuchsianSignature

end RiemannHurwitzAndHurwitzBound

section NonVacuityWitnesses

namespace FuchsianSignature

/-- A Fuchsian signature with branch period $1$ is not ordered. -/
theorem not_isOrdered_zero_one : ¬ (⟨0, [1]⟩ : FuchsianSignature).IsOrdered :=
  fun h ↦ absurd (h.two_le_mem 1 (by simp)) (by decide)

/-- The unramified genus-$1$ signature $(1; [])$ is not hyperbolic. -/
theorem not_isHyperbolic_unramified_one : ¬ (unramified 1).IsHyperbolic := by
  rw [isHyperbolic_iff, eulerMeasure_def, unramified_def]
  norm_num

/-- The Hurwitz signature $(0; [2, 3, 7])$ satisfies Riemann--Hurwitz for Macbeath's $(7, 504)$. -/
theorem satisfiesRiemannHurwitz_hurwitz_seven_504 :
    hurwitz.SatisfiesRiemannHurwitz 7 504 := by
  rw [satisfiesRiemannHurwitz_iff, eulerMeasure_hurwitz]
  norm_num

/-- The Hurwitz signature $(0; [2, 3, 7])$ does not satisfy Riemann--Hurwitz for $(2, 504)$. -/
theorem not_satisfiesRiemannHurwitz_hurwitz_two_504 :
    ¬ hurwitz.SatisfiesRiemannHurwitz 2 504 := by
  rw [satisfiesRiemannHurwitz_iff, eulerMeasure_hurwitz]
  norm_num

/-- $(g, n) = (7, 504)$ is a large automorphism order ($504 > 24$). -/
theorem isLargeAutomorphismOrder_seven_504 : IsLargeAutomorphismOrder 7 504 := by
  rw [isLargeAutomorphismOrder_iff]
  decide

/-- $(g, n) = (2, 4)$ is not a large automorphism order. -/
theorem not_isLargeAutomorphismOrder_two_four : ¬ IsLargeAutomorphismOrder 2 4 := by
  rw [isLargeAutomorphismOrder_iff]
  decide

end FuchsianSignature

end NonVacuityWitnesses

end PaperLib
