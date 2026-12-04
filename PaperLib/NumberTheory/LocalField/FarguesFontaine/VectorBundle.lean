/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Rat.Defs
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Adic
public import TauCeti.Analysis.Convex.Sequence.FiniteSlopeMultiset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.TFAE
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector Bundles on the Fargues–Fontaine Curve: Slopes, Polygons, and Frobenius Pullback

Reusable infrastructure for vector bundles on the Fargues–Fontaine curve $X_{F, S}$, building on
the adic Fargues–Fontaine curve `TauCeti.FarguesFontaine.spaXAdicSpace` and convex slope polygons
`TauCeti.FiniteSlopeData`:

1. **Slope bundles and rational invariants (`SlopeBundle`)**: canonical direct-sum slope
   decompositions $\mathcal{E} \cong \bigoplus_{\lambda \in \mathbb{Q}}
   \mathcal{O}(\lambda)^{\oplus m_\lambda}$ with rank $\mathrm{rk}(\mathcal{E}) = \sum_\lambda
   m_\lambda \cdot \lambda.\mathrm{den}$, degree $\deg(\mathcal{E}) = \sum_\lambda m_\lambda \cdot
   \lambda.\mathrm{num}$, rational slope $\mu(\mathcal{E}) = \deg(\mathcal{E}) /
   \mathrm{rk}(\mathcal{E})$ (guarded by $0 < \mathrm{rk}(\mathcal{E})$), semistability
   `IsSemistable`, positive/zero/negative slope parts $\mathcal{E}^{>0}, \mathcal{E}^{=0},
   \mathcal{E}^{<0}, \mathcal{E}^{\ge 0}$, dual $\mathcal{E}^\vee$, twist $\mathcal{E}(n)$, and
   tensor product $\mathcal{E}_1 \otimes \mathcal{E}_2$.
2. **Harder–Narasimhan slope filtration and Newton polygons**: canonical strictly descending
   Harder–Narasimhan filtration $0 = \mathcal{E}_0 \subset \mathcal{E}_1 \subset \cdots \subset
   \mathcal{E}_t = \mathcal{E}$, extremal slopes $\mu_{\min}, \mu_{\max}$, five-way `List.TFAE`
   characterization of semistability, and bridge to `TauCeti.FiniteSlopeData ℚ` for both
   Harder–Narasimhan and Kottwitz–Newton polygons.
3. **Adic Frobenius quotient invariance and Weil-group slope actions**: iterated Frobenius
   invariance $\varphi^n \circ q = q$ of `TauCeti.FarguesFontaine.quotientAdicHom` on
   `spaYAdicSpace`, and Weil-group slope-shift actions `IsWeilSlopeAction` / `weilTwistMulAction`.

Picard $v$-groupoids, two-term complex cohomology, and Banach–Colmez dualizing characters live in
`PaperLib.NumberTheory.LocalField.FarguesFontaine.PicardGroupoid`.

## Main definitions

* `PaperLib.FarguesFontaine.SlopeBundle`, `PaperLib.FarguesFontaine.SlopeBundle.isoclinic`,
  `PaperLib.FarguesFontaine.SlopeBundle.lineBundle`,
  `PaperLib.FarguesFontaine.SlopeBundle.trivial`,
  `PaperLib.FarguesFontaine.SlopeBundle.hnSupport`, `PaperLib.FarguesFontaine.SlopeBundle.rank`,
  `PaperLib.FarguesFontaine.SlopeBundle.degree`, `PaperLib.FarguesFontaine.SlopeBundle.slope`,
  `PaperLib.FarguesFontaine.SlopeBundle.IsSemistable`.
* `PaperLib.FarguesFontaine.SlopeBundle.filterSlopes`,
  `PaperLib.FarguesFontaine.SlopeBundle.posPart`, `PaperLib.FarguesFontaine.SlopeBundle.zeroPart`,
  `PaperLib.FarguesFontaine.SlopeBundle.negPart`,
  `PaperLib.FarguesFontaine.SlopeBundle.nonnegPart`, `PaperLib.FarguesFontaine.SlopeBundle.dual`,
  `PaperLib.FarguesFontaine.SlopeBundle.twist`, `PaperLib.FarguesFontaine.SlopeBundle.tensor`.
* `PaperLib.FarguesFontaine.SlopeBundle.hnSlopesDesc`,
  `PaperLib.FarguesFontaine.SlopeBundle.hnLength`,
  `PaperLib.FarguesFontaine.SlopeBundle.hnSlopeAt`,
  `PaperLib.FarguesFontaine.SlopeBundle.hnGraded`, `PaperLib.FarguesFontaine.SlopeBundle.hnStep`,
  `PaperLib.FarguesFontaine.SlopeBundle.minSlope`, `PaperLib.FarguesFontaine.SlopeBundle.maxSlope`,
  `PaperLib.FarguesFontaine.SlopeBundle.sortedUnitSlopes`,
  `PaperLib.FarguesFontaine.SlopeBundle.hnPolygon`,
  `PaperLib.FarguesFontaine.SlopeBundle.newtonPolygon`.
* `PaperLib.FarguesFontaine.IsWeilSlopeAction`, `PaperLib.FarguesFontaine.weilTwistMulAction`.

## Main results

* `PaperLib.FarguesFontaine.SlopeBundle.directSum_classification`,
  `PaperLib.FarguesFontaine.SlopeBundle.slope_add_bounds`,
  `PaperLib.FarguesFontaine.SlopeBundle.eq_posPart_add_zeroPart_add_negPart`,
  `PaperLib.FarguesFontaine.SlopeBundle.rank_tensor`,
  `PaperLib.FarguesFontaine.SlopeBundle.degree_tensor`,
  `PaperLib.FarguesFontaine.SlopeBundle.slope_tensor`.
* `PaperLib.FarguesFontaine.SlopeBundle.strictAnti_hnSlopeAt`,
  `PaperLib.FarguesFontaine.SlopeBundle.hnStep_length`,
  `PaperLib.FarguesFontaine.SlopeBundle.minSlope_le_slope_le_maxSlope`,
  `PaperLib.FarguesFontaine.SlopeBundle.isSemistable_tfae`,
  `PaperLib.FarguesFontaine.SlopeBundle.sum_slopeMultiset_hnPolygon`,
  `PaperLib.FarguesFontaine.SlopeBundle.sum_slopeMultiset_newtonPolygon`.
* `PaperLib.FarguesFontaine.spaYAdicFrobenius_pow_comp_quotientAdicHom`,
  `PaperLib.FarguesFontaine.IsWeilSlopeAction.slope_smul`,
  `PaperLib.FarguesFontaine.IsWeilSlopeAction.degree_smul`,
  `PaperLib.FarguesFontaine.IsWeilSlopeAction.isSemistable_smul_iff`.

## References

* P. Colmez and J.-M. Fontaine, *Construction des représentations $p$-adiques semi-stables*,
  Invent. Math. 140 (2000), no. 1, 1–43, doi:10.1007/s002220000042.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge $p$-adique*,
  Astérisque 406 (2018), 1–382, doi:10.24033/ast.1056.
* K. Kedlaya, *A $p$-adic local monodromy theorem*, Ann. of Math. (2) 160 (2004), no. 1, 93–184,
  doi:10.4007/annals.2004.160.93.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer-Verlag (1979),
  doi:10.1007/978-1-4757-5673-9.
* J. T. Tate, *$p$-Divisible Groups*, in *Proceedings of a Conference on Local Fields*,
  Springer Berlin (1967), 158–183, doi:10.1007/978-3-642-87942-5_12.
-/

public section

namespace PaperLib.FarguesFontaine

open CategoryTheory TopologicalSpace
open scoped BigOperators

/-! ### Section 1: Slope Bundles, Isoclinic Summands, Rank, Degree, and Rational Slopes -/

/-- Direct-sum slope classification of a vector bundle on the Fargues–Fontaine curve $X_F$:
a finitely supported multiplicity function assigning to each rational slope $\lambda \in \mathbb{Q}$
the multiplicity $m_\lambda \in \mathbb{N}$ of the stable isoclinic summand $\mathcal{O}(\lambda)$
in $\mathcal{E} \cong \bigoplus_\lambda \mathcal{O}(\lambda)^{\oplus m_\lambda}$. -/
@[ext]
structure SlopeBundle where
  /-- Multiplicity of the stable isoclinic summand $\mathcal{O}(\lambda)$ at slope $\lambda$. -/
  multiplicity : ℚ →₀ ℕ

namespace SlopeBundle

noncomputable section

/-- Additive commutative monoid structure on `SlopeBundle` given by direct sum of bundles. -/
instance instAddCommMonoid : AddCommMonoid SlopeBundle where
  zero := ⟨0⟩
  add E₁ E₂ := ⟨E₁.multiplicity + E₂.multiplicity⟩
  add_assoc _ _ _ := SlopeBundle.ext (add_assoc _ _ _)
  zero_add _ := SlopeBundle.ext (zero_add _)
  add_zero _ := SlopeBundle.ext (add_zero _)
  add_comm _ _ := SlopeBundle.ext (add_comm _ _)
  nsmul n E := ⟨n • E.multiplicity⟩
  nsmul_zero _ := SlopeBundle.ext (zero_nsmul _)
  nsmul_succ n _ := SlopeBundle.ext (succ_nsmul _ n)

@[simp, grind =] lemma zero_multiplicity : (0 : SlopeBundle).multiplicity = 0 := rfl
@[simp, grind =] lemma add_multiplicity (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).multiplicity = E₁.multiplicity + E₂.multiplicity := rfl
@[simp, grind =] lemma nsmul_multiplicity (n : ℕ) (E : SlopeBundle) :
    (n • E).multiplicity = n • E.multiplicity := rfl

@[simp, grind =] lemma sum_multiplicity {ι : Type*} (s : Finset ι) (f : ι → SlopeBundle) :
    (∑ i ∈ s, f i).multiplicity = ∑ i ∈ s, (f i).multiplicity := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The isoclinic vector bundle $\mathcal{O}(\lambda)^{\oplus n}$ of slope $\lambda \in \mathbb{Q}$
and multiplicity $n \in \mathbb{N}$. -/
@[expose]
def isoclinic (lam : ℚ) (n : ℕ := 1) : SlopeBundle :=
  ⟨Finsupp.single lam n⟩

/-- Definitional unfolding of `SlopeBundle.isoclinic`. -/
lemma isoclinic_def (lam : ℚ) (n : ℕ) : isoclinic lam n = ⟨Finsupp.single lam n⟩ := rfl

@[simp, grind =] lemma isoclinic_multiplicity (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).multiplicity = Finsupp.single lam n := rfl

@[simp, grind =] lemma isoclinic_zero (lam : ℚ) : isoclinic lam 0 = 0 :=
  SlopeBundle.ext (Finsupp.single_zero lam)

lemma isoclinic_add (lam : ℚ) (m n : ℕ) :
    isoclinic lam (m + n) = isoclinic lam m + isoclinic lam n :=
  SlopeBundle.ext (Finsupp.single_add lam m n)

/-- The line bundle $\mathcal{O}(d)$ of integer degree $d \in \mathbb{Z}$. -/
@[expose]
def lineBundle (d : ℤ) : SlopeBundle := isoclinic (d : ℚ) 1

/-- Definitional unfolding of `SlopeBundle.lineBundle`. -/
lemma lineBundle_def (d : ℤ) : lineBundle d = isoclinic (d : ℚ) 1 := rfl

/-- The trivial vector bundle $\mathcal{O}_{X_F}^{\oplus r}$ of rank $r$. -/
@[expose]
def trivial (r : ℕ) : SlopeBundle := isoclinic 0 r

/-- Definitional unfolding of `SlopeBundle.trivial`. -/
lemma trivial_def (r : ℕ) : trivial r = isoclinic 0 r := rfl

/-- The finite set $\mathrm{HN}(\mathcal{E}) \subseteq \mathbb{Q}$ of distinct Harder–Narasimhan
slopes occurring in $\mathcal{E}$. -/
@[expose]
def hnSupport (E : SlopeBundle) : Finset ℚ := E.multiplicity.support

/-- Definitional unfolding of `SlopeBundle.hnSupport`. -/
lemma hnSupport_def (E : SlopeBundle) : E.hnSupport = E.multiplicity.support := rfl

@[simp, grind =] lemma mem_hnSupport_iff {E : SlopeBundle} {lam : ℚ} :
    lam ∈ E.hnSupport ↔ E.multiplicity lam ≠ 0 :=
  Finsupp.mem_support_iff

@[simp, grind =] lemma hnSupport_zero : (0 : SlopeBundle).hnSupport = ∅ := by
  rw [hnSupport_def, zero_multiplicity, Finsupp.support_zero]

lemma hnSupport_eq_empty_iff {E : SlopeBundle} : E.hnSupport = ∅ ↔ E = 0 := by
  rw [hnSupport_def, Finsupp.support_eq_empty, SlopeBundle.ext_iff, zero_multiplicity]

lemma hnSupport_nonempty_iff {E : SlopeBundle} : E.hnSupport.Nonempty ↔ E ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, hnSupport_eq_empty_iff]

lemma hnSupport_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).hnSupport = E₁.hnSupport ∪ E₂.hnSupport := by
  ext lam
  simp only [mem_hnSupport_iff, add_multiplicity, Finsupp.coe_add, Pi.add_apply,
    Finset.mem_union, ne_eq, Nat.add_eq_zero_iff, not_and_or]

@[simp, grind =] lemma hnSupport_isoclinic {lam : ℚ} {n : ℕ} (hn : n ≠ 0) :
    (isoclinic lam n).hnSupport = {lam} := by
  rw [hnSupport_def, isoclinic_multiplicity, Finsupp.support_single lam hn]

/-- Direct-sum classification: every `SlopeBundle` equals the finite sum of its isoclinic
components
$\bigoplus_{\lambda \in \mathrm{HN}(\mathcal{E})} \mathcal{O}(\lambda)^{\oplus m_\lambda}$. -/
theorem directSum_classification (E : SlopeBundle) :
    E = ∑ lam ∈ E.hnSupport, isoclinic lam (E.multiplicity lam) := by
  apply SlopeBundle.ext
  rw [sum_multiplicity, hnSupport_def]
  simpa [isoclinic_multiplicity, Finsupp.sum] using (Finsupp.sum_single E.multiplicity).symm

/-- The rank $\mathrm{rk}(\mathcal{E}) = \sum_\lambda m_\lambda \cdot \lambda.\mathrm{den}$
of a vector bundle on the Fargues–Fontaine curve. -/
@[expose]
def rank (E : SlopeBundle) : ℕ :=
  E.multiplicity.sum fun lam m ↦ m * lam.den

/-- Definitional unfolding of `SlopeBundle.rank`. -/
lemma rank_def (E : SlopeBundle) :
    E.rank = E.multiplicity.sum fun lam m ↦ m * lam.den := rfl

@[simp, grind =] lemma rank_zero : (0 : SlopeBundle).rank = 0 := by
  simp [rank_def]

@[simp, grind =] lemma rank_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).rank = E₁.rank + E₂.rank := by
  simp only [rank_def, add_multiplicity]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =] lemma rank_sum {ι : Type*} (s : Finset ι) (f : ι → SlopeBundle) :
    (∑ i ∈ s, f i).rank = ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] lemma rank_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).rank = n * lam.den := by
  rw [rank_def, isoclinic_multiplicity, Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =] lemma rank_lineBundle (d : ℤ) : (lineBundle d).rank = 1 := by
  simp [lineBundle_def]

@[simp, grind =] lemma rank_trivial (r : ℕ) : (trivial r).rank = r := by
  simp [trivial_def]

/-- A vector bundle has rank zero if and only if it is the zero bundle. -/
@[simp, grind =] theorem rank_eq_zero_iff {E : SlopeBundle} : E.rank = 0 ↔ E = 0 := by
  constructor
  · intro h
    rw [rank_def, Finsupp.sum, Finset.sum_eq_zero_iff] at h
    apply SlopeBundle.ext
    ext lam
    by_contra hne
    have hmem : lam ∈ E.multiplicity.support := Finsupp.mem_support_iff.mpr hne
    have hmul := h lam hmem
    rcases Nat.mul_eq_zero.mp hmul with hm | hden
    · exact hne hm
    · exact lam.den_nz hden
  · rintro rfl; simp

/-- A vector bundle has strictly positive rank if and only if it is nonzero. -/
theorem rank_pos_iff {E : SlopeBundle} : 0 < E.rank ↔ E ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, rank_eq_zero_iff]

/-- The degree $\deg(\mathcal{E}) = \sum_\lambda m_\lambda \cdot \lambda.\mathrm{num}$
of a vector bundle on the Fargues–Fontaine curve. -/
@[expose]
def degree (E : SlopeBundle) : ℤ :=
  E.multiplicity.sum fun lam m ↦ (m : ℤ) * lam.num

/-- Definitional unfolding of `SlopeBundle.degree`. -/
lemma degree_def (E : SlopeBundle) :
    E.degree = E.multiplicity.sum fun lam m ↦ (m : ℤ) * lam.num := rfl

@[simp, grind =] lemma degree_zero : (0 : SlopeBundle).degree = 0 := by
  simp [degree_def]

@[simp, grind =] lemma degree_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).degree = E₁.degree + E₂.degree := by
  simp only [degree_def, add_multiplicity]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ a b ↦ by push_cast; ring)

@[simp, grind =] lemma degree_sum {ι : Type*} (s : Finset ι) (f : ι → SlopeBundle) :
    (∑ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] lemma degree_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).degree = (n : ℤ) * lam.num := by
  rw [degree_def, isoclinic_multiplicity, Finsupp.sum_single_index (by simp)]

@[simp, grind =] lemma degree_lineBundle (d : ℤ) : (lineBundle d).degree = d := by
  simp [lineBundle_def]

@[simp, grind =] lemma degree_trivial (r : ℕ) : (trivial r).degree = 0 := by
  simp [trivial_def]

/-- The degree equals the weighted sum of slopes $\sum_\lambda m_\lambda \lambda.\mathrm{den}
\cdot \lambda$ in $\mathbb{Q}$. -/
theorem degree_cast_eq_sum_mul_slope (E : SlopeBundle) :
    (E.degree : ℚ) = ∑ lam ∈ E.hnSupport, ((E.multiplicity lam * lam.den : ℕ) : ℚ) * lam := by
  rw [degree_def, Finsupp.sum, hnSupport_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  push_cast
  rw [mul_assoc, Rat.den_mul_eq_num]

/-- The rational slope $\mu(\mathcal{E}) = \deg(\mathcal{E}) / \mathrm{rk}(\mathcal{E}) \in
\mathbb{Q}$. Meaningful when $0 < \mathrm{rk}(\mathcal{E})$; all slope theorems carry an explicit
rank-positivity guard. -/
@[expose]
def slope (E : SlopeBundle) : ℚ :=
  (E.degree : ℚ) / (E.rank : ℚ)

/-- Definitional unfolding of `SlopeBundle.slope`. -/
lemma slope_def (E : SlopeBundle) : E.slope = (E.degree : ℚ) / (E.rank : ℚ) := rfl

/-- Clearing the denominator of $\mu(\mathcal{E})$ under the rank-positivity guard
$0 < \mathrm{rk}(\mathcal{E})$. -/
theorem slope_mul_rank {E : SlopeBundle} (hE : 0 < E.rank) :
    E.slope * (E.rank : ℚ) = (E.degree : ℚ) := by
  rw [slope_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hE.ne')]

/-- The isoclinic bundle $\mathcal{O}(\lambda)^{\oplus n}$ ($n > 0$) has slope $\lambda$. -/
@[simp, grind =] theorem slope_isoclinic (lam : ℚ) {n : ℕ} (hn : 0 < n) :
    (isoclinic lam n).slope = lam := by
  rw [slope_def, degree_isoclinic, rank_isoclinic]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  rw [mul_div_mul_left _ _ hn', Rat.num_div_den]

@[simp, grind =] theorem slope_lineBundle (d : ℤ) : (lineBundle d).slope = (d : ℚ) :=
  slope_isoclinic (d : ℚ) Nat.one_pos

@[simp, grind =] theorem slope_trivial {r : ℕ} (hr : 0 < r) : (trivial r).slope = 0 :=
  slope_isoclinic 0 hr

/-- Cross-multiplied slope inequality for nonzero bundles. -/
theorem slope_le_iff {E₁ E₂ : SlopeBundle} (h₁ : 0 < E₁.rank) (h₂ : 0 < E₂.rank) :
    E₁.slope ≤ E₂.slope ↔ E₁.degree * (E₂.rank : ℤ) ≤ E₂.degree * (E₁.rank : ℤ) := by
  rw [slope_def, slope_def, div_le_div_iff₀ (Nat.cast_pos.mpr h₁) (Nat.cast_pos.mpr h₂)]
  exact_mod_cast Iff.rfl

/-- Slope seesaw inequality for direct sums: for nonzero bundles $\mathcal{E}_1, \mathcal{E}_2$,
$\min(\mu(\mathcal{E}_1), \mu(\mathcal{E}_2)) \le \mu(\mathcal{E}_1 \oplus \mathcal{E}_2)
\le \max(\mu(\mathcal{E}_1), \mu(\mathcal{E}_2))$. -/
theorem slope_add_bounds {E₁ E₂ : SlopeBundle} (h₁ : 0 < E₁.rank) (h₂ : 0 < E₂.rank) :
    min E₁.slope E₂.slope ≤ (E₁ + E₂).slope ∧ (E₁ + E₂).slope ≤ max E₁.slope E₂.slope := by
  have hr₁ : (0 : ℚ) < E₁.rank := Nat.cast_pos.mpr h₁
  have hr₂ : (0 : ℚ) < E₂.rank := Nat.cast_pos.mpr h₂
  have hr12 : (0 : ℚ) < (E₁ + E₂).rank := by rw [rank_add]; push_cast; linarith
  have hd₁ : (E₁.degree : ℚ) = E₁.slope * E₁.rank := (slope_mul_rank h₁).symm
  have hd₂ : (E₂.degree : ℚ) = E₂.slope * E₂.rank := (slope_mul_rank h₂).symm
  constructor
  · rw [slope_def (E₁ + E₂), le_div_iff₀ hr12, degree_add, rank_add]
    push_cast
    rw [hd₁, hd₂]
    nlinarith [min_le_left E₁.slope E₂.slope, min_le_right E₁.slope E₂.slope]
  · rw [slope_def (E₁ + E₂), div_le_iff₀ hr12, degree_add, rank_add]
    push_cast
    rw [hd₁, hd₂]
    nlinarith [le_max_left E₁.slope E₂.slope, le_max_right E₁.slope E₂.slope]

/-- Exact seesaw equivalence for a direct sum of nonzero bundles. -/
theorem slope_le_add_iff {E₁ E₂ : SlopeBundle} (h₁ : 0 < E₁.rank) (h₂ : 0 < E₂.rank) :
    E₁.slope ≤ (E₁ + E₂).slope ↔ E₁.slope ≤ E₂.slope := by
  have h12 : 0 < (E₁ + E₂).rank := by rw [rank_add]; omega
  rw [slope_le_iff h₁ h12, slope_le_iff h₁ h₂, rank_add, degree_add]
  push_cast
  constructor <;> intro h <;> linarith

/-- Semistability of a Fargues–Fontaine vector bundle: nonzero and all Harder–Narasimhan slopes
coincide. -/
@[expose]
def IsSemistable (E : SlopeBundle) : Prop :=
  E ≠ 0 ∧ ∀ lam₁ ∈ E.hnSupport, ∀ lam₂ ∈ E.hnSupport, lam₁ = lam₂

/-- Definitional unfolding of `SlopeBundle.IsSemistable`. -/
lemma isSemistable_def (E : SlopeBundle) :
    E.IsSemistable = (E ≠ 0 ∧ ∀ lam₁ ∈ E.hnSupport, ∀ lam₂ ∈ E.hnSupport, lam₁ = lam₂) := rfl

/-- Characterization of `SlopeBundle.IsSemistable`. -/
@[grind =] lemma isSemistable_iff {E : SlopeBundle} :
    E.IsSemistable ↔ E ≠ 0 ∧ ∀ lam₁ ∈ E.hnSupport, ∀ lam₂ ∈ E.hnSupport, lam₁ = lam₂ := Iff.rfl

@[simp] lemma not_isSemistable_zero : ¬ (0 : SlopeBundle).IsSemistable :=
  fun h ↦ h.1 rfl

/-- A bundle is semistable if and only if it is isoclinic $\mathcal{O}(\lambda)^{\oplus n}$ for
some $\lambda \in \mathbb{Q}$ and $n > 0$. -/
theorem isSemistable_iff_exists_isoclinic {E : SlopeBundle} :
    E.IsSemistable ↔ ∃ lam : ℚ, ∃ n : ℕ, 0 < n ∧ E = isoclinic lam n := by
  constructor
  · rintro ⟨hne, hsame⟩
    obtain ⟨lam, hlam⟩ := hnSupport_nonempty_iff.mpr hne
    refine ⟨lam, E.multiplicity lam, Nat.pos_of_ne_zero (mem_hnSupport_iff.mp hlam), ?_⟩
    have hsupp : E.hnSupport = {lam} := by
      ext mu
      simp only [Finset.mem_singleton]
      exact ⟨fun hmu ↦ hsame mu hmu lam hlam, fun h ↦ h ▸ hlam⟩
    calc E = ∑ mu ∈ E.hnSupport, isoclinic mu (E.multiplicity mu) := directSum_classification E
      _ = isoclinic lam (E.multiplicity lam) := by rw [hsupp, Finset.sum_singleton]
  · rintro ⟨lam, n, hn, rfl⟩
    refine ⟨fun h ↦ ?_, fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
    · have h0 : (isoclinic lam n).rank = 0 := by rw [h, rank_zero]
      rw [rank_isoclinic] at h0
      exact (mul_ne_zero hn.ne' lam.den_nz) h0
    · rw [hnSupport_isoclinic hn.ne', Finset.mem_singleton] at hl₁ hl₂
      exact hl₁.trans hl₂.symm

@[simp, grind =] theorem isSemistable_isoclinic_iff {lam : ℚ} {n : ℕ} :
    (isoclinic lam n).IsSemistable ↔ 0 < n := by
  constructor
  · intro h
    by_contra hle
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
    rw [hn0, isoclinic_zero] at h
    exact not_isSemistable_zero h
  · intro hn
    exact isSemistable_iff_exists_isoclinic.mpr ⟨lam, n, hn, rfl⟩

@[simp] theorem isSemistable_lineBundle (d : ℤ) : (lineBundle d).IsSemistable :=
  isSemistable_isoclinic_iff.mpr Nat.one_pos

theorem slope_eq_of_isSemistable_mem {E : SlopeBundle} (hE : E.IsSemistable) {lam : ℚ}
    (hlam : lam ∈ E.hnSupport) : E.slope = lam := by
  obtain ⟨mu, n, hn, rfl⟩ := isSemistable_iff_exists_isoclinic.mp hE
  rw [hnSupport_isoclinic hn.ne', Finset.mem_singleton] at hlam
  subst hlam
  exact slope_isoclinic _ hn

/-! ### Section 2: Slope-Sign Decomposition, Dual, Twist, and Tensor Product -/

/-- Filtering the slope summands of `E` by a decidable predicate `p` on $\mathbb{Q}$. -/
@[expose]
def filterSlopes (p : ℚ → Prop) [DecidablePred p] (E : SlopeBundle) : SlopeBundle :=
  ⟨E.multiplicity.filter p⟩

/-- Definitional unfolding of `SlopeBundle.filterSlopes`. -/
lemma filterSlopes_def (p : ℚ → Prop) [DecidablePred p] (E : SlopeBundle) :
    E.filterSlopes p = ⟨E.multiplicity.filter p⟩ := rfl

@[simp, grind =] lemma filterSlopes_multiplicity (p : ℚ → Prop) [DecidablePred p]
    (E : SlopeBundle) (lam : ℚ) :
    (E.filterSlopes p).multiplicity lam = if p lam then E.multiplicity lam else 0 :=
  Finsupp.filter_apply p E.multiplicity lam

@[grind =] lemma mem_hnSupport_filterSlopes_iff (p : ℚ → Prop) [DecidablePred p]
    (E : SlopeBundle) (lam : ℚ) :
    lam ∈ (E.filterSlopes p).hnSupport ↔ p lam ∧ lam ∈ E.hnSupport := by
  simp only [mem_hnSupport_iff, filterSlopes_multiplicity]
  split_ifs with hp <;> simp [hp]

@[simp, grind =] lemma filterSlopes_zero (p : ℚ → Prop) [DecidablePred p] :
    (0 : SlopeBundle).filterSlopes p = 0 := by
  apply SlopeBundle.ext; ext lam
  simp [filterSlopes_multiplicity]

@[simp, grind =] lemma filterSlopes_add (p : ℚ → Prop) [DecidablePred p] (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).filterSlopes p = E₁.filterSlopes p + E₂.filterSlopes p := by
  apply SlopeBundle.ext; ext lam
  simp only [filterSlopes_multiplicity, add_multiplicity, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> simp

lemma filterSlopes_isoclinic (p : ℚ → Prop) [DecidablePred p] (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).filterSlopes p = if p lam then isoclinic lam n else 0 := by
  by_cases hp : p lam
  · simp only [hp, ↓reduceIte]
    apply SlopeBundle.ext; ext mu
    by_cases h : lam = mu
    · subst h; simp [hp]
    · simp [h]
  · simp only [hp, ↓reduceIte]
    apply SlopeBundle.ext; ext mu
    by_cases h : lam = mu
    · subst h; simp [hp]
    · simp [h]

lemma filterSlopes_eq_self_iff (p : ℚ → Prop) [DecidablePred p] {E : SlopeBundle} :
    E.filterSlopes p = E ↔ ∀ lam ∈ E.hnSupport, p lam := by
  constructor
  · intro h lam hlam
    rw [← h] at hlam
    exact ((mem_hnSupport_filterSlopes_iff p E lam).mp hlam).1
  · intro hp
    apply SlopeBundle.ext; ext lam
    simp only [filterSlopes_multiplicity]
    split_ifs with h
    · rfl
    · symm
      by_contra hne
      exact h (hp lam (mem_hnSupport_iff.mpr hne))

lemma filterSlopes_eq_zero_iff (p : ℚ → Prop) [DecidablePred p] {E : SlopeBundle} :
    E.filterSlopes p = 0 ↔ ∀ lam ∈ E.hnSupport, ¬ p lam := by
  rw [← hnSupport_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_hnSupport_filterSlopes_iff, not_and]
  exact ⟨fun h lam hlam hp ↦ h lam hp hlam, fun h lam hp hlam ↦ h lam hlam hp⟩

/-- Strictly positive slope part $\mathcal{E}^{>0}$. -/
@[expose]
def posPart (E : SlopeBundle) : SlopeBundle := E.filterSlopes (0 < ·)

/-- Zero slope part $\mathcal{E}^{=0}$. -/
@[expose]
def zeroPart (E : SlopeBundle) : SlopeBundle := E.filterSlopes (· = 0)

/-- Strictly negative slope part $\mathcal{E}^{<0}$. -/
@[expose]
def negPart (E : SlopeBundle) : SlopeBundle := E.filterSlopes (· < 0)

/-- Nonnegative slope part $\mathcal{E}^{\ge 0}$. -/
@[expose]
def nonnegPart (E : SlopeBundle) : SlopeBundle := E.filterSlopes (0 ≤ ·)

lemma posPart_def (E : SlopeBundle) : E.posPart = E.filterSlopes (0 < ·) := rfl
lemma zeroPart_def (E : SlopeBundle) : E.zeroPart = E.filterSlopes (· = 0) := rfl
lemma negPart_def (E : SlopeBundle) : E.negPart = E.filterSlopes (· < 0) := rfl
lemma nonnegPart_def (E : SlopeBundle) : E.nonnegPart = E.filterSlopes (0 ≤ ·) := rfl

@[simp, grind =] lemma posPart_zero : (0 : SlopeBundle).posPart = 0 := filterSlopes_zero _
@[simp, grind =] lemma zeroPart_zero : (0 : SlopeBundle).zeroPart = 0 := filterSlopes_zero _
@[simp, grind =] lemma negPart_zero : (0 : SlopeBundle).negPart = 0 := filterSlopes_zero _
@[simp, grind =] lemma nonnegPart_zero : (0 : SlopeBundle).nonnegPart = 0 := filterSlopes_zero _

@[simp, grind =] lemma posPart_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).posPart = E₁.posPart + E₂.posPart := filterSlopes_add _ E₁ E₂

@[simp, grind =] lemma zeroPart_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).zeroPart = E₁.zeroPart + E₂.zeroPart := filterSlopes_add _ E₁ E₂

@[simp, grind =] lemma negPart_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).negPart = E₁.negPart + E₂.negPart := filterSlopes_add _ E₁ E₂

@[simp, grind =] lemma nonnegPart_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).nonnegPart = E₁.nonnegPart + E₂.nonnegPart := filterSlopes_add _ E₁ E₂

lemma posPart_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).posPart = if 0 < lam then isoclinic lam n else 0 :=
  filterSlopes_isoclinic _ lam n

lemma zeroPart_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).zeroPart = if lam = 0 then isoclinic lam n else 0 :=
  filterSlopes_isoclinic _ lam n

lemma negPart_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).negPart = if lam < 0 then isoclinic lam n else 0 :=
  filterSlopes_isoclinic _ lam n

lemma nonnegPart_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).nonnegPart = if 0 ≤ lam then isoclinic lam n else 0 :=
  filterSlopes_isoclinic _ lam n

@[grind =] lemma mem_hnSupport_posPart_iff {E : SlopeBundle} {lam : ℚ} :
    lam ∈ E.posPart.hnSupport ↔ 0 < lam ∧ lam ∈ E.hnSupport :=
  mem_hnSupport_filterSlopes_iff (0 < ·) E lam

@[grind =] lemma mem_hnSupport_zeroPart_iff {E : SlopeBundle} {lam : ℚ} :
    lam ∈ E.zeroPart.hnSupport ↔ lam = 0 ∧ lam ∈ E.hnSupport :=
  mem_hnSupport_filterSlopes_iff (· = 0) E lam

@[grind =] lemma mem_hnSupport_negPart_iff {E : SlopeBundle} {lam : ℚ} :
    lam ∈ E.negPart.hnSupport ↔ lam < 0 ∧ lam ∈ E.hnSupport :=
  mem_hnSupport_filterSlopes_iff (· < 0) E lam

@[grind =] lemma mem_hnSupport_nonnegPart_iff {E : SlopeBundle} {lam : ℚ} :
    lam ∈ E.nonnegPart.hnSupport ↔ 0 ≤ lam ∧ lam ∈ E.hnSupport :=
  mem_hnSupport_filterSlopes_iff (0 ≤ ·) E lam

/-- Decomposition $\mathcal{E}^{\ge 0} = \mathcal{E}^{>0} \oplus \mathcal{E}^{=0}$. -/
theorem nonnegPart_eq_posPart_add_zeroPart (E : SlopeBundle) :
    E.nonnegPart = E.posPart + E.zeroPart := by
  apply SlopeBundle.ext; ext lam
  simp only [nonnegPart_def, posPart_def, zeroPart_def, add_multiplicity, Finsupp.coe_add,
    Pi.add_apply, filterSlopes_multiplicity]
  rcases lt_trichotomy lam 0 with h | rfl | h
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne]
  · simp
  · simp [h, h.le, h.ne']

/-- Canonical slope-sign decomposition
$\mathcal{E} = \mathcal{E}^{\ge 0} \oplus \mathcal{E}^{<0}$. -/
theorem eq_nonnegPart_add_negPart (E : SlopeBundle) :
    E = E.nonnegPart + E.negPart := by
  apply SlopeBundle.ext; ext lam
  simp only [nonnegPart_def, negPart_def, add_multiplicity, Finsupp.coe_add, Pi.add_apply,
    filterSlopes_multiplicity]
  by_cases h : 0 ≤ lam
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- Canonical three-part slope decomposition
$\mathcal{E} = \mathcal{E}^{>0} \oplus \mathcal{E}^{=0} \oplus \mathcal{E}^{<0}$. -/
theorem eq_posPart_add_zeroPart_add_negPart (E : SlopeBundle) :
    E = E.posPart + E.zeroPart + E.negPart := by
  rw [← nonnegPart_eq_posPart_add_zeroPart, ← eq_nonnegPart_add_negPart]

theorem rank_eq_posPart_add_zeroPart_add_negPart (E : SlopeBundle) :
    E.rank = E.posPart.rank + E.zeroPart.rank + E.negPart.rank := by
  conv_lhs => rw [eq_posPart_add_zeroPart_add_negPart E]
  simp

theorem degree_eq_posPart_add_zeroPart_add_negPart (E : SlopeBundle) :
    E.degree = E.posPart.degree + E.zeroPart.degree + E.negPart.degree := by
  conv_lhs => rw [eq_posPart_add_zeroPart_add_negPart E]
  simp

@[simp, grind =] theorem degree_zeroPart (E : SlopeBundle) : E.zeroPart.degree = 0 := by
  rw [degree_def, Finsupp.sum]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  have h0 : lam = 0 := (mem_hnSupport_filterSlopes_iff (· = 0) E lam).mp hlam |>.1
  subst h0
  simp

theorem degree_eq_posPart_add_negPart (E : SlopeBundle) :
    E.degree = E.posPart.degree + E.negPart.degree := by
  rw [degree_eq_posPart_add_zeroPart_add_negPart, degree_zeroPart, add_zero]

theorem degree_posPart_nonneg (E : SlopeBundle) : 0 ≤ E.posPart.degree := by
  rw [degree_def, Finsupp.sum]
  refine Finset.sum_nonneg fun lam hlam ↦ ?_
  have hpos : 0 < lam := (mem_hnSupport_filterSlopes_iff (0 < ·) E lam).mp hlam |>.1
  exact mul_nonneg (Nat.cast_nonneg _) (Rat.num_pos.mpr hpos).le

theorem degree_negPart_nonpos (E : SlopeBundle) : E.negPart.degree ≤ 0 := by
  rw [degree_def, Finsupp.sum]
  refine Finset.sum_nonpos fun lam hlam ↦ ?_
  have hneg : lam < 0 := (mem_hnSupport_filterSlopes_iff (· < 0) E lam).mp hlam |>.1
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Rat.num_neg.mpr hneg).le

/-- Dual bundle $\mathcal{E}^\vee$, obtained by negating all Harder–Narasimhan slopes. -/
@[expose]
def dual (E : SlopeBundle) : SlopeBundle :=
  ⟨E.multiplicity.mapDomain Neg.neg⟩

/-- Definitional unfolding of `SlopeBundle.dual`. -/
lemma dual_def (E : SlopeBundle) : E.dual = ⟨E.multiplicity.mapDomain Neg.neg⟩ := rfl

@[simp, grind =] lemma dual_zero : (0 : SlopeBundle).dual = 0 :=
  SlopeBundle.ext (by rw [dual_def, zero_multiplicity, Finsupp.mapDomain_zero])

@[simp, grind =] lemma dual_add (E₁ E₂ : SlopeBundle) :
    (E₁ + E₂).dual = E₁.dual + E₂.dual :=
  SlopeBundle.ext Finsupp.mapDomain_add

@[simp, grind =] lemma dual_isoclinic (lam : ℚ) (n : ℕ) :
    (isoclinic lam n).dual = isoclinic (-lam) n :=
  SlopeBundle.ext Finsupp.mapDomain_single

@[simp, grind =] lemma dual_dual (E : SlopeBundle) : E.dual.dual = E := by
  apply SlopeBundle.ext
  rw [dual_def, dual_def, ← Finsupp.mapDomain_comp]
  have h : (Neg.neg : ℚ → ℚ) ∘ Neg.neg = id := funext neg_neg
  rw [h, Finsupp.mapDomain_id]

@[simp, grind =] theorem rank_dual (E : SlopeBundle) : E.dual.rank = E.rank := by
  rw [rank_def, dual_def, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ add_mul _ _ _), rank_def]
  exact Finsupp.sum_congr fun lam _ ↦ by simp

@[simp, grind =] theorem degree_dual (E : SlopeBundle) : E.dual.degree = -E.degree := by
  rw [degree_def, dual_def, Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
    (fun _ a b ↦ by push_cast; ring), degree_def, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  simp

theorem slope_dual {E : SlopeBundle} : E.dual.slope = -E.slope := by
  rw [slope_def, slope_def, degree_dual, rank_dual, Int.cast_neg, neg_div]

private lemma rat_add_intCast_num (lam : ℚ) (n : ℤ) :
    (lam + (n : ℚ)).num = lam.num + n * (lam.den : ℤ) := by
  have hq : ((lam + (n : ℚ)).num : ℚ) = ((lam.num + n * (lam.den : ℤ) : ℤ) : ℚ) := by
    have h1 := Rat.mul_den_eq_num (lam + (n : ℚ))
    rw [Rat.add_intCast_den, add_mul, Rat.mul_den_eq_num] at h1
    push_cast
    linarith
  exact_mod_cast hq

/-- Twisting a bundle by $\mathcal{O}(n)$ ($n \in \mathbb{Z}$), shifting every slope by $+n$. -/
@[expose]
def twist (E : SlopeBundle) (n : ℤ) : SlopeBundle :=
  ⟨E.multiplicity.mapDomain (· + (n : ℚ))⟩

/-- Definitional unfolding of `SlopeBundle.twist`. -/
lemma twist_def (E : SlopeBundle) (n : ℤ) :
    E.twist n = ⟨E.multiplicity.mapDomain (· + (n : ℚ))⟩ := rfl

@[simp, grind =] lemma twist_zero_bundle (n : ℤ) : (0 : SlopeBundle).twist n = 0 :=
  SlopeBundle.ext (by rw [twist_def, zero_multiplicity, Finsupp.mapDomain_zero])

@[simp, grind =] lemma twist_zero (E : SlopeBundle) : E.twist 0 = E := by
  apply SlopeBundle.ext
  have h : (fun x : ℚ ↦ x + ((0 : ℤ) : ℚ)) = id := by funext x; simp
  rw [twist_def, h, Finsupp.mapDomain_id]

@[simp, grind =] lemma twist_add_bundle (E₁ E₂ : SlopeBundle) (n : ℤ) :
    (E₁ + E₂).twist n = E₁.twist n + E₂.twist n :=
  SlopeBundle.ext Finsupp.mapDomain_add

@[simp, grind =] lemma twist_isoclinic (lam : ℚ) (m : ℕ) (n : ℤ) :
    (isoclinic lam m).twist n = isoclinic (lam + n) m :=
  SlopeBundle.ext Finsupp.mapDomain_single

theorem twist_twist (E : SlopeBundle) (m n : ℤ) :
    (E.twist m).twist n = E.twist (m + n) := by
  apply SlopeBundle.ext
  rw [twist_def, twist_def, twist_def, ← Finsupp.mapDomain_comp]
  have h : (fun x : ℚ ↦ x + (n : ℚ)) ∘ (fun x : ℚ ↦ x + (m : ℚ)) =
      fun x : ℚ ↦ x + ((m + n : ℤ) : ℚ) := by
    funext lam
    simp only [Function.comp_apply, Int.cast_add]
    ring
  rw [h]

@[simp, grind =] theorem rank_twist (E : SlopeBundle) (n : ℤ) : (E.twist n).rank = E.rank := by
  rw [rank_def, twist_def, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ add_mul _ _ _), rank_def]
  exact Finsupp.sum_congr fun lam _ ↦ by rw [Rat.add_intCast_den]

@[simp, grind =] theorem degree_twist (E : SlopeBundle) (n : ℤ) :
    (E.twist n).degree = E.degree + n * (E.rank : ℤ) := by
  rw [degree_def, twist_def, Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
    (fun _ a b ↦ by push_cast; ring), degree_def, rank_def, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [rat_add_intCast_num]
  ring

theorem slope_twist {E : SlopeBundle} (hE : 0 < E.rank) (n : ℤ) :
    (E.twist n).slope = E.slope + (n : ℚ) := by
  have hr : (E.rank : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  rw [slope_def, slope_def, degree_twist, rank_twist]
  push_cast
  field_simp [hr]

theorem isSemistable_twist_iff {E : SlopeBundle} (n : ℤ) :
    (E.twist n).IsSemistable ↔ E.IsSemistable := by
  constructor
  · intro h
    obtain ⟨lam, m, hm, hEq⟩ := isSemistable_iff_exists_isoclinic.mp h
    have hback : E = isoclinic (lam + (-n : ℤ)) m := by
      have := congrArg (fun F ↦ F.twist (-n)) hEq
      simpa [twist_twist, twist_isoclinic] using this
    exact isSemistable_iff_exists_isoclinic.mpr ⟨lam + (-n : ℤ), m, hm, hback⟩
  · intro h
    obtain ⟨lam, m, hm, rfl⟩ := isSemistable_iff_exists_isoclinic.mp h
    rw [twist_isoclinic]
    exact isSemistable_isoclinic_iff.mpr hm

/-- Tensor product $\mathcal{E}_1 \otimes \mathcal{E}_2$ on the Fargues–Fontaine curve, using the
isoclinic rule $\mathcal{O}(\lambda_1) \otimes \mathcal{O}(\lambda_2) \cong
\mathcal{O}(\lambda_1 + \lambda_2)^{\oplus (\lambda_1.\mathrm{den} \cdot \lambda_2.\mathrm{den}
/ (\lambda_1 + \lambda_2).\mathrm{den})}$. -/
@[expose]
def tensor (E₁ E₂ : SlopeBundle) : SlopeBundle :=
  E₁.multiplicity.sum fun lam₁ m₁ ↦
    E₂.multiplicity.sum fun lam₂ m₂ ↦
      isoclinic (lam₁ + lam₂) (m₁ * m₂ * (lam₁.den * lam₂.den / (lam₁ + lam₂).den))

/-- Definitional unfolding of `SlopeBundle.tensor`. -/
lemma tensor_def (E₁ E₂ : SlopeBundle) :
    E₁.tensor E₂ = E₁.multiplicity.sum fun lam₁ m₁ ↦
      E₂.multiplicity.sum fun lam₂ m₂ ↦
        isoclinic (lam₁ + lam₂) (m₁ * m₂ * (lam₁.den * lam₂.den / (lam₁ + lam₂).den)) := rfl

@[simp, grind =] theorem rank_tensor (E₁ E₂ : SlopeBundle) :
    (E₁.tensor E₂).rank = E₁.rank * E₂.rank := by
  rw [tensor_def, Finsupp.sum, rank_sum, rank_def, rank_def, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
  rw [Finsupp.sum, rank_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [rank_isoclinic, mul_assoc, Nat.div_mul_cancel (Rat.add_den_dvd lam₁ lam₂)]
  ring

@[simp, grind =] theorem degree_tensor (E₁ E₂ : SlopeBundle) :
    (E₁.tensor E₂).degree = E₁.degree * (E₂.rank : ℤ) + E₂.degree * (E₁.rank : ℤ) := by
  rw [tensor_def, Finsupp.sum, degree_sum, degree_def, degree_def, rank_def, rank_def,
    Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    lhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
  rw [Finsupp.sum, degree_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [degree_isoclinic]
  have hdiv : ((lam₁.den * lam₂.den / (lam₁ + lam₂).den : ℕ) : ℤ) * ((lam₁ + lam₂).den : ℤ) =
      (lam₁.den : ℤ) * (lam₂.den : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Rat.add_den_dvd lam₁ lam₂)
  have hadd := Rat.add_num_den' lam₁ lam₂
  have hstep : ((lam₁.den * lam₂.den / (lam₁ + lam₂).den : ℕ) : ℤ) * (lam₁ + lam₂).num =
      lam₁.num * (lam₂.den : ℤ) + lam₂.num * (lam₁.den : ℤ) := by
    apply Int.eq_of_mul_eq_mul_right (Int.natCast_ne_zero.mpr (lam₁ + lam₂).den_nz)
    calc ((lam₁.den * lam₂.den / (lam₁ + lam₂).den : ℕ) : ℤ) * (lam₁ + lam₂).num *
          ((lam₁ + lam₂).den : ℤ)
        = (((lam₁.den * lam₂.den / (lam₁ + lam₂).den : ℕ) : ℤ) * ((lam₁ + lam₂).den : ℤ)) *
            (lam₁ + lam₂).num := by ring
      _ = (lam₁ + lam₂).num * (lam₁.den : ℤ) * (lam₂.den : ℤ) := by rw [hdiv]; ring
      _ = (lam₁.num * (lam₂.den : ℤ) + lam₂.num * (lam₁.den : ℤ)) * ((lam₁ + lam₂).den : ℤ) :=
        hadd
  rw [Nat.cast_mul, Nat.cast_mul]
  calc (E₁.multiplicity lam₁ : ℤ) * (E₂.multiplicity lam₂ : ℤ) *
        ((lam₁.den * lam₂.den / (lam₁ + lam₂).den : ℕ) : ℤ) * (lam₁ + lam₂).num
      = (E₁.multiplicity lam₁ : ℤ) * (E₂.multiplicity lam₂ : ℤ) *
          (((lam₁.den * lam₂.den / (lam₁ + lam₂).den : ℕ) : ℤ) * (lam₁ + lam₂).num) := by ring
    _ = (E₁.multiplicity lam₁ : ℤ) * lam₁.num * ((E₂.multiplicity lam₂ : ℤ) * (lam₂.den : ℤ)) +
          (E₂.multiplicity lam₂ : ℤ) * lam₂.num *
            ((E₁.multiplicity lam₁ : ℤ) * (lam₁.den : ℤ)) := by
        rw [hstep]; ring

theorem slope_tensor {E₁ E₂ : SlopeBundle} (h₁ : 0 < E₁.rank) (h₂ : 0 < E₂.rank) :
    (E₁.tensor E₂).slope = E₁.slope + E₂.slope := by
  have hr₁ : (E₁.rank : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
  have hr₂ : (E₂.rank : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
  rw [slope_def, slope_def, slope_def, degree_tensor, rank_tensor]
  push_cast
  field_simp [hr₁, hr₂]

/-! ### Section 3: Harder–Narasimhan Filtration, Extremal Slopes, and Newton Polygons -/

/-- The distinct Harder–Narasimhan slopes of `E` sorted in strictly decreasing order
$\lambda_0 > \lambda_1 > \cdots > \lambda_{t-1}$. -/
@[expose]
def hnSlopesDesc (E : SlopeBundle) : List ℚ :=
  E.hnSupport.sort (· ≥ ·)

/-- Definitional unfolding of `SlopeBundle.hnSlopesDesc`. -/
lemma hnSlopesDesc_def (E : SlopeBundle) : E.hnSlopesDesc = E.hnSupport.sort (· ≥ ·) := rfl

/-- The length $t$ of the Harder–Narasimhan filtration of `E`. -/
@[expose]
def hnLength (E : SlopeBundle) : ℕ := E.hnSlopesDesc.length

/-- Definitional unfolding of `SlopeBundle.hnLength`. -/
lemma hnLength_def (E : SlopeBundle) : E.hnLength = E.hnSlopesDesc.length := rfl

@[simp, grind =] lemma hnLength_eq_card (E : SlopeBundle) :
    E.hnLength = E.hnSupport.card :=
  Finset.length_sort (· ≥ ·)

/-- The $i$-th Harder–Narasimhan slope $\lambda_i$ ($0 \le i < t$). -/
@[expose]
def hnSlopeAt (E : SlopeBundle) (i : Fin E.hnLength) : ℚ :=
  E.hnSlopesDesc.get i

/-- Definitional unfolding of `SlopeBundle.hnSlopeAt`. -/
lemma hnSlopeAt_def (E : SlopeBundle) (i : Fin E.hnLength) :
    E.hnSlopeAt i = E.hnSlopesDesc.get i := rfl

lemma hnSlopeAt_mem_hnSupport (E : SlopeBundle) (i : Fin E.hnLength) :
    E.hnSlopeAt i ∈ E.hnSupport :=
  (Finset.mem_sort (· ≥ ·)).mp (List.get_mem _ i)

/-- The Harder–Narasimhan slopes $\lambda_0 > \lambda_1 > \cdots > \lambda_{t-1}$ are strictly
decreasing. -/
theorem strictAnti_hnSlopeAt (E : SlopeBundle) : StrictAnti E.hnSlopeAt := by
  intro i j hij
  have hge : E.hnSlopeAt j ≤ E.hnSlopeAt i :=
    List.pairwise_iff_get.mp (Finset.pairwise_sort E.hnSupport (· ≥ ·)) i j hij
  have hne : E.hnSlopeAt i ≠ E.hnSlopeAt j :=
    List.pairwise_iff_get.mp (E.hnSupport.sort_nodup (· ≥ ·)) i j hij
  exact lt_of_le_of_ne hge hne.symm

/-- The $i$-th Harder–Narasimhan graded piece $\mathcal{E}_{i+1}/\mathcal{E}_i \cong
\mathcal{O}(\lambda_i)^{\oplus m_{\lambda_i}}$. -/
@[expose]
def hnGraded (E : SlopeBundle) (i : Fin E.hnLength) : SlopeBundle :=
  isoclinic (E.hnSlopeAt i) (E.multiplicity (E.hnSlopeAt i))

/-- Definitional unfolding of `SlopeBundle.hnGraded`. -/
lemma hnGraded_def (E : SlopeBundle) (i : Fin E.hnLength) :
    E.hnGraded i = isoclinic (E.hnSlopeAt i) (E.multiplicity (E.hnSlopeAt i)) := rfl

/-- Every Harder–Narasimhan graded piece is semistable. -/
theorem isSemistable_hnGraded (E : SlopeBundle) (i : Fin E.hnLength) :
    (E.hnGraded i).IsSemistable := by
  rw [hnGraded_def, isSemistable_isoclinic_iff]
  exact Nat.pos_of_ne_zero (mem_hnSupport_iff.mp (E.hnSlopeAt_mem_hnSupport i))

/-- The $i$-th Harder–Narasimhan graded piece has slope $\lambda_i$. -/
@[simp, grind =] theorem slope_hnGraded (E : SlopeBundle) (i : Fin E.hnLength) :
    (E.hnGraded i).slope = E.hnSlopeAt i :=
  slope_isoclinic _ (Nat.pos_of_ne_zero (mem_hnSupport_iff.mp (E.hnSlopeAt_mem_hnSupport i)))

/-- The $k$-th step $\mathcal{E}_k = \bigoplus_{i < k} \mathcal{E}_{i+1}/\mathcal{E}_i$ of the
Harder–Narasimhan filtration. -/
@[expose]
def hnStep (E : SlopeBundle) (k : ℕ) : SlopeBundle :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin E.hnLength ↦ i.1 < k), E.hnGraded i

/-- Definitional unfolding of `SlopeBundle.hnStep`. -/
lemma hnStep_def (E : SlopeBundle) (k : ℕ) :
    E.hnStep k = ∑ i ∈ Finset.univ.filter (fun i : Fin E.hnLength ↦ i.1 < k), E.hnGraded i := rfl

@[simp, grind =] lemma hnStep_zero (E : SlopeBundle) : E.hnStep 0 = 0 := by
  simp [hnStep_def]

@[simp, grind =] lemma hnStep_succ (E : SlopeBundle) (i : Fin E.hnLength) :
    E.hnStep (i.1 + 1) = E.hnStep i.1 + E.hnGraded i := by
  have hfilt : Finset.univ.filter (fun j : Fin E.hnLength ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin E.hnLength ↦ j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hnStep_def, hfilt, Finset.sum_insert (by simp), add_comm, ← hnStep_def]

/-- The top step of the Harder–Narasimhan filtration recovers `E`. -/
@[grind =] theorem hnStep_length (E : SlopeBundle) : E.hnStep E.hnLength = E := by
  have hall : Finset.univ.filter (fun i : Fin E.hnLength ↦ i.1 < E.hnLength) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  rw [hnStep_def, hall]
  conv_rhs => rw [directSum_classification E]
  refine Finset.sum_bij (fun i _ ↦ E.hnSlopeAt i)
    (fun i _ ↦ E.hnSlopeAt_mem_hnSupport i)
    (fun i _ j _ hij ↦ (E.strictAnti_hnSlopeAt).injective hij)
    (fun lam hlam ↦ ?_)
    (fun _ _ ↦ rfl)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≥ ·)).mpr hlam)
  exact ⟨i, Finset.mem_univ i, rfl⟩

/-- Maximum Harder–Narasimhan slope $\mu_{\max}(\mathcal{E})$ of a nonzero bundle. -/
@[expose]
def maxSlope (E : SlopeBundle) (hE : E ≠ 0) : ℚ :=
  E.hnSupport.max' (hnSupport_nonempty_iff.mpr hE)

/-- Minimum Harder–Narasimhan slope $\mu_{\min}(\mathcal{E})$ of a nonzero bundle. -/
@[expose]
def minSlope (E : SlopeBundle) (hE : E ≠ 0) : ℚ :=
  E.hnSupport.min' (hnSupport_nonempty_iff.mpr hE)

lemma maxSlope_def (E : SlopeBundle) (hE : E ≠ 0) :
    E.maxSlope hE = E.hnSupport.max' (hnSupport_nonempty_iff.mpr hE) := rfl

lemma minSlope_def (E : SlopeBundle) (hE : E ≠ 0) :
    E.minSlope hE = E.hnSupport.min' (hnSupport_nonempty_iff.mpr hE) := rfl

lemma le_maxSlope {E : SlopeBundle} (hE : E ≠ 0) {lam : ℚ} (hlam : lam ∈ E.hnSupport) :
    lam ≤ E.maxSlope hE :=
  Finset.le_max' _ lam hlam

lemma minSlope_le {E : SlopeBundle} (hE : E ≠ 0) {lam : ℚ} (hlam : lam ∈ E.hnSupport) :
    E.minSlope hE ≤ lam :=
  Finset.min'_le _ lam hlam

lemma minSlope_le_maxSlope {E : SlopeBundle} (hE : E ≠ 0) :
    E.minSlope hE ≤ E.maxSlope hE :=
  E.minSlope_le hE (Finset.max'_mem _ _)

/-- The rational slope $\mu(\mathcal{E})$ lies in $[\mu_{\min}(\mathcal{E}),
\mu_{\max}(\mathcal{E})]$. -/
theorem minSlope_le_slope_le_maxSlope {E : SlopeBundle} (hE : E ≠ 0) :
    E.minSlope hE ≤ E.slope ∧ E.slope ≤ E.maxSlope hE := by
  have hrpos : 0 < E.rank := rank_pos_iff.mpr hE
  have hr : (0 : ℚ) < E.rank := Nat.cast_pos.mpr hrpos
  have hsum_rk :
      ∑ lam ∈ E.hnSupport, ((E.multiplicity lam * lam.den : ℕ) : ℚ) = (E.rank : ℚ) := by
    rw [rank_def, Finsupp.sum, hnSupport_def, Nat.cast_sum]
  constructor
  · rw [slope_def, le_div_iff₀ hr, degree_cast_eq_sum_mul_slope, ← hsum_rk, Finset.mul_sum]
    refine Finset.sum_le_sum fun lam hlam ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (E.minSlope_le hE hlam) (Nat.cast_nonneg _)
  · rw [slope_def, div_le_iff₀ hr, degree_cast_eq_sum_mul_slope, ← hsum_rk, Finset.mul_sum]
    refine Finset.sum_le_sum fun lam hlam ↦ ?_
    rw [mul_comm (E.maxSlope hE)]
    exact mul_le_mul_of_nonneg_left (E.le_maxSlope hE hlam) (Nat.cast_nonneg _)

/-- Five-way `List.TFAE` characterization of semistability on the Fargues–Fontaine curve. -/
theorem isSemistable_tfae (E : SlopeBundle) :
    List.TFAE
      [ E.IsSemistable,
        ∃ lam : ℚ, ∃ n : ℕ, 0 < n ∧ E = isoclinic lam n,
        E.hnLength = 1,
        ∃ hE : E ≠ 0, E.minSlope hE = E.maxSlope hE,
        0 < E.rank ∧ ∀ F : SlopeBundle, F ≠ 0 → F.multiplicity ≤ E.multiplicity →
          F.slope ≤ E.slope ] := by
  have h12 : E.IsSemistable ↔ ∃ lam : ℚ, ∃ n : ℕ, 0 < n ∧ E = isoclinic lam n :=
    isSemistable_iff_exists_isoclinic
  have h23 : (∃ lam : ℚ, ∃ n : ℕ, 0 < n ∧ E = isoclinic lam n) → E.hnLength = 1 := by
    rintro ⟨lam, n, hn, rfl⟩
    rw [hnLength_eq_card, hnSupport_isoclinic hn.ne', Finset.card_singleton]
  have h34 : E.hnLength = 1 → ∃ hE : E ≠ 0, E.minSlope hE = E.maxSlope hE := by
    intro hlen
    rw [hnLength_eq_card, Finset.card_eq_one] at hlen
    obtain ⟨lam, hlam⟩ := hlen
    have hE : E ≠ 0 :=
      hnSupport_nonempty_iff.mp (by rw [hlam]; exact Finset.singleton_nonempty lam)
    exact ⟨hE, by simp [minSlope_def, maxSlope_def, hlam]⟩
  have h45 : (∃ hE : E ≠ 0, E.minSlope hE = E.maxSlope hE) →
      0 < E.rank ∧ ∀ F : SlopeBundle, F ≠ 0 → F.multiplicity ≤ E.multiplicity →
        F.slope ≤ E.slope := by
    rintro ⟨hE, heq⟩
    refine ⟨rank_pos_iff.mpr hE, fun F hF hle ↦ ?_⟩
    have hsub : F.hnSupport ⊆ E.hnSupport := by
      intro lam hlam
      rw [mem_hnSupport_iff] at hlam ⊢
      have hle_lam := hle lam
      omega
    have hFmax : F.maxSlope hF ≤ E.maxSlope hE :=
      E.le_maxSlope hE (hsub (Finset.max'_mem _ _))
    have hEmin : E.minSlope hE ≤ E.slope := (minSlope_le_slope_le_maxSlope hE).1
    have hFslope : F.slope ≤ F.maxSlope hF := (minSlope_le_slope_le_maxSlope hF).2
    linarith
  have h51 : (0 < E.rank ∧ ∀ F : SlopeBundle, F ≠ 0 → F.multiplicity ≤ E.multiplicity →
      F.slope ≤ E.slope) → E.IsSemistable := by
    rintro ⟨hrk, hmax⟩
    have hE : E ≠ 0 := rank_pos_iff.mp hrk
    refine ⟨hE, fun lam₁ h₁ lam₂ h₂ ↦ ?_⟩
    have hle_slope (lam : ℚ) (hlam : lam ∈ E.hnSupport) : lam ≤ E.slope := by
      have hm : 0 < E.multiplicity lam := Nat.pos_of_ne_zero (mem_hnSupport_iff.mp hlam)
      have hsub : (isoclinic lam 1).multiplicity ≤ E.multiplicity := by
        intro mu
        rw [isoclinic_multiplicity, Finsupp.single_apply]
        split_ifs with h
        · subst h; exact hm
        · exact Nat.zero_le _
      have hF : isoclinic lam 1 ≠ 0 := rank_pos_iff.mp (by simp [lam.den_pos])
      simpa [slope_isoclinic lam Nat.one_pos] using hmax (isoclinic lam 1) hF hsub
    have hsum_rk :
        ∑ lam ∈ E.hnSupport, ((E.multiplicity lam * lam.den : ℕ) : ℚ) = (E.rank : ℚ) := by
      rw [rank_def, Finsupp.sum, hnSupport_def, Nat.cast_sum]
    have hdiff_zero : ∑ lam ∈ E.hnSupport,
        ((E.multiplicity lam * lam.den : ℕ) : ℚ) * (E.slope - lam) = 0 := by
      have h1 : ∑ lam ∈ E.hnSupport,
          ((E.multiplicity lam * lam.den : ℕ) : ℚ) * (E.slope - lam) =
          (E.rank : ℚ) * E.slope - (E.degree : ℚ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_rk,
          degree_cast_eq_sum_mul_slope]
      rw [h1, mul_comm, slope_mul_rank hrk, sub_self]
    have hall_eq : ∀ lam ∈ E.hnSupport, lam = E.slope := by
      intro lam hlam
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun mu hmu ↦
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hle_slope mu hmu))).mp hdiff_zero lam hlam
      rcases mul_eq_zero.mp hterm with hw | hd
      · exfalso
        have hpos : 0 < E.multiplicity lam * lam.den :=
          Nat.mul_pos (Nat.pos_of_ne_zero (mem_hnSupport_iff.mp hlam)) lam.den_pos
        exact (Nat.cast_pos (α := ℚ).mpr hpos).ne' hw
      · linarith
    rw [hall_eq lam₁ h₁, hall_eq lam₂ h₂]
  have h13 : E.IsSemistable ↔ E.hnLength = 1 :=
    ⟨fun h ↦ h23 (h12.mp h), fun h ↦ h51 (h45 (h34 h))⟩
  have h14 : E.IsSemistable ↔ ∃ hE : E ≠ 0, E.minSlope hE = E.maxSlope hE :=
    ⟨fun h ↦ h34 (h23 (h12.mp h)), fun h ↦ h51 (h45 h)⟩
  have h15 : E.IsSemistable ↔
      (0 < E.rank ∧ ∀ F : SlopeBundle, F ≠ 0 → F.multiplicity ≤ E.multiplicity →
        F.slope ≤ E.slope) :=
    ⟨fun h ↦ h45 (h34 (h23 (h12.mp h))), h51⟩
  have hequiv : ∀ P ∈ [ E.IsSemistable,
        ∃ lam : ℚ, ∃ n : ℕ, 0 < n ∧ E = isoclinic lam n,
        E.hnLength = 1,
        ∃ hE : E ≠ 0, E.minSlope hE = E.maxSlope hE,
        0 < E.rank ∧ ∀ F : SlopeBundle, F ≠ 0 → F.multiplicity ≤ E.multiplicity →
          F.slope ≤ E.slope ], E.IsSemistable ↔ P := by
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact Iff.rfl
    rcases List.mem_cons.mp hP with rfl | hP
    · exact h12
    rcases List.mem_cons.mp hP with rfl | hP
    · exact h13
    rcases List.mem_cons.mp hP with rfl | hP
    · exact h14
    rcases List.mem_cons.mp hP with rfl | hP
    · exact h15
    exact (List.not_mem_nil hP).elim
  intro P hP Q hQ
  exact (hequiv P hP).symm.trans (hequiv Q hQ)

/-- Sorted list of unit slopes of `E` transformed by `f`, repeating each slope `λ` according to
its rank contribution `E.multiplicity λ * λ.den`. -/
@[expose]
def sortedUnitSlopes (E : SlopeBundle) (f : ℚ → ℚ) : List ℚ :=
  ((E.hnSupport.toList.flatMap fun lam ↦
    List.replicate (E.multiplicity lam * lam.den) (f lam)).mergeSort (· ≤ ·))

/-- Definitional unfolding of `SlopeBundle.sortedUnitSlopes`. -/
lemma sortedUnitSlopes_def (E : SlopeBundle) (f : ℚ → ℚ) :
    E.sortedUnitSlopes f =
      ((E.hnSupport.toList.flatMap fun lam ↦
        List.replicate (E.multiplicity lam * lam.den) (f lam)).mergeSort (· ≤ ·)) := rfl

private lemma list_sum_map_eq_finset_sum {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → M) :
    (s.toList.map g).sum = ∑ x ∈ s, g x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

lemma length_sortedUnitSlopes (E : SlopeBundle) (f : ℚ → ℚ) :
    (sortedUnitSlopes E f).length = E.rank := by
  rw [sortedUnitSlopes, List.length_mergeSort, List.length_flatMap]
  simp only [List.length_replicate, rank_def, Finsupp.sum, hnSupport_def]
  exact list_sum_map_eq_finset_sum E.multiplicity.support (fun lam ↦ E.multiplicity lam * lam.den)

private lemma list_sum_flatMap_replicate {α : Type*} (l : List α) (n : α → ℕ) (g : α → ℚ) :
    (l.flatMap fun a ↦ List.replicate (n a) (g a)).sum =
      (l.map fun a ↦ (n a : ℚ) * g a).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_sortedUnitSlopes (E : SlopeBundle) (f : ℚ → ℚ) :
    (sortedUnitSlopes E f).sum =
      ∑ lam ∈ E.hnSupport, ((E.multiplicity lam * lam.den : ℕ) : ℚ) * f lam := by
  have hperm := List.mergeSort_perm
    (E.hnSupport.toList.flatMap fun lam ↦ List.replicate (E.multiplicity lam * lam.den) (f lam))
    (· ≤ ·)
  rw [sortedUnitSlopes, hperm.sum_eq, list_sum_flatMap_replicate]
  exact list_sum_map_eq_finset_sum E.hnSupport
    (fun lam ↦ ((E.multiplicity lam * lam.den : ℕ) : ℚ) * f lam)

lemma sorted_sortedUnitSlopes (E : SlopeBundle) (f : ℚ → ℚ) :
    (sortedUnitSlopes E f).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) _

/-- The convex Harder–Narasimhan slope polygon of `E` as a `TauCeti.FiniteSlopeData ℚ`, anchored
at `(0, 0)` with horizontal length `E.rank` and unit slopes equal to the HN slopes of `E` in
nondecreasing order. -/
@[expose]
def hnPolygon (E : SlopeBundle) : TauCeti.FiniteSlopeData ℚ where
  start := 0
  initialHeight := 0
  length := E.rank
  slope i := (sortedUnitSlopes E id).get (i.cast (length_sortedUnitSlopes E id).symm)
  monotone i j hij := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hlt' : i.cast (length_sortedUnitSlopes E id).symm <
          j.cast (length_sortedUnitSlopes E id).symm := hlt
      exact List.pairwise_iff_get.mp (sorted_sortedUnitSlopes E id) _ _ hlt'

/-- The Kottwitz–Newton polygon of `E` as a `TauCeti.FiniteSlopeData ℚ`, anchored at `(0, 0)` with
horizontal length `E.rank` and nondecreasing isocrystal slopes $-\lambda$ (matching the
Fargues–Fontaine sign convention between vector bundles and isocrystals). -/
@[expose]
def newtonPolygon (E : SlopeBundle) : TauCeti.FiniteSlopeData ℚ where
  start := 0
  initialHeight := 0
  length := E.rank
  slope i := (sortedUnitSlopes E Neg.neg).get (i.cast (length_sortedUnitSlopes E Neg.neg).symm)
  monotone i j hij := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hlt' : i.cast (length_sortedUnitSlopes E Neg.neg).symm <
          j.cast (length_sortedUnitSlopes E Neg.neg).symm := hlt
      exact List.pairwise_iff_get.mp (sorted_sortedUnitSlopes E Neg.neg) _ _ hlt'

@[simp, grind =] lemma hnPolygon_start (E : SlopeBundle) : E.hnPolygon.start = 0 := rfl
@[simp, grind =] lemma hnPolygon_initialHeight (E : SlopeBundle) :
    E.hnPolygon.initialHeight = 0 := rfl
@[simp, grind =] lemma hnPolygon_length (E : SlopeBundle) : E.hnPolygon.length = E.rank := rfl
@[simp, grind =] lemma newtonPolygon_start (E : SlopeBundle) : E.newtonPolygon.start = 0 := rfl
@[simp, grind =] lemma newtonPolygon_initialHeight (E : SlopeBundle) :
    E.newtonPolygon.initialHeight = 0 := rfl
@[simp, grind =] lemma newtonPolygon_length (E : SlopeBundle) :
    E.newtonPolygon.length = E.rank := rfl

@[grind =] theorem card_slopeMultiset_hnPolygon (E : SlopeBundle) :
    E.hnPolygon.slopeMultiset.card = E.rank :=
  E.hnPolygon.card_slopeMultiset

@[grind =] theorem card_slopeMultiset_newtonPolygon (E : SlopeBundle) :
    E.newtonPolygon.slopeMultiset.card = E.rank :=
  E.newtonPolygon.card_slopeMultiset

/-- The sum of the unit slopes of `E.hnPolygon` equals `E.degree`. -/
theorem sum_slopeMultiset_hnPolygon (E : SlopeBundle) :
    E.hnPolygon.slopeMultiset.sum = (E.degree : ℚ) := by
  rw [TauCeti.FiniteSlopeData.sum_slopeMultiset_eq_sum, degree_cast_eq_sum_mul_slope]
  have hsum := sum_sortedUnitSlopes E id
  simp only [id_eq] at hsum
  rw [← hsum]
  have hlen := length_sortedUnitSlopes E id
  have hfn : List.ofFn E.hnPolygon.slope = sortedUnitSlopes E id := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hnPolygon_length, hlen]
    · intro n hn₁ hn₂
      simp [hnPolygon]
  rw [← List.sum_ofFn, hfn]

/-- The sum of the unit slopes of `E.newtonPolygon` equals `-E.degree`. -/
theorem sum_slopeMultiset_newtonPolygon (E : SlopeBundle) :
    E.newtonPolygon.slopeMultiset.sum = -(E.degree : ℚ) := by
  rw [TauCeti.FiniteSlopeData.sum_slopeMultiset_eq_sum, degree_cast_eq_sum_mul_slope,
    ← Finset.sum_neg_distrib]
  have hsum := sum_sortedUnitSlopes E Neg.neg
  have hneg : ∑ lam ∈ E.hnSupport, ((E.multiplicity lam * lam.den : ℕ) : ℚ) * (-lam) =
      ∑ lam ∈ E.hnSupport, -(((E.multiplicity lam * lam.den : ℕ) : ℚ) * lam) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hneg, ← hsum]
  have hlen := length_sortedUnitSlopes E Neg.neg
  have hfn : List.ofFn E.newtonPolygon.slope = sortedUnitSlopes E Neg.neg := by
    apply List.ext_getElem
    · rw [List.length_ofFn, newtonPolygon_length, hlen]
    · intro n hn₁ hn₂
      simp [newtonPolygon]
  rw [← List.sum_ofFn, hfn]

end

end SlopeBundle

/-! ### Section 4: Adic Frobenius Quotient Invariance, Weil-Group Descent, and Examples -/

section FrobeniusAndWeil

section
open TauCeti.FarguesFontaine

/-- Iterated Frobenius invariance of the adic quotient projection $q : \mathcal{Y} \to \mathcal{X}$
in `TauCeti.FarguesFontaine`: $\varphi^n \circ q = q$ for every $n \in \mathbb{N}$. -/
theorem spaYAdicFrobenius_pow_comp_quotientAdicHom {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] [PerfectRing R p] [TopologicalSpace (WittVector p R)]
    [IsTopologicalRing (WittVector p R)] {ϖ : R}
    (P : TauCeti.Huber.PairOfDefinition (WittVector p R))
    (hI : IsAdic (Ideal.span {(p : WittVector p R), WittVector.teichmuller p ϖ}))
    (h : (spaYPresheaf P ϖ).IsSheaf) :
    ∀ n : ℕ, (End.of (spaYAdicFrobenius P hI h) ^ n).asHom ≫ quotientAdicHom P hI h =
      quotientAdicHom P hI h := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_asHom, Category.assoc]
    change (End.of (spaYAdicFrobenius P hI h) ^ n).asHom ≫
        (spaYAdicFrobenius P hI h ≫ quotientAdicHom P hI h) =
      quotientAdicHom P hI h
    rw [spaYAdicFrobenius_comp_quotientAdicHom h, ih]

end

/-- Weil-group slope-shift compatibility: a multiplicative group $W$ acting on `SlopeBundle` with
valuation homomorphism $v_W : W \to (\mathbb{Z}, +)$ acts by twisting slopes by $v_W(w)$. -/
class IsWeilSlopeAction (W : Type*) [Group W] (vW : W →* Multiplicative ℤ)
    [MulAction W SlopeBundle] : Prop where
  /-- Action of $w \in W$ shifts every Harder–Narasimhan slope by $v_W(w)$. -/
  smul_eq_twist : ∀ (w : W) (E : SlopeBundle), w • E = E.twist (Multiplicative.toAdd (vW w))

/-- Canonical Weil-group slope-shift action on `SlopeBundle` induced by
$v_W : W \to \mathrm{Multiplicative}\,\mathbb{Z}$. -/
@[expose, instance_reducible]
noncomputable def weilTwistMulAction {W : Type*} [Group W] (vW : W →* Multiplicative ℤ) :
    MulAction W SlopeBundle where
  smul w E := E.twist (Multiplicative.toAdd (vW w))
  one_smul E := by
    change E.twist (Multiplicative.toAdd (vW 1)) = E
    rw [map_one, toAdd_one, SlopeBundle.twist_zero]
  mul_smul w₁ w₂ E := by
    change E.twist (Multiplicative.toAdd (vW (w₁ * w₂))) =
      (E.twist (Multiplicative.toAdd (vW w₂))).twist (Multiplicative.toAdd (vW w₁))
    rw [map_mul, toAdd_mul, SlopeBundle.twist_twist, add_comm]

/-- `weilTwistMulAction` satisfies `IsWeilSlopeAction`. -/
lemma isWeilSlopeAction_weilTwistMulAction {W : Type*} [Group W] (vW : W →* Multiplicative ℤ) :
    @IsWeilSlopeAction W _ vW (weilTwistMulAction vW) :=
  @IsWeilSlopeAction.mk W _ vW (weilTwistMulAction vW) (fun _ _ ↦ rfl)

theorem IsWeilSlopeAction.slope_smul {W : Type*} [Group W] (vW : W →* Multiplicative ℤ)
    [MulAction W SlopeBundle] [IsWeilSlopeAction W vW]
    (w : W) {E : SlopeBundle} (hE : 0 < E.rank) :
    (w • E).slope = E.slope + ((Multiplicative.toAdd (vW w) : ℤ) : ℚ) := by
  rw [IsWeilSlopeAction.smul_eq_twist (W := W) (vW := vW), SlopeBundle.slope_twist hE]

theorem IsWeilSlopeAction.degree_smul {W : Type*} [Group W] (vW : W →* Multiplicative ℤ)
    [MulAction W SlopeBundle] [IsWeilSlopeAction W vW] (w : W) (E : SlopeBundle) :
    (w • E).degree = E.degree + Multiplicative.toAdd (vW w) * (E.rank : ℤ) := by
  rw [IsWeilSlopeAction.smul_eq_twist (W := W) (vW := vW), SlopeBundle.degree_twist]

theorem IsWeilSlopeAction.isSemistable_smul_iff {W : Type*} [Group W] (vW : W →* Multiplicative ℤ)
    [MulAction W SlopeBundle] [IsWeilSlopeAction W vW] (w : W) (E : SlopeBundle) :
    (w • E).IsSemistable ↔ E.IsSemistable := by
  rw [IsWeilSlopeAction.smul_eq_twist (W := W) (vW := vW), SlopeBundle.isSemistable_twist_iff]

-- Concrete positive and negative `[Nontrivial]` witnesses for `SlopeBundle.IsSemistable`,
-- rational slopes, and slope-sign decompositions.
example :
    (∃ E : SlopeBundle, E.IsSemistable ∧ E.rank = 2 ∧ E.degree = 1 ∧ E.slope = 1 / 2) ∧
    (∃ E : SlopeBundle, ¬ E.IsSemistable ∧ E.rank = 5 ∧ E.degree = 0 ∧ E.slope = 0 ∧
      E.posPart.rank = 2 ∧ E.negPart.rank = 3) := by
  refine ⟨⟨.isoclinic (1 / 2) 1, ?_, ?_, ?_, ?_⟩,
    ⟨.isoclinic (1 / 2) 1 + .isoclinic (-1 / 3) 1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact SlopeBundle.isSemistable_isoclinic_iff.mpr Nat.one_pos
  · norm_num [SlopeBundle.rank_isoclinic]
  · norm_num [SlopeBundle.degree_isoclinic]
  · exact SlopeBundle.slope_isoclinic (1 / 2) Nat.one_pos
  · intro h
    have h1 : (1 / 2 : ℚ) ∈ (SlopeBundle.isoclinic (1 / 2) 1 +
        SlopeBundle.isoclinic (-1 / 3) 1).hnSupport := by
      rw [SlopeBundle.hnSupport_add, SlopeBundle.hnSupport_isoclinic Nat.one_ne_zero]
      simp
    have h2 : (-1 / 3 : ℚ) ∈ (SlopeBundle.isoclinic (1 / 2) 1 +
        SlopeBundle.isoclinic (-1 / 3) 1).hnSupport := by
      rw [SlopeBundle.hnSupport_add, SlopeBundle.hnSupport_isoclinic Nat.one_ne_zero,
        SlopeBundle.hnSupport_isoclinic Nat.one_ne_zero]
      simp
    have heq := h.2 _ h1 _ h2
    norm_num at heq
  · norm_num [SlopeBundle.rank_add, SlopeBundle.rank_isoclinic]
  · norm_num [SlopeBundle.degree_add, SlopeBundle.degree_isoclinic]
  · norm_num [SlopeBundle.slope_def, SlopeBundle.degree_add, SlopeBundle.degree_isoclinic,
      SlopeBundle.rank_add, SlopeBundle.rank_isoclinic]
  · have hpos : (SlopeBundle.isoclinic (1 / 2) 1 + SlopeBundle.isoclinic (-1 / 3) 1).posPart =
        SlopeBundle.isoclinic (1 / 2) 1 := by
      apply SlopeBundle.ext; ext lam
      simp only [SlopeBundle.posPart_def, SlopeBundle.filterSlopes_multiplicity,
        SlopeBundle.add_multiplicity, SlopeBundle.isoclinic_multiplicity, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> try rfl
      all_goals linarith
    rw [hpos]; norm_num [SlopeBundle.rank_isoclinic]
  · have hneg : (SlopeBundle.isoclinic (1 / 2) 1 + SlopeBundle.isoclinic (-1 / 3) 1).negPart =
        SlopeBundle.isoclinic (-1 / 3) 1 := by
      apply SlopeBundle.ext; ext lam
      simp only [SlopeBundle.negPart_def, SlopeBundle.filterSlopes_multiplicity,
        SlopeBundle.add_multiplicity, SlopeBundle.isoclinic_multiplicity, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> try rfl
      all_goals linarith
    rw [hneg]; norm_num [SlopeBundle.rank_isoclinic]

end FrobeniusAndWeil

end PaperLib.FarguesFontaine
