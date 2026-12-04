module

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Probability.ProductMeasure

/-!
# Haar Measure, Additive Characters, and Dirichlet Approximation on `F((u⁻¹))`

This module develops harmonic-analytic and Diophantine approximation foundations on the completion
at infinity $F((u^{-1}))$ (`LaurentSeries F`) of a rational function field over a finite field
$F$ of cardinality $q = |F|$, proved under standard Lean axioms:

1. **Unit disk $\mathbb{T} = \{|\alpha|_\infty < 1\}$ (`PaperLib.LaurentSeries.unitDisk`)**: the
   compact additive submodule of formal series $\sum_{m \ge 1} a_m u^{-m}$ (realized via
   `TauCeti.LaurentSeries.lattice`), identified with sequence space $\mathbb{N} \to k$ via
   `PaperLib.LaurentSeries.unitDiskEquivSeq`, and equipped with the normalized Haar probability
   measure `PaperLib.LaurentSeries.unitDiskMeasure F` over any finite field `F`.
2. **Standard unitary additive character (`PaperLib.LaurentSeries.stdInfAddChar`)**: for a finite
   field `F` of characteristic $p$, the character $\psi : F((u^{-1})) \to \mathbb{C}^\times$ given
   by $\psi(\alpha) = \exp(2\pi i \, \mathrm{Tr}_{F/\mathbb{F}_p}(a_{-1}) / p)$ on the $u^{-1}$
   coefficient $a_{-1} = \alpha.\mathrm{coeff}\;1$, proved non-trivial on $u^{-1} F$.
3. **Kubota discrete and continuous character orthogonality**:
   - `PaperLib.LaurentSeries.sum_stdInfAddChar_poly_lt`: for $\gamma \in F((u^{-1}))$ and
     $N \in \mathbb{N}$, $\sum_{\deg b < N} \psi(\gamma b) = q^N$ if $|\{\gamma\}|_\infty < q^{-N}$
     and $0$ otherwise.
   - `PaperLib.LaurentSeries.integral_unitDisk_stdInfAddChar_poly`: for $b \in F[u]$,
     $\int_{\mathbb{T}} \psi(\alpha b)\,d\alpha = 1$ if $b = 0$ and $0$ otherwise.
4. **Dirichlet approximation in $F((u^{-1}))$**:
   `PaperLib.LaurentSeries.exists_monic_coprime_infNorm_sub_lt` proves that for any
   $\alpha \in F((u^{-1}))$ and $M \in \mathbb{N}$, there exist monic $g \in F[u]$ and
   $a \in F[u]$ with $\mathrm{IsCoprime}\;a\;g$, $\deg g \le M$, and
   $|g\alpha - a|_\infty < q^{-M}$.

## Main definitions

* `PaperLib.LaurentSeries.unitDisk`, `PaperLib.LaurentSeries.unitDiskEquivSeq`,
  `PaperLib.LaurentSeries.unitDiskMeasurableSpace`, `PaperLib.LaurentSeries.uniformFinMeasure`,
  `PaperLib.LaurentSeries.unitDiskSeqMeasure`, `PaperLib.LaurentSeries.unitDiskMeasure`
* `PaperLib.LaurentSeries.stdInfAddChar`

## Main results

* `PaperLib.LaurentSeries.mem_unitDisk_iff`,
  `PaperLib.LaurentSeries.mem_unitDisk_iff_infNorm_lt_one`,
  `PaperLib.LaurentSeries.isProbabilityMeasure_unitDiskMeasure`,
  `PaperLib.LaurentSeries.integral_unitDisk_of_fin_prefix`
* `PaperLib.LaurentSeries.exists_stdInfAddChar_single_one_ne_one`,
  `PaperLib.LaurentSeries.sum_stdInfAddChar_single_one_mul`,
  `PaperLib.LaurentSeries.sum_stdInfAddChar_poly_lt`,
  `PaperLib.LaurentSeries.integral_unitDisk_stdInfAddChar_poly`
* `PaperLib.LaurentSeries.exists_monic_coprime_infNorm_sub_lt`

## References

* K. Mahler, *An Analogue to Minkowski's Geometry of Numbers in a Field of Series*,
  Ann. of Math. **42** (1941), 488–522, doi:10.2307/1968914.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics **67**, Springer, 1979,
  ISBN 978-1-4757-5675-3, doi:10.1007/978-1-4757-5673-9.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer, 1980, doi:10.1007/bfb0087376.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Ergebnisse der Mathematik **35**,
  Springer, 1996, ISBN 978-3-540-63541-3, doi:10.1007/978-3-642-61480-4.
* D. S. Thakur, *Function Field Arithmetic*, World Scientific, 2004,
  ISBN 978-981-238-839-1, doi:10.1142/5535.
-/

public section

open scoped Polynomial ENNReal
open LaurentSeries MeasureTheory ProbabilityTheory

namespace PaperLib.LaurentSeries

/-! ### 1. Unit disk `𝕋` and sequence coordinates -/

section UnitDisk

variable (k : Type*) [Semiring k]

/-- The unit disk $\mathbb{T} = \{\alpha \in k((u^{-1})) : \forall n \le 0,\, \alpha_n = 0\}$
of Laurent series with strictly negative $u$-exponents, realized via
`TauCeti.LaurentSeries.lattice k k 1`. -/
def unitDisk : Submodule k (LaurentSeries k) :=
  TauCeti.LaurentSeries.lattice k k 1

/-- Membership in `unitDisk k` holds iff all coefficients at exponents `n ≤ 0` vanish. -/
@[grind =]
theorem mem_unitDisk_iff {α : LaurentSeries k} :
    α ∈ unitDisk k ↔ ∀ n ≤ 0, α.coeff n = 0 := by
  rw [unitDisk, TauCeti.LaurentSeries.mem_lattice_iff]
  exact ⟨fun h n hn ↦ h n (by omega), fun h n hn ↦ h n (by omega)⟩

/-- Every element of `unitDisk k` has vanishing coefficients at exponents `n ≤ 0`. -/
theorem coeff_eq_zero_of_mem_unitDisk {α : LaurentSeries k} (h : α ∈ unitDisk k) {n : ℤ}
    (hn : n ≤ 0) : α.coeff n = 0 :=
  (mem_unitDisk_iff k).mp h n hn

/-- A monomial `HahnSeries.single n c` with `1 ≤ n` lies in `unitDisk k`. -/
theorem single_mem_unitDisk {n : ℤ} (hn : 1 ≤ n) (c : k) :
    HahnSeries.single n c ∈ unitDisk k :=
  (mem_unitDisk_iff k).mpr fun _ hm ↦ HahnSeries.coeff_single_of_ne (by omega)

/-- A monomial `HahnSeries.single n c` lies in `unitDisk k` iff `c = 0` or `1 ≤ n`. -/
@[grind =]
theorem single_mem_unitDisk_iff {n : ℤ} {c : k} :
    HahnSeries.single n c ∈ unitDisk k ↔ c = 0 ∨ 1 ≤ n := by
  refine ⟨fun h ↦ or_iff_not_imp_right.mpr fun hn ↦ ?_, ?_⟩
  · have hle : n ≤ 0 := by omega
    simpa only [HahnSeries.coeff_single_same] using coeff_eq_zero_of_mem_unitDisk k h hle
  · rintro (rfl | hn)
    · rw [HahnSeries.single_eq_zero]; exact Submodule.zero_mem _
    · exact single_mem_unitDisk k hn c

/-- `infFracPart k α` always lies in `unitDisk k`. -/
theorem infFracPart_mem_unitDisk (α : LaurentSeries k) :
    infFracPart k α ∈ unitDisk k := by
  rw [mem_unitDisk_iff]
  intro n hn
  rw [coeff_infFracPart, ite_eq_right (by omega)]

/-- For $1 < q$, `infNorm q x < q ^ d` holds iff all coefficients of `x` at exponents `n ≤ -d`
vanish. -/
theorem infNorm_lt_zpow_iff_forall_coeff_eq_zero {q : ℝ} (hq : 1 < q) (x : LaurentSeries k)
    (d : ℤ) : infNorm q x < q ^ d ↔ ∀ n ≤ -d, x.coeff n = 0 := by
  have hlt_le : infNorm q x < q ^ d ↔ infNorm q x ≤ q ^ (d - 1) := by
    constructor
    · intro hlt
      rw [infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
      intro n hn
      by_contra hne
      have hx0 : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hord : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hne
      have hdeg : d ≤ infDeg x := by rw [infDeg_def]; omega
      have hge : q ^ d ≤ infNorm q x := by
        rw [infNorm_of_ne_zero q hx0]
        exact zpow_le_zpow_right₀ hq.le hdeg
      exact not_lt_of_ge hge hlt
    · intro hle
      exact hle.trans_lt ((zpow_lt_zpow_iff_right₀ hq).mpr (by omega))
  rw [hlt_le, infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
  exact ⟨fun h n hn ↦ h n (by omega), fun h n hn ↦ h n (by omega)⟩

/-- For $1 < q$, `α ∈ unitDisk k` is equivalent to `infNorm q α < 1`. -/
theorem mem_unitDisk_iff_infNorm_lt_one {q : ℝ} (hq : 1 < q) (α : LaurentSeries k) :
    α ∈ unitDisk k ↔ infNorm q α < 1 := by
  simpa [zpow_zero, mem_unitDisk_iff] using
    (infNorm_lt_zpow_iff_forall_coeff_eq_zero k hq α 0).symm

/-- Coordinate bijection $\mathbb{T} \simeq (\mathbb{N} \to k)$ sending $\alpha$ to
$m \mapsto \alpha_{m + 1}$ (the coefficient of $u^{-(m + 1)}$). -/
noncomputable def unitDiskEquivSeq : unitDisk k ≃ (ℕ → k) where
  toFun α m := (α : LaurentSeries k).coeff ((m : ℤ) + 1)
  invFun a :=
    ⟨{ coeff := fun n ↦ if 1 ≤ n then a (n - 1).toNat else 0
       isPWO_support' := by
         have hbdd : BddBelow (Set.Ici (1 : ℤ)) := ⟨1, fun _ hx ↦ hx⟩
         refine Set.IsPWO.mono (Set.IsWF.isPWO hbdd.wellFoundedOn_lt) fun n hn ↦ ?_
         simp only [Function.mem_support, ne_eq, Set.mem_Ici] at hn ⊢
         split_ifs at hn with h1
         · exact h1
         · exact (hn rfl).elim },
      (mem_unitDisk_iff k).mpr fun n hn ↦ ite_eq_right (by omega)⟩
  left_inv α := by
    ext n
    change (if 1 ≤ n then (α : LaurentSeries k).coeff (((n - 1).toNat : ℤ) + 1) else 0) =
      (α : LaurentSeries k).coeff n
    split_ifs with h1
    · congr 1; omega
    · exact (coeff_eq_zero_of_mem_unitDisk k α.2 (by omega)).symm
  right_inv a := by
    ext m
    change (if 1 ≤ ((m : ℤ) + 1) then a (((m : ℤ) + 1 - 1).toNat) else 0) = a m
    rw [ite_eq_left (by omega)]
    congr 1; omega

/-- Evaluation of `unitDiskEquivSeq k` at coordinate `m : ℕ`. -/
@[simp, grind =]
theorem unitDiskEquivSeq_apply (α : unitDisk k) (m : ℕ) :
    unitDiskEquivSeq k α m = (α : LaurentSeries k).coeff ((m : ℤ) + 1) := by rfl

/-- Coefficient formula for the inverse bijection `(unitDiskEquivSeq k).symm`. -/
@[simp, grind =]
theorem coeff_unitDiskEquivSeq_symm (a : ℕ → k) (n : ℤ) :
    ((unitDiskEquivSeq k).symm a : LaurentSeries k).coeff n =
      if 1 ≤ n then a (n - 1).toNat else 0 := by rfl

end UnitDisk

/-! ### 2. Normalized Haar probability measure on `unitDisk F` -/

section HaarMeasure

variable (F : Type*) [Field F] [Finite F]

/-- Measurable space on `unitDisk F` induced by `unitDiskEquivSeq F` from the product
of discrete `σ`-algebras on `ℕ → F`. -/
@[instance_reducible]
noncomputable def unitDiskMeasurableSpace : MeasurableSpace (unitDisk F) :=
  @MeasurableSpace.comap (unitDisk F) (ℕ → F) (unitDiskEquivSeq F)
    (@MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤))

scoped[PaperLib.LaurentSeries] attribute [instance] unitDiskMeasurableSpace

/-- Normalized uniform probability measure on a finite field `F` with discrete `σ`-algebra `⊤`. -/
noncomputable def uniformFinMeasure : @Measure F ⊤ := by
  let _ : MeasurableSpace F := ⊤
  let c : ℝ≥0∞ := (Nat.card F : ℝ≥0∞)⁻¹
  exact c • Measure.count

/-- `uniformFinMeasure F` is a probability measure. -/
instance isProbabilityMeasure_uniformFinMeasure :
    @IsProbabilityMeasure F ⊤ (uniformFinMeasure F) := by
  let _ : MeasurableSpace F := ⊤
  refine ⟨?_⟩
  simp [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)]

/-- Infinite product of uniform probability measures on `ℕ → F`. -/
noncomputable def unitDiskSeqMeasure :
    @Measure (ℕ → F) (@MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤)) := by
  let _ : MeasurableSpace F := ⊤
  exact Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure F

/-- `unitDiskSeqMeasure F` is a probability measure. -/
instance isProbabilityMeasure_unitDiskSeqMeasure :
    @IsProbabilityMeasure (ℕ → F) (@MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤))
      (unitDiskSeqMeasure F) := by
  let _ : MeasurableSpace F := ⊤
  unfold unitDiskSeqMeasure
  infer_instance

/-- Measurable equivalence `(unitDisk F) ≃ᵐ (ℕ → F)` induced by `unitDiskEquivSeq F`. -/
private noncomputable def unitDiskMeasurableEquivSeq :
    @MeasurableEquiv (unitDisk F) (ℕ → F) (unitDiskMeasurableSpace F)
      (@MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤)) :=
  let _ : MeasurableSpace (ℕ → F) := @MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤)
  { toEquiv := unitDiskEquivSeq F
    measurable_toFun := comap_measurable (unitDiskEquivSeq F)
    measurable_invFun := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := hs
      have heq : (unitDiskEquivSeq F).symm ⁻¹' ((unitDiskEquivSeq F) ⁻¹' t) = t := by
        ext x; simp
      rw [heq]
      exact ht }

/-- The normalized Haar probability measure on the compact additive group $\mathbb{T} \subset
F((u^{-1}))$ (`unitDisk F`), pushed forward from the infinite product of uniform probability
measures on $F$ along `(unitDiskEquivSeq F).symm`. -/
noncomputable def unitDiskMeasure : Measure (unitDisk F) := by
  let _ : MeasurableSpace (ℕ → F) := @MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤)
  exact (unitDiskSeqMeasure F).map (unitDiskEquivSeq F).symm

/-- `unitDiskMeasure F` is a probability measure ($\int_{\mathbb{T}} 1\,d\alpha = 1$). -/
instance isProbabilityMeasure_unitDiskMeasure :
    IsProbabilityMeasure (unitDiskMeasure F) := by
  let _ : MeasurableSpace (ℕ → F) := @MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤)
  have hmeas : Measurable (unitDiskEquivSeq F).symm :=
    (unitDiskMeasurableEquivSeq F).symm.measurable
  refine ⟨?_⟩
  rw [unitDiskMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

omit [Finite F] in
/-- Integrating a function depending only on the first `N` tail coordinates `(α_1, ..., α_N)`
against `unitDiskMeasure F` equals the normalized finite average over `Fin N → F`. -/
theorem integral_unitDisk_of_fin_prefix [Fintype F] (N : ℕ) (g : (Fin N → F) → ℂ) :
    (∫ α : unitDisk F, g (fun i : Fin N ↦ (α : LaurentSeries F).coeff ((i : ℤ) + 1))
      ∂unitDiskMeasure F) =
      ((Nat.card F : ℂ) ^ N)⁻¹ * ∑ v : Fin N → F, g v := by
  let _ : MeasurableSpace F := ⊤
  let _ : MeasurableSpace (ℕ → F) := @MeasurableSpace.pi ℕ (fun _ ↦ F) (fun _ ↦ ⊤)
  let proj : (ℕ → F) → (Fin N → F) := fun s i ↦ s i.1
  let he := unitDiskMeasurableEquivSeq F
  -- Step 1: `he` pushes `unitDiskMeasure F` forward to `unitDiskSeqMeasure F`.
  have hmp1 : MeasurePreserving he (unitDiskMeasure F) (unitDiskSeqMeasure F) := by
    refine ⟨he.measurable, ?_⟩
    change ((unitDiskSeqMeasure F).map he.symm).map he = unitDiskSeqMeasure F
    rw [Measure.map_map he.measurable he.symm.measurable]
    have hcomp : (he : unitDisk F → ℕ → F) ∘ he.symm = id := funext he.apply_symm_apply
    rw [hcomp, Measure.map_id]
  -- Step 2: projecting `ℕ → F` onto `Fin N → F` pushes `unitDiskSeqMeasure F` forward to
  -- uniform counting measure with weight `(Nat.card F)⁻¹ ^ N`.
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  let cN : ℝ≥0∞ := (Nat.card F : ℝ≥0∞)⁻¹ ^ N
  let targetMeas : Measure (Fin N → F) := cN • Measure.count
  have hmp2 : MeasurePreserving proj (unitDiskSeqMeasure F) targetMeas := by
    refine ⟨hproj_meas, ?_⟩
    refine Measure.ext_of_singleton fun v ↦ ?_
    rw [Measure.map_apply hproj_meas (measurableSet_singleton v)]
    simp only [targetMeas, cN, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
    let t : ℕ → Set F := fun n ↦ if h : n < N then {v ⟨n, h⟩} else Set.univ
    have hpre : proj ⁻¹' {v} = (Finset.range N : Set ℕ).pi t := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, t]
      constructor
      · intro h n hn
        rw [dite_eq_left hn]
        exact congrFun h ⟨n, hn⟩
      · intro h
        ext i
        have hi := h i.1 i.2
        rw [dite_eq_left i.2] at hi
        exact hi
    rw [hpre, unitDiskSeqMeasure, Measure.infinitePi_pi]
    · have hprod : (∏ n ∈ Finset.range N, uniformFinMeasure F (t n)) =
          ∏ _n ∈ Finset.range N, (Nat.card F : ℝ≥0∞)⁻¹ := by
        refine Finset.prod_congr rfl fun n hn ↦ ?_
        have hn' : n < N := Finset.mem_range.mp hn
        simp [t, dite_eq_left hn', uniformFinMeasure, smul_apply, smul_eq_mul]
      rw [hprod, Finset.prod_const, Finset.card_range]
    · intro n hn
      have hn' : n < N := Finset.mem_range.mp hn
      simp [t, dite_eq_left hn']
  -- Step 3: pull the finite integral back along `proj ∘ he`.
  have hcomp : (fun α : unitDisk F ↦
      g (fun i : Fin N ↦ (α : LaurentSeries F).coeff ((i : ℤ) + 1))) =
      (g ∘ proj) ∘ he := rfl
  have hmap_comp : Measure.map (proj ∘ he) (unitDiskMeasure F) = targetMeas := by
    rw [← Measure.map_map hproj_meas he.measurable, hmp1.map_eq, hmp2.map_eq]
  have hint_eq : ∫ v, g v ∂targetMeas =
      ∫ α, ((g ∘ proj) ∘ he) α ∂unitDiskMeasure F := by
    rw [← hmap_comp]
    exact integral_map (hproj_meas.comp he.measurable).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable
  have _ : IsFiniteMeasure targetMeas := by
    rw [← hmap_comp]
    infer_instance
  rw [hcomp, ← hint_eq, integral_fintype Integrable.of_finite]
  simp only [Measure.real, targetMeas, cN, smul_apply, smul_eq_mul, Measure.count_singleton,
    mul_one, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_pow, Finset.mul_sum]

end HaarMeasure

/-! ### 3. Standard additive character `ψ` on `F((u⁻¹))` -/

section AddChar

variable (F : Type*) [Field F] [Finite F]

/-- The standard unitary additive character $\psi : F((u^{-1})) \to \mathbb{C}^\times$ on a
finite field $F$ of characteristic $p$, defined by
$\psi(\alpha) = \exp(2\pi i \, \mathrm{Tr}_{F/\mathbb{F}_p}(\alpha_1) / p)$ where $\alpha_1$
is the coefficient of $u^{-1}$. -/
noncomputable def stdInfAddChar : AddChar (LaurentSeries F) ℂ :=
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have _ : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
  { toFun := fun α ↦
      ZMod.stdAddChar (N := ringChar F) (Algebra.trace (ZMod (ringChar F)) F (α.coeff 1))
    map_zero_eq_one' := by simp [HahnSeries.coeff_zero]
    map_add_eq_mul' := fun α β ↦ by
      rw [HahnSeries.coeff_add, map_add, AddChar.map_add_eq_mul] }

/-- Definitional evaluation of `PaperLib.LaurentSeries.stdInfAddChar`. -/
theorem stdInfAddChar_apply (α : LaurentSeries F) :
    stdInfAddChar F α =
      let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
      have _ : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
      ZMod.stdAddChar (N := ringChar F) (Algebra.trace (ZMod (ringChar F)) F (α.coeff 1)) := by
  rfl

/-- The standard residue additive character maps `0` to `1`. -/
@[grind =]
theorem stdInfAddChar_zero : stdInfAddChar F 0 = 1 :=
  (stdInfAddChar F).map_zero_eq_one

/-- Additivity-to-multiplicativity of `stdInfAddChar F`: `ψ(α + β) = ψ(α) * ψ(β)`. -/
theorem stdInfAddChar_add (α β : LaurentSeries F) :
    stdInfAddChar F (α + β) = stdInfAddChar F α * stdInfAddChar F β :=
  (stdInfAddChar F).map_add_eq_mul α β

/-- `stdInfAddChar F` takes values on the unit circle: `‖ψ(α)‖ = 1`. -/
@[simp, grind =]
theorem norm_stdInfAddChar (α : LaurentSeries F) : ‖stdInfAddChar F α‖ = 1 := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have _ : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
  rw [stdInfAddChar_apply, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- Negation under `stdInfAddChar F` corresponds to complex conjugation:
`ψ(-α) = star (ψ(α))`. -/
theorem stdInfAddChar_neg (α : LaurentSeries F) :
    stdInfAddChar F (-α) = star (stdInfAddChar F α) := by
  have h1 : stdInfAddChar F (-α) * stdInfAddChar F α = 1 := by
    rw [← stdInfAddChar_add, neg_add_cancel, stdInfAddChar_zero]
  have hmul : star (stdInfAddChar F α) * stdInfAddChar F α = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_stdInfAddChar, one_pow, Complex.ofReal_one]
  have hne : stdInfAddChar F α ≠ 0 := fun h0 ↦ by
    have hnorm := norm_stdInfAddChar F α
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact mul_right_cancel₀ hne (h1.trans hmul.symm)

/-- Subtraction law for `stdInfAddChar F`: `ψ(α - β) = ψ(α) * star (ψ(β))`. -/
theorem stdInfAddChar_sub (α β : LaurentSeries F) :
    stdInfAddChar F (α - β) = stdInfAddChar F α * star (stdInfAddChar F β) := by
  rw [sub_eq_add_neg, stdInfAddChar_add, stdInfAddChar_neg]

/-- `stdInfAddChar F` converts finite sums into finite products. -/
theorem stdInfAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries F) :
    stdInfAddChar F (∑ i ∈ s, f i) = ∏ i ∈ s, stdInfAddChar F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, stdInfAddChar_add, ih]

/-- `stdInfAddChar F` depends only on the coefficient of $u^{-1}$. -/
theorem stdInfAddChar_eq_of_coeff_one_eq {α β : LaurentSeries F}
    (h : α.coeff 1 = β.coeff 1) : stdInfAddChar F α = stdInfAddChar F β := by
  simp only [stdInfAddChar_apply, h]

/-- The additive character $c \mapsto \psi(c u^{-1})$ on $F$ is non-trivial. -/
theorem exists_stdInfAddChar_single_one_ne_one :
    ∃ c : F, stdInfAddChar F (HahnSeries.single 1 c) ≠ 1 := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  have _ : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
  obtain ⟨c, hc⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  rw [one_mul] at hc
  refine ⟨c, fun h1 ↦ hc ?_⟩
  rw [stdInfAddChar_apply, HahnSeries.coeff_single_same,
    ← (ZMod.stdAddChar (N := ringChar F)).map_zero_eq_one] at h1
  exact ZMod.injective_stdAddChar h1

end AddChar

section AddCharFintype

variable (F : Type*) [Field F] [Fintype F]

/-- Character orthogonality over the finite field $F$: $\sum_{c \in F} \psi(a c u^{-1})$ equals
$|F|$ if $a = 0$ and $0$ otherwise. -/
theorem sum_stdInfAddChar_single_one_mul [DecidableEq F] (a : F) :
    (∑ c : F, stdInfAddChar F (HahnSeries.single 1 (a * c))) =
      if a = 0 then (Nat.card F : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [Finset.sum_const, Nat.card_eq_fintype_card]
  · obtain ⟨c₀, hc₀⟩ := exists_stdInfAddChar_single_one_ne_one F
    let ψₐ : AddChar F ℂ :=
      { toFun := fun c ↦ stdInfAddChar F (HahnSeries.single 1 (a * c))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y ↦ by
          rw [mul_add, HahnSeries.single_add, stdInfAddChar_add] }
    have hne : ψₐ ≠ 1 := by
      intro h1
      have hval := DFunLike.congr_fun h1 (a⁻¹ * c₀)
      simp only [ψₐ, AddChar.coe_mk, one_apply, mul_inv_cancel_left₀ ha] at hval
      exact hc₀ hval
    simpa [ψₐ] using AddChar.sum_eq_zero_of_ne_one hne

end AddCharFintype

/-! ### 4. Kubota discrete and continuous character orthogonality -/

section Orthogonality

variable (F : Type*) [Field F] [Finite F]

omit [Finite F] in
private lemma coeff_one_mul_toLaurentInf_poly (γ : LaurentSeries F) (b : F[X]) :
    (γ * RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) b)).coeff 1 =
      ∑ j ∈ Finset.range (b.natDegree + 1), γ.coeff ((j : ℤ) + 1) * b.coeff j := by
  have hb : b = ∑ j ∈ Finset.range (b.natDegree + 1), Polynomial.monomial j (b.coeff j) :=
    b.as_sum_range
  conv_lhs => rw [hb, map_sum, map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RatFunc.toLaurentInf_algebraMap_monomial, HahnSeries.coeff_mul_single]
  congr 1; ring_nf

end Orthogonality

section OrthogonalityFintype

variable (F : Type*) [Field F] [Fintype F]

/-- **Kubota discrete character orthogonality**:
for $\gamma \in F((u^{-1}))$ and $N \in \mathbb{N}$, summing $\psi(\gamma b)$ over all
$b \in F[u]$ with $|b|_\infty < q^N$ (i.e. $b = 0$ or $\deg b < N$) equals $q^N$ when
$|\{\gamma\}|_\infty < q^{-N}$, and $0$ otherwise. -/
theorem sum_stdInfAddChar_poly_lt (γ : LaurentSeries F) (N : ℕ) :
    (∑ v : Fin N → F,
      stdInfAddChar F (γ * RatFunc.toLaurentInf F
        (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F N).symm v).1))) =
      if infNorm (Nat.card F : ℝ) (infFracPart F γ) < (Nat.card F : ℝ) ^ (-(N : ℤ))
      then (Nat.card F : ℂ) ^ N else 0 := by
  classical
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card
  -- Step 1: characterize `|{γ}|_∞ < q^(-N)` as vanishing of the first `N` tail coefficients.
  have hcond :
      infNorm (Nat.card F : ℝ) (infFracPart F γ) < (Nat.card F : ℝ) ^ (-(N : ℤ)) ↔
        ∀ i : Fin N, γ.coeff ((i : ℤ) + 1) = 0 := by
    rw [infNorm_lt_zpow_iff_forall_coeff_eq_zero F hq]
    constructor
    · intro h i
      have hi := h ((i : ℤ) + 1) (by omega)
      rwa [coeff_infFracPart, ite_eq_left (by omega)] at hi
    · intro h n hn
      rw [coeff_infFracPart]
      split_ifs with h1
      · have hi : (n - 1).toNat < N := by omega
        have hidx : (((⟨(n - 1).toNat, hi⟩ : Fin N) : ℤ) + 1) = n := by dsimp only; omega
        rw [← hidx]
        exact h ⟨(n - 1).toNat, hi⟩
      · rfl
  -- Step 2: compute the `u⁻¹`-coefficient of `γ * p` in coordinates `v : Fin N → F`.
  have hcoeff_sum (v : Fin N → F) :
      (γ * RatFunc.toLaurentInf F
        (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F N).symm v).1)).coeff 1 =
        ∑ i : Fin N, γ.coeff ((i : ℤ) + 1) * v i := by
    set p : F[X] := ((Polynomial.degreeLTEquiv F N).symm v).1
    have hp_mem : p ∈ Polynomial.degreeLT F N :=
      ((Polynomial.degreeLTEquiv F N).symm v).2
    have hp_coeff (i : Fin N) : p.coeff i.1 = v i := by
      have h := congrFun ((Polynomial.degreeLTEquiv F N).apply_symm_apply v) i
      simpa [p, Polynomial.degreeLTEquiv] using h
    rcases eq_or_ne p 0 with hp0 | hp0
    · have hv0 : ∀ i : Fin N, v i = 0 := fun i ↦ by rw [← hp_coeff i, hp0, Polynomial.coeff_zero]
      simp [hp0, hv0]
    · have hdeg := Polynomial.mem_degreeLT.mp hp_mem
      rw [Polynomial.degree_eq_natDegree hp0] at hdeg
      have hp_deg : p.natDegree < N := WithBot.coe_lt_coe.mp hdeg
      rw [coeff_one_mul_toLaurentInf_poly]
      have hsplit : (∑ j ∈ Finset.range (p.natDegree + 1), γ.coeff ((j : ℤ) + 1) * p.coeff j) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < p.natDegree + 1),
            γ.coeff ((i : ℤ) + 1) * v i := by
        refine Finset.sum_bij (fun j hj ↦ (⟨j, by
            have := Finset.mem_range.mp hj; omega⟩ : Fin N))
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
          (fun j₁ _ j₂ _ h ↦ Fin.mk.inj h)
          (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩)
          (fun j _ ↦ ?_)
        rw [← hp_coeff ⟨j, _⟩]
      rw [hsplit]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [← hp_coeff i, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  -- Step 3: factor the exponential sum as a product over `i : Fin N` and evaluate each factor.
  have hprod :
      (∑ v : Fin N → F,
        stdInfAddChar F (γ * RatFunc.toLaurentInf F
          (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F N).symm v).1))) =
        ∏ i : Fin N, ∑ c : F,
          stdInfAddChar F (HahnSeries.single 1 (γ.coeff ((i : ℤ) + 1) * c)) := by
    have hterm (v : Fin N → F) :
        stdInfAddChar F (γ * RatFunc.toLaurentInf F
          (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F N).symm v).1)) =
          ∏ i : Fin N,
            stdInfAddChar F (HahnSeries.single (1 : ℤ) (γ.coeff ((i : ℤ) + 1) * v i)) := by
      have harg : (γ * RatFunc.toLaurentInf F
          (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F N).symm v).1)).coeff 1 =
          (∑ i : Fin N, HahnSeries.single (1 : ℤ) (γ.coeff ((i : ℤ) + 1) * v i)).coeff 1 := by
        rw [hcoeff_sum v, HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [HahnSeries.coeff_single_same]
      rw [stdInfAddChar_eq_of_coeff_one_eq F harg, stdInfAddChar_sum]
    simp_rw [hterm]
    let f : Fin N → F → ℂ :=
      fun i c ↦ stdInfAddChar F (HahnSeries.single (1 : ℤ) (γ.coeff ((i : ℤ) + 1) * c))
    exact (Fintype.prod_sum f).symm
  rw [hprod]
  simp_rw [sum_stdInfAddChar_single_one_mul F]
  split_ifs with hall
  · have hfa := hcond.mp hall
    simp [hfa, Finset.prod_const, Nat.card_eq_fintype_card]
  · rw [not_iff_not.mpr hcond, not_forall] at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

end OrthogonalityFintype

section Orthogonality

variable (F : Type*) [Field F] [Finite F]

/-- **Kubota continuous character orthogonality**:
for $b \in F[u]$, $\int_{\mathbb{T}} \psi(\alpha b)\,d\alpha = 1$ if $b = 0$ and $0$ otherwise. -/
theorem integral_unitDisk_stdInfAddChar_poly [DecidableEq F] (b : F[X]) :
    (∫ α : unitDisk F,
      stdInfAddChar F ((α : LaurentSeries F) *
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) b))
      ∂unitDiskMeasure F) =
      if b = 0 then 1 else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [ite_eq_right hb]
    let N : ℕ := b.natDegree + 1
    let g : (Fin N → F) → ℂ := fun v ↦
      stdInfAddChar F (∑ i : Fin N, HahnSeries.single (1 : ℤ) (b.coeff i.1 * v i))
    -- Step 1: express the integrand as a function of the first `N` tail coordinates of `α`.
    have hfun : (fun α : unitDisk F ↦
        stdInfAddChar F ((α : LaurentSeries F) *
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) b))) =
        fun α : unitDisk F ↦
          g (fun i : Fin N ↦ (α : LaurentSeries F).coeff ((i : ℤ) + 1)) := by
      ext α
      have harg : ((α : LaurentSeries F) *
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) b)).coeff 1 =
          (∑ i : Fin N, HahnSeries.single (1 : ℤ)
            (b.coeff i.1 * (α : LaurentSeries F).coeff ((i : ℤ) + 1))).coeff 1 := by
        rw [coeff_one_mul_toLaurentInf_poly, HahnSeries.coeff_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [HahnSeries.coeff_single_same, mul_comm]
      exact stdInfAddChar_eq_of_coeff_one_eq F harg
    -- Step 2: reduce to a finite sum over `Fin N → F` and vanish at the leading coefficient.
    have hfin_int : ∀ [Fintype F],
        (∫ α : unitDisk F,
          g (fun i : Fin N ↦ (α : LaurentSeries F).coeff ((i : ℤ) + 1))
          ∂unitDiskMeasure F) = 0 := by
      intro _
      rw [integral_unitDisk_of_fin_prefix F N g]
      let i₀ : Fin N := ⟨b.natDegree, Nat.lt_succ_self _⟩
      have hlead : b.coeff i₀.1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
      have hsum : (∑ v : Fin N → F, g v) = 0 := by
        have hfactor : (∑ v : Fin N → F, g v) =
            ∏ i : Fin N, ∑ c : F,
              stdInfAddChar F (HahnSeries.single (1 : ℤ) (b.coeff i.1 * c)) := by
          simp_rw [g, stdInfAddChar_sum]
          let f : Fin N → F → ℂ :=
            fun i c ↦ stdInfAddChar F (HahnSeries.single (1 : ℤ) (b.coeff i.1 * c))
          exact (Fintype.prod_sum f).symm
        rw [hfactor]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [sum_stdInfAddChar_single_one_mul F, ite_eq_right hlead]
      rw [hsum, mul_zero]
    rw [hfun]
    exact @hfin_int (Fintype.ofFinite F)

end Orthogonality

/-! ### 5. Dirichlet approximation in `F((u⁻¹))` -/

section DirichletApproximation

private lemma isCoprime_div_gcd_of_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {a₀ g₀ d a₁ g₁ : F[X]} (hd : d = EuclideanDomain.gcd a₀ g₀) (hg₀_ne : g₀ ≠ 0)
    (ha₁ : a₀ = d * a₁) (hg₁ : g₀ = d * g₁) : IsCoprime a₁ g₁ := by
  have hd_ne : d ≠ 0 := fun h0 ↦ hg₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp (h0 ▸ hd.symm)).2
  have hdvd1 : EuclideanDomain.gcd a₁ g₁ ∣ 1 := by
    have hdvd_d : d * EuclideanDomain.gcd a₁ g₁ ∣ d * 1 := by
      rw [mul_one]
      have hdvd_gcd : d * EuclideanDomain.gcd a₁ g₁ ∣ EuclideanDomain.gcd a₀ g₀ := by
        refine EuclideanDomain.dvd_gcd ?_ ?_
        · calc d * EuclideanDomain.gcd a₁ g₁ ∣ d * a₁ :=
                mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_left a₁ g₁)
            _ = a₀ := ha₁.symm
        · calc d * EuclideanDomain.gcd a₁ g₁ ∣ d * g₁ :=
                mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_right a₁ g₁)
            _ = g₀ := hg₁.symm
      rwa [← hd] at hdvd_gcd
    exact (mul_dvd_mul_iff_left hd_ne).mp hdvd_d
  obtain ⟨u, hu⟩ := isUnit_of_dvd_one hdvd1
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a₁ g₁
  rw [← hu] at hbez
  refine ⟨EuclideanDomain.gcdA a₁ g₁ * (u⁻¹ : F[X]ˣ),
    EuclideanDomain.gcdB a₁ g₁ * (u⁻¹ : F[X]ˣ), ?_⟩
  calc (EuclideanDomain.gcdA a₁ g₁ * (u⁻¹ : F[X]ˣ)) * a₁ +
        (EuclideanDomain.gcdB a₁ g₁ * (u⁻¹ : F[X]ˣ)) * g₁
      = (a₁ * EuclideanDomain.gcdA a₁ g₁ + g₁ * EuclideanDomain.gcdB a₁ g₁) *
          (u⁻¹ : F[X]ˣ) := by ring
    _ = (u : F[X]) * (u⁻¹ : F[X]ˣ) := by rw [← hbez]
    _ = 1 := Units.mul_inv u

variable (F : Type*) [Field F] [Finite F]

private lemma exists_monic_coprime_of_poly_pair (α : LaurentSeries F) (M : ℕ)
    {g₀ a₀ : F[X]} (hg₀_ne : g₀ ≠ 0) (hg₀_deg : g₀.natDegree ≤ M)
    (hnorm_g₀ : infNorm (Nat.card F : ℝ)
        (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀)) <
        (Nat.card F : ℝ) ^ (-(M : ℤ))) :
    ∃ (g a : F[X]), g.Monic ∧ IsCoprime a g ∧ g.natDegree ≤ M ∧
      infNorm (Nat.card F : ℝ)
        (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g) * α -
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a)) <
        (Nat.card F : ℝ) ^ (-(M : ℤ)) := by
  classical
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card
  let d : F[X] := EuclideanDomain.gcd a₀ g₀
  have hd_ne : d ≠ 0 := by
    intro h0
    have h0' : EuclideanDomain.gcd a₀ g₀ = 0 := h0
    exact hg₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0').2
  obtain ⟨a₁, ha₁⟩ := EuclideanDomain.gcd_dvd_left a₀ g₀
  obtain ⟨g₁, hg₁⟩ := EuclideanDomain.gcd_dvd_right a₀ g₀
  have hg₁_ne : g₁ ≠ 0 := right_ne_zero_of_mul (hg₁ ▸ hg₀_ne)
  let c : F := g₁.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₁_ne)
  let g : F[X] := Polynomial.C c * g₁
  let a : F[X] := Polynomial.C c * a₁
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₁_ne)]
  have hcop : IsCoprime a g := by
    obtain ⟨x, y, hxy⟩ := isCoprime_div_gcd_of_ne_zero rfl hg₀_ne ha₁ hg₁
    refine ⟨x * Polynomial.C c⁻¹, y * Polynomial.C c⁻¹, ?_⟩
    have hc_mul : Polynomial.C c⁻¹ * Polynomial.C c = (1 : F[X]) := by
      rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    calc (x * Polynomial.C c⁻¹) * a + (y * Polynomial.C c⁻¹) * g
        = (x * a₁ + y * g₁) * (Polynomial.C c⁻¹ * Polynomial.C c) := by
          simp only [a, g]; ring
      _ = 1 * 1 := by rw [hxy, hc_mul]
      _ = 1 := mul_one 1
  have hg_deg : g.natDegree ≤ M := by
    have h1 : g.natDegree = g₁.natDegree := Polynomial.natDegree_C_mul hc_ne
    have h2 : g₁.natDegree ≤ g₀.natDegree :=
      Polynomial.natDegree_le_of_dvd ⟨d, by rw [hg₁, mul_comm]⟩ hg₀_ne
    omega
  let u : F[X] := Polynomial.C c
  have hu_ne : u ≠ 0 := Polynomial.C_ne_zero.mpr hc_ne
  have hfactor : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g) * α -
      RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a) =
      (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) u) *
        (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) d))⁻¹) *
        (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀)) := by
    have hdg : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) d) *
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₁) =
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) := by
      rw [← map_mul, ← map_mul, ← hg₁]
    have hda : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) d) *
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₁) =
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀) := by
      rw [← map_mul, ← map_mul, ← ha₁]
    have hd_inf_ne : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) d) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective F)).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hd_ne)
    have hg_eq : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g) =
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) u) *
          (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) *
            (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) d))⁻¹) := by
      change RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) (u * g₁)) = _
      rw [map_mul, map_mul, ← hdg]
      field_simp [hd_inf_ne]
    have ha_eq : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a) =
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) u) *
          (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀) *
            (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) d))⁻¹) := by
      change RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) (u * a₁)) = _
      rw [map_mul, map_mul, ← hda]
      field_simp [hd_inf_ne]
    rw [hg_eq, ha_eq]
    ring
  refine ⟨g, a, hg_monic, hcop, hg_deg, ?_⟩
  rw [hfactor, infNorm_mul (zero_lt_one.trans hq).ne',
    infNorm_mul (zero_lt_one.trans hq).ne', infNorm_inv,
    infNorm_toLaurentInf_poly _ hu_ne, infNorm_toLaurentInf_poly _ hd_ne]
  rw [Polynomial.natDegree_C, pow_zero, one_mul]
  have hd_inv_le : ((Nat.card F : ℝ) ^ d.natDegree)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  calc ((Nat.card F : ℝ) ^ d.natDegree)⁻¹ *
        infNorm (Nat.card F : ℝ)
          (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
            RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀))
      ≤ 1 * infNorm (Nat.card F : ℝ)
          (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
            RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀)) :=
        mul_le_mul_of_nonneg_right hd_inv_le (infNorm_nonneg (zero_lt_one.trans hq).le _)
    _ = infNorm (Nat.card F : ℝ)
          (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
            RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀)) := one_mul _
    _ < (Nat.card F : ℝ) ^ (-(M : ℤ)) := hnorm_g₀

/-- **Dirichlet's approximation theorem in $F((u^{-1}))$**:
for every $\alpha \in F((u^{-1}))$ and $M \in \mathbb{N}$, there exist monic $g \in F[u]$ and
$a \in F[u]$ with $\mathrm{IsCoprime}\;a\;g$, $\deg g \le M$, and
$|g \alpha - a|_\infty < q^{-M}$. -/
theorem exists_monic_coprime_infNorm_sub_lt (α : LaurentSeries F) (M : ℕ) :
    ∃ (g a : F[X]), g.Monic ∧ IsCoprime a g ∧ g.natDegree ≤ M ∧
      infNorm (Nat.card F : ℝ)
        (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g) * α -
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a)) <
        (Nat.card F : ℝ) ^ (-(M : ℤ)) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card
  -- Step 1: apply pigeonhole to `infTailCoords F M` on polynomials of degree `≤ M`.
  let dom := Fin (M + 1) → F
  let cod := Fin M → F
  let f : dom → cod := fun v ↦
    infTailCoords F M
      (RatFunc.toLaurentInf F
        (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F (M + 1)).symm v).1) * α)
  have hcard : Fintype.card cod < Fintype.card dom := by
    simp only [dom, cod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.lt_succ_self M)
  obtain ⟨v₁, v₂, hvne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let p₁ : F[X] := ((Polynomial.degreeLTEquiv F (M + 1)).symm v₁).1
  let p₂ : F[X] := ((Polynomial.degreeLTEquiv F (M + 1)).symm v₂).1
  let g₀ : F[X] := p₁ - p₂
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hvne <|
    (Polynomial.degreeLTEquiv F (M + 1)).symm.injective (Subtype.ext (sub_eq_zero.mp h0))
  have hg₀_deg : g₀.natDegree ≤ M := by
    have hp_deg (v : dom) :
        (((Polynomial.degreeLTEquiv F (M + 1)).symm v).1).natDegree ≤ M := by
      set q := ((Polynomial.degreeLTEquiv F (M + 1)).symm v).1
      rcases eq_or_ne q 0 with hq0 | hq0
      · simp [hq0]
      · have hmem := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F (M + 1)).symm v).2
        rw [Polynomial.degree_eq_natDegree hq0] at hmem
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hmem)
    exact (Polynomial.natDegree_sub_le p₁ p₂).trans (max_le (hp_deg v₁) (hp_deg v₂))
  -- Step 2: take `a₀ = [g₀ * α]` so `|g₀ * α - a₀| = |{g₀ * α}| < q^(-M)`.
  have htail_g₀ : infTailCoords F M
      (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α) = 0 := by
    have hsub : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α =
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) p₁) * α -
          RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) p₂) * α := by
      simp [g₀, map_sub, sub_mul]
    rw [hsub, map_sub, sub_eq_zero]
    exact hfeq
  let a₀ : F[X] := infPolyPart F (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α)
  have hnorm_g₀ : infNorm (Nat.card F : ℝ)
      (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀)) <
      (Nat.card F : ℝ) ^ (-(M : ℤ)) := by
    have hdiff : RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α -
        RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) a₀) =
        infFracPart F (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) g₀) * α) :=
      sub_eq_of_eq_add' (toLaurentInf_infPolyPart_add_infFracPart _).symm
    rw [hdiff]
    have hle := (infTailCoords_eq_zero_iff (k := F) hq M _).mp htail_g₀
    have hlt : (Nat.card F : ℝ) ^ (-(M : ℤ) - 1) < (Nat.card F : ℝ) ^ (-(M : ℤ)) :=
      (zpow_lt_zpow_iff_right₀ hq).mpr (by omega)
    exact hle.trans_lt hlt
  -- Step 3: divide out `gcd a₀ g₀` and normalize `g` to be monic.
  exact exists_monic_coprime_of_poly_pair F α M hg₀_ne hg₀_deg hnorm_g₀

end DirichletApproximation

/-! ### 6. Concrete evaluations over `𝔽₂` -/

section ConcreteEvaluations

/-- Evaluation over $\mathbb{F}_2$: $\psi(u^{-1}) = -1 \neq 1$. -/
theorem stdInfAddChar_zmod_two_single_one :
    stdInfAddChar (ZMod 2) (HahnSeries.single 1 1) = -1 := by
  have hrc : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hgen : ∀ (p : ℕ), (hp : p = 2) →
      @ZMod.stdAddChar p ⟨by omega⟩
        (@Algebra.trace (ZMod p) (ZMod 2) _ _
          (@ZMod.algebra (ZMod 2) _ p (hp ▸ (inferInstance : CharP (ZMod 2) 2))) 1) = -1 := by
    intro p hp
    subst hp
    rw [Subsingleton.elim (ZMod.algebra (ZMod 2) 2) (Algebra.id (ZMod 2)),
      Algebra.trace_self, LinearMap.id_apply, ← Int.cast_one, ZMod.stdAddChar_coe]
    simp only [Int.cast_one, Nat.cast_ofNat]
    have h2 : (2 * (Real.pi : ℂ) * Complex.I * 1 / 2) = Real.pi * Complex.I := by ring
    rw [h2, Complex.exp_pi_mul_I]
  rw [stdInfAddChar_apply, HahnSeries.coeff_single_same]
  exact hgen (ringChar (ZMod 2)) hrc

/-- Evaluation over $\mathbb{F}_2$: $\int_{\mathbb{T}} \psi(\alpha u)\,d\alpha = 0$. -/
theorem integral_unitDisk_X_zmod_two :
    (∫ α : unitDisk (ZMod 2),
      stdInfAddChar (ZMod 2) ((α : LaurentSeries (ZMod 2)) *
        RatFunc.toLaurentInf (ZMod 2) (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Polynomial.X))
      ∂unitDiskMeasure (ZMod 2)) = 0 := by
  rw [integral_unitDisk_stdInfAddChar_poly (ZMod 2) Polynomial.X,
    ite_eq_right (Polynomial.X_ne_zero (R := ZMod 2))]

end ConcreteEvaluations

end PaperLib.LaurentSeries
