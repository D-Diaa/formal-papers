module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality

/-!
# Quasisymmetric Functions: Monomial Profiles, Algebra Structure, Monomial Basis, and Grading

Foundational algebra of quasisymmetric functions `PaperLib.QuasisymmetricFunction R` over any
commutative semiring $R$, realized concretely as bounded-degree formal power series in countably
many indeterminates $x_1, x_2, \dots$ (`MvPowerSeries ℕ+ R`) whose coefficients depend only on
the monomial profile (sorted sequence of positive exponents).

## Main declarations

- **Profiles & series**: `PaperLib.QuasisymmetricFunction.monomWeight`,
  `PaperLib.QuasisymmetricFunction.monomProfile`,
  `PaperLib.QuasisymmetricFunction.compWeight_monomProfile`,
  `PaperLib.QuasisymmetricFunction.stdMonom`,
  `PaperLib.QuasisymmetricFunction.monomProfile_stdMonom`,
  `PaperLib.QuasisymmetricFunction.monomWeight_stdMonom`,
  `PaperLib.QuasisymmetricFunction.monomProfile_eq_iff`,
  `PaperLib.QuasisymmetricFunction.monomSeries`,
  `PaperLib.QuasisymmetricFunction.monomSeries_mul`,
  `PaperLib.QuasisymmetricFunction.mem_span_monomSeries_iff`.
- **Algebra**: `PaperLib.QuasisymmetricFunction`,
  `PaperLib.QuasisymmetricFunction.toPowerSeriesAlgHom`,
  `PaperLib.QuasisymmetricFunction.toPowerSeriesAlgHom_injective`.
- **Monomial basis & duality**: `PaperLib.QuasisymmetricFunction.monomial`,
  `PaperLib.QuasisymmetricFunction.coeffM`, `PaperLib.QuasisymmetricFunction.coeffM_monomial`,
  `PaperLib.QuasisymmetricFunction.ext_coeffM`,
  `PaperLib.QuasisymmetricFunction.eq_sum_coeffM_smul_monomial`,
  `PaperLib.QuasisymmetricFunction.basisM`, `PaperLib.QuasisymmetricFunction.equivNSymQSym`,
  `PaperLib.QuasisymmetricFunction.monomial_mul`.
- **Grading**: `PaperLib.QuasisymmetricFunction.grade`,
  `PaperLib.QuasisymmetricFunction.instGradedAlgebra`,
  `PaperLib.QuasisymmetricFunction.monomial_mem_grade`.
- **Truncation, evaluation & witnesses**: `PaperLib.QuasisymmetricFunction.truncVars`,
  `PaperLib.QuasisymmetricFunction.evalFirstOne`,
  `PaperLib.QuasisymmetricFunction.evalFirstOne_monomial`,
  `PaperLib.QuasisymmetricFunction.monomial_one_mul_monomial_one`,
  `PaperLib.QuasisymmetricFunction.evalFirstOne_monomial_one_one`.
-/

public section

namespace PaperLib

namespace QuasisymmetricFunction

section Profiles

/-- The total degree (weight) of a finitely supported exponent vector `d : ℕ+ →₀ ℕ`. -/
@[expose] def monomWeight (d : ℕ+ →₀ ℕ) : ℕ := d.sum fun _ e ↦ e

/-- Definitional expansion of `QuasisymmetricFunction.monomWeight`. -/
theorem monomWeight_def (d : ℕ+ →₀ ℕ) : monomWeight d = d.sum fun _ e ↦ e := rfl

@[simp] theorem monomWeight_zero : monomWeight 0 = 0 :=
  map_zero (Finsupp.degree : (ℕ+ →₀ ℕ) →+ ℕ)

@[simp] theorem monomWeight_add (d₁ d₂ : ℕ+ →₀ ℕ) :
    monomWeight (d₁ + d₂) = monomWeight d₁ + monomWeight d₂ :=
  map_add (Finsupp.degree : (ℕ+ →₀ ℕ) →+ ℕ) d₁ d₂

@[simp] theorem monomWeight_single (k : ℕ+) (e : ℕ) : monomWeight (Finsupp.single k e) = e :=
  Finsupp.degree_single k e

@[simp] theorem monomWeight_eq_zero_iff {d : ℕ+ →₀ ℕ} : monomWeight d = 0 ↔ d = 0 :=
  Finsupp.degree_eq_zero_iff d

@[simp] theorem monomWeight_mapDomain {ι : Type*} (f : ι → ℕ+) (q : ι →₀ ℕ) :
    monomWeight (Finsupp.mapDomain f q) = q.degree := Finsupp.degree_mapDomain f q

@[simp] theorem monomWeight_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ+ →₀ ℕ) :
    monomWeight (∑ i ∈ s, f i) = ∑ i ∈ s, monomWeight (f i) :=
  map_sum (Finsupp.degree : (ℕ+ →₀ ℕ) →+ ℕ) f s

/-- The monomial profile (flattening) of an exponent vector `d : ℕ+ →₀ ℕ`, reading nonzero
exponents in increasing order of variable index. -/
@[expose] def monomProfile (d : ℕ+ →₀ ℕ) : List ℕ+ :=
  (d.support.sort (· ≤ ·)).map fun k ↦
    Nat.toPNat (max 1 (d k)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (d k)))

/-- Definitional expansion of `QuasisymmetricFunction.monomProfile`. -/
theorem monomProfile_def (d : ℕ+ →₀ ℕ) :
    monomProfile d = (d.support.sort (· ≤ ·)).map fun k ↦
      Nat.toPNat (max 1 (d k)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (d k))) := rfl

@[simp] theorem monomProfile_zero : monomProfile 0 = [] := by
  rw [monomProfile_def, Finsupp.support_zero, Finset.sort_empty, List.map_nil]

@[simp] theorem length_monomProfile (d : ℕ+ →₀ ℕ) : (monomProfile d).length = d.support.card := by
  rw [monomProfile_def, List.length_map, Finset.length_sort]

@[simp] theorem monomProfile_eq_nil_iff {d : ℕ+ →₀ ℕ} : monomProfile d = [] ↔ d = 0 := by
  rw [← List.length_eq_zero_iff, length_monomProfile, Finset.card_eq_zero, Finsupp.support_eq_empty]

@[simp] theorem monomProfile_single (k a : ℕ+) :
    monomProfile (Finsupp.single k (a : ℕ)) = [a] := by
  have hs : (Finsupp.single k (a : ℕ)).support = {k} := by ext x; simp [a.ne_zero]
  rw [monomProfile_def, hs, Finset.sort_singleton, List.map_singleton]
  exact congrArg ([·]) (PNat.eq (by simp [Nat.toPNat, max_eq_right (Nat.succ_le_of_lt a.pos)]))

/-- The composition weight of `monomProfile d` equals `monomWeight d`. -/
@[simp] theorem compWeight_monomProfile (d : ℕ+ →₀ ℕ) :
    NSym.compWeight (monomProfile d) = monomWeight d := by
  rw [NSym.compWeight_def, monomProfile_def, List.map_map, monomWeight_def, Finsupp.sum]
  have hcongr : ((d.support.sort (· ≤ ·)).map (PNat.val ∘ fun k ↦ Nat.toPNat (max 1 (d k))
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (d k))))) =
      (d.support.sort (· ≤ ·)).map (d : ℕ+ → ℕ) := List.map_congr_left fun k hk ↦
    max_eq_right (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hk)))
  rw [hcongr, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl

private theorem monomProfile_mapDomain {k : ℕ} (e : Fin k ↪o ℕ+) (q : Fin k →₀ ℕ) :
    monomProfile (Finsupp.mapDomain e q) = (q.support.sort (· ≤ ·)).map fun r ↦
      Nat.toPNat (max 1 (q r)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (q r))) := by
  have hsupp : (Finsupp.mapDomain e q).support = q.support.map e.toEmbedding :=
    Finsupp.support_mapDomain_embedding e.toEmbedding q
  have hsort : (q.support.map e.toEmbedding).sort (· ≤ ·) = (q.support.sort (· ≤ ·)).map e :=
    (StrictMonoOn.map_finsetSort e.toEmbedding q.support (e.strictMono.strictMonoOn _)).symm
  rw [monomProfile_def, hsupp, hsort, List.map_map]
  refine List.map_congr_left fun r _ ↦ PNat.eq ?_
  change max 1 ((Finsupp.mapDomain e q) (e r)) = max 1 (q r)
  rw [Finsupp.mapDomain_apply_of_injective e.injective]

private lemma mapDomain_finset_sum {ι : Type*} (e : ι → ℕ+) (f : ι → ℕ) (s : Finset ι) :
    Finsupp.mapDomain e (∑ r ∈ s, Finsupp.single r (f r)) =
      ∑ r ∈ s, Finsupp.single (e r) (f r) := by
  rw [← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finsupp.mapDomain_single

private theorem mapDomain_orderEmbOfFin_eq (d : ℕ+ →₀ ℕ) :
    let e := d.support.orderEmbOfFin (length_monomProfile d).symm
    d = Finsupp.mapDomain e
      (∑ r : Fin (monomProfile d).length, Finsupp.single r ((monomProfile d).get r : ℕ)) := by
  intro e; ext x; rw [mapDomain_finset_sum]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hx : x ∈ d.support
  · rcases (Finset.range_orderEmbOfFin d.support (length_monomProfile d).symm).symm.subset hx
      with ⟨r, rfl⟩
    rw [Finset.sum_eq_single r (fun _ _ hne ↦ ite_eq_right fun heq ↦ hne (e.injective heq))
      (fun hr ↦ absurd (Finset.mem_univ r) hr), ite_eq_left rfl]
    have hget : ((monomProfile d).get r : ℕ) = max 1 (d ((d.support.sort (· ≤ ·))[r.1]'(by
        rw [Finset.length_sort, ← length_monomProfile]; exact r.2))) := by
      change ((monomProfile d)[r.1]'r.2 : ℕ) = _
      simp only [monomProfile_def, List.getElem_map]; rfl
    have he : e r = (d.support.sort (· ≤ ·))[r.1]'(by
        rw [Finset.length_sort, ← length_monomProfile]; exact r.2) :=
      Finset.orderEmbOfFin_apply d.support (length_monomProfile d).symm r
    rw [hget, ← he]; exact (max_eq_right (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))).symm
  · have hx' : x ∉ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    rw [Finsupp.notMem_support_iff.mp hx]
    exact (Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq ↦ hx' ⟨r, heq⟩).symm

/-- Characterization of `monomProfile d = α` via a strictly increasing variable assignment. -/
theorem monomProfile_eq_iff (d : ℕ+ →₀ ℕ) (α : List ℕ+) :
    monomProfile d = α ↔ ∃ i : Fin α.length → ℕ+, StrictMono i ∧
      d = ∑ r : Fin α.length, Finsupp.single (i r) (α.get r : ℕ) := by
  constructor
  · rintro rfl
    refine ⟨d.support.orderEmbOfFin (length_monomProfile d).symm,
      (d.support.orderEmbOfFin _).strictMono, ?_⟩
    conv_lhs => rw [mapDomain_orderEmbOfFin_eq d]
    exact mapDomain_finset_sum _ _ _
  · rintro ⟨i, hi, rfl⟩
    let e : Fin α.length ↪o ℕ+ := OrderEmbedding.ofStrictMono i hi
    set q : Fin α.length →₀ ℕ := ∑ r : Fin α.length, Finsupp.single r (α.get r : ℕ)
    rw [show (∑ r : Fin α.length, Finsupp.single (i r) (α.get r : ℕ)) = Finsupp.mapDomain e q
      from (mapDomain_finset_sum e _ _).symm, monomProfile_mapDomain]
    have hq_val : ∀ r : Fin α.length, q r = (α.get r : ℕ) := fun r ↦ by
      simp [q, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hq_supp : q.support = Finset.univ := by ext r; simp [Finsupp.mem_support_iff, hq_val]
    rw [hq_supp, Fin.sort_univ]; refine List.ext_get (by simp) fun n _ hn2 ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
    apply PNat.eq; change max 1 (q ⟨n, hn2⟩) = (α[n] : ℕ)
    rw [hq_val ⟨n, hn2⟩]; exact max_eq_right (α.get ⟨n, hn2⟩).pos

/-- The standard monomial exponent vector `stdMonom α` placing `α_r` at $x_{r+1}$. -/
@[expose] noncomputable def stdMonom (α : List ℕ+) : ℕ+ →₀ ℕ :=
  ∑ i : Fin α.length, Finsupp.single (Nat.toPNat (i.1 + 1) (Nat.succ_pos _)) (α.get i : ℕ)

/-- Definitional expansion of `QuasisymmetricFunction.stdMonom`. -/
theorem stdMonom_def (α : List ℕ+) : stdMonom α =
    ∑ i : Fin α.length, Finsupp.single (Nat.toPNat (i.1 + 1) (Nat.succ_pos _)) (α.get i : ℕ) :=
  rfl

@[simp] theorem stdMonom_nil : stdMonom [] = 0 := by
  simp only [stdMonom_def, List.length_nil, Fin.sum_univ_zero]

@[simp] theorem monomProfile_stdMonom (α : List ℕ+) : monomProfile (stdMonom α) = α :=
  (monomProfile_eq_iff (stdMonom α) α).mpr
    ⟨fun i ↦ Nat.toPNat (i.1 + 1) (Nat.succ_pos _), fun _ _ h ↦ Nat.succ_lt_succ h, stdMonom_def α⟩

@[simp] theorem monomWeight_stdMonom (α : List ℕ+) :
    monomWeight (stdMonom α) = NSym.compWeight α := by
  rw [← compWeight_monomProfile, monomProfile_stdMonom]

/-- Injectivity of the standard monomial embedding `stdMonom : List ℕ+ → (ℕ+ →₀ ℕ)`. -/
theorem stdMonom_injective : Function.Injective stdMonom := fun _ _ h ↦ by
  have hp := congrArg monomProfile h; rwa [monomProfile_stdMonom, monomProfile_stdMonom] at hp

@[simp] theorem stdMonom_inj {α β : List ℕ+} : stdMonom α = stdMonom β ↔ α = β :=
  stdMonom_injective.eq_iff

private def stdEmb (k : ℕ) : Fin k ↪o ℕ+ :=
  OrderEmbedding.ofStrictMono (fun i ↦ Nat.toPNat (i.1 + 1) (Nat.succ_pos _))
    fun _ _ h ↦ Nat.succ_lt_succ h

/-- The monomial quasisymmetric formal power series $M_\alpha \in R[[x_1, x_2, \dots]]$. -/
@[expose] noncomputable def monomSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    MvPowerSeries ℕ+ R :=
  fun d ↦ if monomProfile d = α then 1 else 0

section MonomSeries

variable {R : Type*} [CommSemiring R]

@[simp] theorem coeff_monomSeries (α : List ℕ+) (d : ℕ+ →₀ ℕ) :
    (monomSeries R α).coeff d = if monomProfile d = α then 1 else 0 := rfl

@[simp] theorem monomSeries_nil : monomSeries R [] = 1 := by
  classical ext d; simp only [coeff_monomSeries, MvPowerSeries.coeff_one, monomProfile_eq_nil_iff]

/-- Degree bound for `monomSeries R α`: coefficients of weight above `NSym.compWeight α` vanish. -/
theorem isBoundedDegree_monomSeries (α : List ℕ+) :
    ∀ d : ℕ+ →₀ ℕ, NSym.compWeight α < monomWeight d → (monomSeries R α).coeff d = 0 := by
  intro d hd; rw [coeff_monomSeries, ite_eq_right_iff]; intro hprof
  rw [← hprof, compWeight_monomProfile] at hd; exact (lt_irrefl _ hd).elim

/-- Profile invariance of `monomSeries R α`. -/
theorem isQuasisymmetric_monomSeries (α : List ℕ+) :
    ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ →
      (monomSeries R α).coeff d₁ = (monomSeries R α).coeff d₂ := fun _ _ hprof ↦ by
  rw [coeff_monomSeries, coeff_monomSeries, hprof]

/-- Degree bound for constant formal power series `MvPowerSeries.C r`. -/
theorem isBoundedDegree_C (r : R) :
    ∀ d : ℕ+ →₀ ℕ, 0 < monomWeight d → (MvPowerSeries.C r).coeff d = 0 :=
  fun _ hd ↦ MvPowerSeries.coeff_C_of_ne_zero (fun h ↦ by simp [h] at hd) r

/-- Profile invariance of constant formal power series `MvPowerSeries.C r`. -/
theorem isQuasisymmetric_C (r : R) :
    ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ →
      (MvPowerSeries.C r).coeff d₁ = (MvPowerSeries.C r).coeff d₂ := fun _ _ hprof ↦ by
  classical rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  simp only [← monomProfile_eq_nil_iff, hprof]

private theorem sum_monomSeries_eq_of_subset {f : MvPowerSeries ℕ+ R} (S : Finset (List ℕ+))
    (hS : ∀ d : ℕ+ →₀ ℕ, f.coeff d ≠ 0 → monomProfile d ∈ S)
    (hq : ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → f.coeff d₁ = f.coeff d₂) :
    f = ∑ α ∈ S, f.coeff (stdMonom α) • monomSeries R α := by
  classical
  ext d; rw [map_sum]
  simp only [MvPowerSeries.coeff_smul, coeff_monomSeries, mul_ite, mul_one, mul_zero]
  by_cases hmem : monomProfile d ∈ S
  · rw [Finset.sum_eq_single (monomProfile d) (fun _ _ hne ↦ ite_eq_right hne.symm)
      (fun h ↦ absurd hmem h), ite_eq_left rfl]
    exact hq d (stdMonom (monomProfile d)) (monomProfile_stdMonom _).symm
  · rw [show f.coeff d = 0 from by_contra fun hnz ↦ hmem (hS d hnz)]
    symm; exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun hprof ↦
      by rw [hprof] at hmem; exact hmem hα

private theorem eq_sum_compsOfWeight_monomSeries {f : MvPowerSeries ℕ+ R} {n : ℕ}
    (hn : ∀ d : ℕ+ →₀ ℕ, monomWeight d ≠ n → f.coeff d = 0)
    (hq : ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → f.coeff d₁ = f.coeff d₂) :
    f = ∑ α ∈ NSym.compsOfWeight n, f.coeff (stdMonom α) • monomSeries R α :=
  sum_monomSeries_eq_of_subset _ (fun d hnz ↦ NSym.mem_compsOfWeight_iff.mpr
    ((compWeight_monomProfile d).trans (by_contra fun hne ↦ hnz (hn d hne)))) hq

/-- A formal power series lies in the `R`-span of `{monomSeries R α}` iff it has bounded degree
and quasisymmetric coefficients. -/
theorem mem_span_monomSeries_iff {f : MvPowerSeries ℕ+ R} :
    f ∈ Submodule.span R (Set.range (monomSeries R)) ↔
      (∃ N : ℕ, ∀ d : ℕ+ →₀ ℕ, N < monomWeight d → f.coeff d = 0) ∧
      (∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → f.coeff d₁ = f.coeff d₂) := by
  constructor
  · refine Submodule.span_induction (fun _ ⟨α, hα⟩ ↦ hα ▸
        ⟨⟨NSym.compWeight α, isBoundedDegree_monomSeries α⟩, isQuasisymmetric_monomSeries α⟩)
      ⟨⟨0, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩
      (fun x y _ _ ⟨⟨N₁, hN₁⟩, hq₁⟩ ⟨⟨N₂, hN₂⟩, hq₂⟩ ↦ ⟨⟨max N₁ N₂, fun d hd ↦ by
        rw [map_add, hN₁ d (lt_of_le_of_lt (le_max_left _ _) hd),
          hN₂ d (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]⟩,
        fun _ _ hp ↦ by rw [map_add, map_add, hq₁ _ _ hp, hq₂ _ _ hp]⟩)
      (fun c x _ ⟨⟨N, hN⟩, hq⟩ ↦ ⟨⟨N, fun d hd ↦ by rw [MvPowerSeries.coeff_smul, hN d hd,
        mul_zero]⟩, fun _ _ hp ↦ by rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul,
          hq _ _ hp]⟩)
  · rintro ⟨⟨N, hN⟩, hq⟩
    rw [sum_monomSeries_eq_of_subset ((Finset.range (N + 1)).biUnion NSym.compsOfWeight)
      (fun d hnz ↦ Finset.mem_biUnion.mpr ⟨monomWeight d, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (not_lt.mp fun hlt ↦ hnz (hN d hlt))),
        NSym.mem_compsOfWeight_iff.mpr (compWeight_monomProfile d)⟩) hq]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Reindexing `Finset.antidiagonal (Finsupp.mapDomain e w)` along an injection `e : ι → ℕ+`. -/
theorem sum_antidiagonal_mapDomain {ι : Type*} [DecidableEq ι] (e : ι → ℕ+)
    (he : Function.Injective e) (w : ι →₀ ℕ) (F : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) → R) :
    (∑ p ∈ Finset.antidiagonal (Finsupp.mapDomain e w), F p) =
      ∑ q ∈ Finset.antidiagonal w, F (Finsupp.mapDomain e q.1, Finsupp.mapDomain e q.2) := by
  symm
  refine Finset.sum_nbij' (fun q ↦ (Finsupp.mapDomain e q.1, Finsupp.mapDomain e q.2))
    (fun p ↦ (Finsupp.comapDomain e p.1 he.injOn, Finsupp.comapDomain e p.2 he.injOn))
    (fun q hq ↦ by rw [Finset.mem_antidiagonal] at hq ⊢; rw [← Finsupp.mapDomain_add, hq])
    (fun p hp ↦ by
      rw [Finset.mem_antidiagonal] at hp ⊢
      rw [← Finsupp.comapDomain_add_of_injective he, hp, Finsupp.comapDomain_mapDomain e he])
    (fun q _ ↦ by ext <;> simp [Finsupp.comapDomain_mapDomain e he])
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_antidiagonal] at hp
  have hsub : ∀ p₀ : ℕ+ →₀ ℕ, p₀ ≤ Finsupp.mapDomain e w → ↑p₀.support ⊆ Set.range e :=
    fun p₀ hp₀ x hx ↦ by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hx
      (Nat.le_zero.mp ((Finsupp.mapDomain_of_notMem_range w x hnot) ▸ hp₀ x))
  have hp1 : p.1 ≤ Finsupp.mapDomain e w := fun x ↦ by rw [← hp]; exact Nat.le_add_right _ _
  have hp2 : p.2 ≤ Finsupp.mapDomain e w := fun x ↦ by rw [← hp]; exact Nat.le_add_left _ _
  ext <;> simp [Finsupp.mapDomain_comapDomain e he _ (hsub _ hp1),
    Finsupp.mapDomain_comapDomain e he _ (hsub _ hp2)]

private theorem coeff_mul_eq_coeff_stdMonom_of_isQuasisymmetric {f g : MvPowerSeries ℕ+ R}
    (hf : ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → f.coeff d₁ = f.coeff d₂)
    (hg : ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → g.coeff d₁ = g.coeff d₂)
    (d : ℕ+ →₀ ℕ) : (f * g).coeff d = (f * g).coeff (stdMonom (monomProfile d)) := by
  set γ := monomProfile d
  let w : Fin γ.length →₀ ℕ := ∑ r : Fin γ.length, Finsupp.single r (γ.get r : ℕ)
  let e : Fin γ.length ↪o ℕ+ := d.support.orderEmbOfFin (length_monomProfile d).symm
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, mapDomain_orderEmbOfFin_eq d,
    show stdMonom γ = Finsupp.mapDomain (⇑(stdEmb γ.length)) w from
      (mapDomain_finset_sum _ _ _).symm,
    sum_antidiagonal_mapDomain (⇑e) e.injective w,
    sum_antidiagonal_mapDomain (⇑(stdEmb γ.length)) (stdEmb γ.length).injective w]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only
  have h1 :=
    (monomProfile_mapDomain e q.1).trans (monomProfile_mapDomain (stdEmb γ.length) q.1).symm
  have h2 :=
    (monomProfile_mapDomain e q.2).trans (monomProfile_mapDomain (stdEmb γ.length) q.2).symm
  rw [hf _ _ h1, hg _ _ h2]

/-- Degree bound for the product of two bounded-degree multivariate power series. -/
theorem isBoundedDegree_mul_powerSeries {f g : MvPowerSeries ℕ+ R} {N₁ N₂ : ℕ}
    (hf : ∀ d : ℕ+ →₀ ℕ, N₁ < monomWeight d → f.coeff d = 0)
    (hg : ∀ d : ℕ+ →₀ ℕ, N₂ < monomWeight d → g.coeff d = 0) :
    ∀ d : ℕ+ →₀ ℕ, N₁ + N₂ < monomWeight d → (f * g).coeff d = 0 := by
  classical
  intro d hd; rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hw : monomWeight p.1 + monomWeight p.2 = monomWeight d := by rw [← monomWeight_add, hp]
  by_cases h1 : N₁ < monomWeight p.1
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

/-- Profile invariance for the product of two quasisymmetric power series. -/
theorem isQuasisymmetric_mul_powerSeries {f g : MvPowerSeries ℕ+ R}
    (hf : ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → f.coeff d₁ = f.coeff d₂)
    (hg : ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → g.coeff d₁ = g.coeff d₂) :
    ∀ d₁ d₂ : ℕ+ →₀ ℕ, monomProfile d₁ = monomProfile d₂ → (f * g).coeff d₁ = (f * g).coeff d₂ :=
  fun d₁ d₂ hprof ↦ by rw [coeff_mul_eq_coeff_stdMonom_of_isQuasisymmetric hf hg d₁,
    coeff_mul_eq_coeff_stdMonom_of_isQuasisymmetric hf hg d₂, hprof]

/-- Product of two monomial quasisymmetric power series on `NSym.compsOfWeight`. -/
theorem monomSeries_mul (α β : List ℕ+) :
    monomSeries R α * monomSeries R β =
      ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α + NSym.compWeight β),
        ((monomSeries R α * monomSeries R β).coeff (stdMonom γ)) • monomSeries R γ := by
  classical
  refine eq_sum_compsOfWeight_monomSeries (fun d hd ↦ ?_)
    (isQuasisymmetric_mul_powerSeries (isQuasisymmetric_monomSeries α)
      (isQuasisymmetric_monomSeries β))
  rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hw : monomWeight p.1 + monomWeight p.2 = monomWeight d := by rw [← monomWeight_add, hp]
  by_cases h1 : monomProfile p.1 = α
  · have hw1 : monomWeight p.1 = NSym.compWeight α := by rw [← compWeight_monomProfile, h1]
    have h2 : monomProfile p.2 ≠ β := fun h2 ↦ hd (by
      have hw2 : monomWeight p.2 = NSym.compWeight β := by rw [← compWeight_monomProfile, h2]
      omega)
    rw [coeff_monomSeries, coeff_monomSeries, ite_eq_right h2, mul_zero]
  · rw [coeff_monomSeries, ite_eq_right h1, zero_mul]

end MonomSeries

end Profiles

end QuasisymmetricFunction

/-! ### The Algebra `QuasisymmetricFunction R` -/

/-- The algebra of quasisymmetric functions over a commutative semiring `R`, realized as bounded-
degree formal power series in `MvPowerSeries ℕ+ R` whose coefficients depend only on the
monomial profile. -/
@[ext]
structure QuasisymmetricFunction (R : Type*) [Semiring R] where
  /-- The underlying multivariate formal power series in countably many variables $x_1, x_2, \dots$.
  -/
  toPowerSeries : MvPowerSeries ℕ+ R
  /-- Boundedness of total degree: coefficients vanish above some total degree `N`. -/
  isBoundedDegree :
    ∃ N : ℕ, ∀ d : ℕ+ →₀ ℕ, N < QuasisymmetricFunction.monomWeight d → toPowerSeries.coeff d = 0
  /-- Quasisymmetric invariance: coefficients depend only on the monomial profile. -/
  isQuasisymmetric :
    ∀ d₁ d₂ : ℕ+ →₀ ℕ,
      QuasisymmetricFunction.monomProfile d₁ = QuasisymmetricFunction.monomProfile d₂ →
      toPowerSeries.coeff d₁ = toPowerSeries.coeff d₂

namespace QuasisymmetricFunction

section AlgebraStructure

variable {R : Type*} [CommSemiring R]

/-- `toPowerSeries : QuasisymmetricFunction R → MvPowerSeries ℕ+ R` is injective. -/
theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : QuasisymmetricFunction R → MvPowerSeries ℕ+ R) :=
  fun _ _ h ↦ QuasisymmetricFunction.ext h

noncomputable instance : Zero (QuasisymmetricFunction R) :=
  ⟨⟨0, ⟨0, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩⟩

noncomputable instance : One (QuasisymmetricFunction R) :=
  ⟨⟨1, ⟨0, isBoundedDegree_C (1 : R)⟩, isQuasisymmetric_C (1 : R)⟩⟩

noncomputable instance : Add (QuasisymmetricFunction R) :=
  ⟨fun f g ↦ ⟨f.toPowerSeries + g.toPowerSeries,
    ⟨max f.isBoundedDegree.choose g.isBoundedDegree.choose, fun d hd ↦ by
      rw [map_add, f.isBoundedDegree.choose_spec d (lt_of_le_of_lt (le_max_left _ _) hd),
        g.isBoundedDegree.choose_spec d (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]⟩,
    fun _ _ h ↦ by rw [map_add, map_add, f.isQuasisymmetric _ _ h, g.isQuasisymmetric _ _ h]⟩⟩

noncomputable instance : Mul (QuasisymmetricFunction R) :=
  ⟨fun f g ↦ ⟨f.toPowerSeries * g.toPowerSeries,
    ⟨f.isBoundedDegree.choose + g.isBoundedDegree.choose,
      isBoundedDegree_mul_powerSeries f.isBoundedDegree.choose_spec g.isBoundedDegree.choose_spec⟩,
    isQuasisymmetric_mul_powerSeries f.isQuasisymmetric g.isQuasisymmetric⟩⟩

instance {S : Type*} [Semiring S] [Module S R] : SMul S (QuasisymmetricFunction R) :=
  ⟨fun s f ↦ ⟨fun d ↦ s • f.toPowerSeries d,
    ⟨f.isBoundedDegree.choose, fun d hd ↦ by
      change s • f.toPowerSeries.coeff d = 0
      rw [f.isBoundedDegree.choose_spec d hd, smul_zero]⟩,
    fun d₁ d₂ h ↦ by
      change s • f.toPowerSeries.coeff d₁ = s • f.toPowerSeries.coeff d₂
      rw [f.isQuasisymmetric d₁ d₂ h]⟩⟩

noncomputable instance : NatCast (QuasisymmetricFunction R) :=
  ⟨fun n ↦ ⟨(n : MvPowerSeries ℕ+ R), ⟨0, isBoundedDegree_C (n : R)⟩, isQuasisymmetric_C (n : R)⟩⟩

noncomputable instance : Pow (QuasisymmetricFunction R) ℕ :=
  ⟨fun f n ↦ Nat.rec 1 (fun _ acc ↦ acc * f) n⟩

@[simp] theorem toPowerSeries_pow (f : QuasisymmetricFunction R) (n : ℕ) :
    (f ^ n).toPowerSeries = f.toPowerSeries ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => change (f ^ n * f).toPowerSeries = _; rw [pow_succ]; exact congrArg (· * _) ih

noncomputable instance : CommSemiring (QuasisymmetricFunction R) :=
  toPowerSeries_injective.commSemiring toPowerSeries rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) toPowerSeries_pow (fun _ ↦ rfl)

@[simp] theorem toPowerSeries_zero : (0 : QuasisymmetricFunction R).toPowerSeries = 0 := rfl

@[simp] theorem toPowerSeries_one : (1 : QuasisymmetricFunction R).toPowerSeries = 1 := rfl

@[simp] theorem toPowerSeries_add (f g : QuasisymmetricFunction R) :
    (f + g).toPowerSeries = f.toPowerSeries + g.toPowerSeries := rfl

@[simp] theorem toPowerSeries_mul (f g : QuasisymmetricFunction R) :
    (f * g).toPowerSeries = f.toPowerSeries * g.toPowerSeries := rfl

@[simp] theorem toPowerSeries_smul {S : Type*} [Semiring S] [Module S R] (s : S)
    (f : QuasisymmetricFunction R) :
    (s • f).toPowerSeries = s • f.toPowerSeries := rfl

@[simp] theorem toPowerSeries_natCast (n : ℕ) :
    (n : QuasisymmetricFunction R).toPowerSeries = (n : MvPowerSeries ℕ+ R) := rfl

noncomputable instance : Algebra R (QuasisymmetricFunction R) where
  algebraMap :=
    { toFun := fun r ↦ ⟨MvPowerSeries.C r, ⟨0, isBoundedDegree_C r⟩, isQuasisymmetric_C r⟩
      map_one' := QuasisymmetricFunction.ext rfl
      map_mul' := fun r s ↦ QuasisymmetricFunction.ext (map_mul MvPowerSeries.C r s)
      map_zero' := QuasisymmetricFunction.ext (map_zero MvPowerSeries.C)
      map_add' := fun r s ↦ QuasisymmetricFunction.ext (map_add MvPowerSeries.C r s) }
  commutes' _ _ := mul_comm _ _
  smul_def' r f := QuasisymmetricFunction.ext (MvPowerSeries.smul_eq_C_mul f.toPowerSeries r)

@[simp] theorem toPowerSeries_algebraMap (r : R) :
    (algebraMap R (QuasisymmetricFunction R) r).toPowerSeries = MvPowerSeries.C r := rfl

@[simp] theorem toPowerSeries_sum {ι : Type*} (s : Finset ι) (f : ι → QuasisymmetricFunction R) :
    (∑ i ∈ s, f i).toPowerSeries = ∑ i ∈ s, (f i).toPowerSeries := by
  induction s using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]

/-- Canonical injective `R`-algebra embedding `QuasisymmetricFunction R →ₐ[R] MvPowerSeries ℕ+ R`.
-/
@[expose] noncomputable def toPowerSeriesAlgHom :
    QuasisymmetricFunction R →ₐ[R] MvPowerSeries ℕ+ R where
  toFun := toPowerSeries; map_one' := rfl; map_mul' _ _ := rfl
  map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp] theorem toPowerSeriesAlgHom_apply (f : QuasisymmetricFunction R) :
    toPowerSeriesAlgHom f = f.toPowerSeries := rfl

/-- `QuasisymmetricFunction.toPowerSeriesAlgHom` is injective. -/
theorem toPowerSeriesAlgHom_injective : Function.Injective (toPowerSeriesAlgHom (R := R)) :=
  toPowerSeries_injective

instance [Nontrivial R] : Nontrivial (QuasisymmetricFunction R) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun f : QuasisymmetricFunction R ↦
    f.toPowerSeries.coeff 0) h)⟩⟩

end AlgebraStructure

section RingStructure

variable {R : Type*} [CommRing R]

noncomputable instance : Neg (QuasisymmetricFunction R) :=
  ⟨fun f ↦ ⟨-f.toPowerSeries, ⟨f.isBoundedDegree.choose, fun d hd ↦ by
    rw [map_neg, f.isBoundedDegree.choose_spec d hd, neg_zero]⟩,
    fun _ _ h ↦ by rw [map_neg, map_neg, f.isQuasisymmetric _ _ h]⟩⟩

noncomputable instance : Sub (QuasisymmetricFunction R) :=
  ⟨fun f g ↦ ⟨f.toPowerSeries - g.toPowerSeries,
    ⟨max f.isBoundedDegree.choose g.isBoundedDegree.choose, fun d hd ↦ by
      rw [map_sub, f.isBoundedDegree.choose_spec d (lt_of_le_of_lt (le_max_left _ _) hd),
        g.isBoundedDegree.choose_spec d (lt_of_le_of_lt (le_max_right _ _) hd), sub_zero]⟩,
    fun _ _ h ↦ by rw [map_sub, map_sub, f.isQuasisymmetric _ _ h, g.isQuasisymmetric _ _ h]⟩⟩

noncomputable instance : IntCast (QuasisymmetricFunction R) :=
  ⟨fun n ↦ ⟨(n : MvPowerSeries ℕ+ R), ⟨0, fun d hd ↦ by
    rw [← map_intCast (algebraMap R (MvPowerSeries ℕ+ R)), ← MvPowerSeries.c_eq_algebraMap]
    exact isBoundedDegree_C (n : R) d hd⟩, fun d₁ d₂ h ↦ by
    rw [← map_intCast (algebraMap R (MvPowerSeries ℕ+ R)), ← MvPowerSeries.c_eq_algebraMap]
    exact isQuasisymmetric_C (n : R) d₁ d₂ h⟩⟩

noncomputable instance : CommRing (QuasisymmetricFunction R) :=
  toPowerSeries_injective.commRing toPowerSeries rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) toPowerSeries_pow
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem toPowerSeries_neg (f : QuasisymmetricFunction R) :
    (-f).toPowerSeries = -f.toPowerSeries := rfl

@[simp] theorem toPowerSeries_sub (f g : QuasisymmetricFunction R) :
    (f - g).toPowerSeries = f.toPowerSeries - g.toPowerSeries := rfl

@[simp] theorem toPowerSeries_intCast (n : ℤ) :
    (n : QuasisymmetricFunction R).toPowerSeries = (n : MvPowerSeries ℕ+ R) := rfl

end RingStructure

section MonomialBasis

variable {R : Type*} [CommSemiring R]

/-- The monomial quasisymmetric function $M_\alpha \in \mathrm{QSym}(R)$ indexed by `α : List ℕ+`.
-/
@[expose] noncomputable def monomial (α : List ℕ+) : QuasisymmetricFunction R where
  toPowerSeries := monomSeries R α
  isBoundedDegree := ⟨NSym.compWeight α, isBoundedDegree_monomSeries α⟩
  isQuasisymmetric := isQuasisymmetric_monomSeries α

/-- Definitional expansion of `QuasisymmetricFunction.monomial`. -/
theorem monomial_def (α : List ℕ+) : (monomial α : QuasisymmetricFunction R) =
    ⟨monomSeries R α, ⟨NSym.compWeight α, isBoundedDegree_monomSeries α⟩,
      isQuasisymmetric_monomSeries α⟩ := rfl

@[simp] theorem toPowerSeries_monomial (α : List ℕ+) :
    (monomial α : QuasisymmetricFunction R).toPowerSeries = monomSeries R α := rfl

@[simp] theorem monomial_nil : (monomial ([] : List ℕ+) : QuasisymmetricFunction R) = 1 :=
  QuasisymmetricFunction.ext monomSeries_nil

/-- The $R$-linear coordinate functional extracting the coefficient of $M_\alpha$ in `f`. -/
@[expose] noncomputable def coeffM (α : List ℕ+) : QuasisymmetricFunction R →ₗ[R] R where
  toFun f := f.toPowerSeries.coeff (stdMonom α); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Definitional expansion of `QuasisymmetricFunction.coeffM`. -/
theorem coeffM_def (α : List ℕ+) (f : QuasisymmetricFunction R) :
    coeffM α f = f.toPowerSeries.coeff (stdMonom α) := rfl

/-- Any power series coefficient of `f` at `d` equals `coeffM (monomProfile d) f`. -/
theorem coeff_eq_coeffM (f : QuasisymmetricFunction R) (d : ℕ+ →₀ ℕ) :
    f.toPowerSeries.coeff d = coeffM (monomProfile d) f :=
  f.isQuasisymmetric d (stdMonom (monomProfile d)) (monomProfile_stdMonom _).symm

@[simp] theorem coeffM_monomial (α β : List ℕ+) :
    coeffM α (monomial β : QuasisymmetricFunction R) = if β = α then 1 else 0 := by
  rw [coeffM_def, toPowerSeries_monomial, coeff_monomSeries, monomProfile_stdMonom]
  exact if_congr eq_comm rfl rfl

/-- Two quasisymmetric functions are equal iff all their `coeffM` coordinates agree. -/
theorem ext_coeffM {f g : QuasisymmetricFunction R}
    (h : ∀ α : List ℕ+, coeffM α f = coeffM α g) : f = g :=
  QuasisymmetricFunction.ext <| MvPowerSeries.ext fun d ↦ by
    rw [coeff_eq_coeffM, coeff_eq_coeffM, h (monomProfile d)]

/-- Injectivity of `monomial` over a nontrivial commutative semiring. -/
theorem monomial_injective [Nontrivial R] : Function.Injective (monomial (R := R)) := by
  intro α β h; have hc := congrArg (coeffM α) h
  rw [coeffM_monomial, coeffM_monomial, ite_eq_left rfl] at hc
  by_contra hne; rw [ite_eq_right (fun heq ↦ hne heq.symm)] at hc; exact one_ne_zero hc

@[simp] theorem monomial_inj [Nontrivial R] {α β : List ℕ+} :
    (monomial α : QuasisymmetricFunction R) = monomial β ↔ α = β := monomial_injective.eq_iff

@[simp] theorem monomial_ne_zero [Nontrivial R] (α : List ℕ+) :
    (monomial α : QuasisymmetricFunction R) ≠ 0 := by
  intro h; have hc := congrArg (coeffM α) h
  rw [coeffM_monomial, ite_eq_left rfl, map_zero] at hc; exact one_ne_zero hc

private lemma coeffM_eq_zero_of_lt {f : QuasisymmetricFunction R} {N : ℕ}
    (hN : ∀ d : ℕ+ →₀ ℕ, N < monomWeight d → f.toPowerSeries.coeff d = 0)
    {α : List ℕ+} (hα : N < NSym.compWeight α) : coeffM α f = 0 := by
  rw [coeffM_def]; exact hN (stdMonom α) (by simpa [monomWeight_stdMonom] using hα)

/-- The canonical $R$-linear isomorphism `QuasisymmetricFunction R ≃ₗ[R] NSym.QSym R` identifying
the monomial basis $\{M_\alpha\}$ with `NSym.monomialQSym α`. -/
@[expose] noncomputable def equivNSymQSym : QuasisymmetricFunction R ≃ₗ[R] NSym.QSym R where
  toFun f :=
    Finsupp.onFinset ((Finset.range (f.isBoundedDegree.choose + 1)).biUnion NSym.compsOfWeight)
      (fun α ↦ coeffM α f) fun α hα ↦ by
      rw [Finset.mem_biUnion]; by_contra hnot
      have hle : ¬ NSym.compWeight α ≤ f.isBoundedDegree.choose := fun hle ↦ hnot
        ⟨NSym.compWeight α, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
          NSym.mem_compsOfWeight_iff.mpr rfl⟩
      exact hα (coeffM_eq_zero_of_lt f.isBoundedDegree.choose_spec (Nat.lt_of_not_ge hle))
  map_add' _ _ := Finsupp.ext fun α ↦ map_add (coeffM α) _ _
  map_smul' _ _ := Finsupp.ext fun α ↦ map_smul (coeffM α) _ _
  invFun g := Finsupp.linearCombination R (monomial (R := R)) g
  left_inv f := by
    classical apply ext_coeffM; intro α; dsimp only
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul, coeffM_monomial, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finsupp.onFinset_apply]
    split_ifs with h <;> [rfl; exact (Finsupp.notMem_support_iff.mp h).symm]
  right_inv g := by
    classical ext α; dsimp only
    rw [Finsupp.onFinset_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul, coeffM_monomial, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with h <;> [rfl; exact (Finsupp.notMem_support_iff.mp h).symm]

@[simp] theorem equivNSymQSym_apply_coeff (f : QuasisymmetricFunction R) (α : List ℕ+) :
    NSym.coeffM α (equivNSymQSym f) = coeffM α f := rfl

@[simp] theorem equivNSymQSym_monomial (α : List ℕ+) :
    equivNSymQSym (monomial α : QuasisymmetricFunction R) = NSym.monomialQSym α := by
  apply NSym.ext_coeffM; intro β
  rw [equivNSymQSym_apply_coeff, coeffM_monomial, NSym.coeffM_monomialQSym]

@[simp] theorem equivNSymQSym_symm_monomialQSym (α : List ℕ+) :
    equivNSymQSym.symm (NSym.monomialQSym α : NSym.QSym R) = monomial α := by
  rw [← equivNSymQSym_monomial, LinearEquiv.symm_apply_apply]

variable (R) in
/-- The free $R$-module basis $\{M_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of
`QuasisymmetricFunction R`. -/
@[expose] noncomputable def basisM : Module.Basis (List ℕ+) R (QuasisymmetricFunction R) :=
  (NSym.basisM R).map equivNSymQSym.symm

@[simp] theorem basisM_apply (α : List ℕ+) : basisM R α = monomial α := by
  rw [basisM, Module.Basis.map_apply, NSym.basisM_apply, equivNSymQSym_symm_monomialQSym]

@[simp] theorem basisM_repr_apply (f : QuasisymmetricFunction R) (α : List ℕ+) :
    (basisM R).repr f α = coeffM α f := by
  rw [basisM, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    NSym.basisM_repr_apply, equivNSymQSym_apply_coeff]

/-- Every quasisymmetric function expands uniquely as a finite $R$-linear combination of `monomial`
basis elements with coefficients given by `coeffM`. -/
theorem eq_sum_coeffM_smul_monomial (f : QuasisymmetricFunction R) :
    f = ∑ α ∈ ((basisM R).repr f).support, coeffM α f • monomial α := by
  conv_lhs => rw [← (basisM R).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [basisM_repr_apply, basisM_apply]

/-- Linear independence of the monomial quasisymmetric basis `{monomial α}`. -/
theorem linearIndependent_monomial : LinearIndependent R (monomial (R := R)) := by
  have hfun : (monomial (R := R)) = ⇑(basisM R) := funext fun α ↦ (basisM_apply α).symm
  rw [hfun]; exact (basisM R).linearIndependent

/-- The monomial basis elements `monomial α` span `QuasisymmetricFunction R`. -/
theorem span_monomial : Submodule.span R (Set.range (monomial (R := R))) = ⊤ := by
  have hfun : (monomial (R := R)) = ⇑(basisM R) := funext fun α ↦ (basisM_apply α).symm
  rw [hfun]; exact (basisM R).span_eq

/-- Multiplication formula for monomial quasisymmetric functions on `NSym.compsOfWeight`. -/
theorem monomial_mul (α β : List ℕ+) :
    (monomial α : QuasisymmetricFunction R) * monomial β =
      ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α + NSym.compWeight β),
        coeffM γ ((monomial α : QuasisymmetricFunction R) * monomial β) • monomial γ := by
  apply QuasisymmetricFunction.ext
  rw [toPowerSeries_mul, toPowerSeries_monomial, toPowerSeries_sum]
  simp only [toPowerSeries_smul, toPowerSeries_monomial, coeffM_def]; exact monomSeries_mul α β

end MonomialBasis

section WeightGrading

open scoped DirectSum

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The homogeneous submodule of weight-$n$ quasisymmetric functions over `R`. -/
@[expose] noncomputable def grade (n : ℕ) : Submodule R (QuasisymmetricFunction R) where
  carrier := {f | ∀ d : ℕ+ →₀ ℕ, monomWeight d ≠ n → f.toPowerSeries.coeff d = 0}
  add_mem' {f g} hf hg d hd := by rw [toPowerSeries_add, map_add, hf d hd, hg d hd, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf d hd := by rw [toPowerSeries_smul, MvPowerSeries.coeff_smul, hf d hd, mul_zero]

theorem mem_grade_iff {n : ℕ} {f : QuasisymmetricFunction R} :
    f ∈ grade R n ↔ ∀ d : ℕ+ →₀ ℕ, monomWeight d ≠ n → f.toPowerSeries.coeff d = 0 := Iff.rfl

/-- Weight-$n$ homogeneity in terms of `coeffM`. -/
theorem mem_grade_iff_coeffM {n : ℕ} {f : QuasisymmetricFunction R} :
    f ∈ grade R n ↔ ∀ α : List ℕ+, NSym.compWeight α ≠ n → coeffM α f = 0 := by
  constructor
  · intro hf α hne; rw [coeffM_def]; exact hf (stdMonom α) (by simpa using hne)
  · intro hf d hd; rw [coeff_eq_coeffM]; exact hf (monomProfile d) (by simpa using hd)

/-- Every monomial quasisymmetric function $M_\alpha$ of weight $n$ lies in `grade R n`. -/
theorem monomial_mem_grade {n : ℕ} {α : List ℕ+} (hα : NSym.compWeight α = n) :
    (monomial α : QuasisymmetricFunction R) ∈ grade R n := by
  rw [mem_grade_iff]; intro d hd
  rw [toPowerSeries_monomial, coeff_monomSeries, ite_eq_right_iff]
  intro hprof; exact absurd (by rw [← compWeight_monomProfile, hprof, hα]) hd

/-- Expansion of a homogeneous weight-$n$ quasisymmetric function over `NSym.compsOfWeight n`. -/
theorem eq_sum_compsOfWeight_of_mem_grade {n : ℕ} {f : QuasisymmetricFunction R}
    (hf : f ∈ grade R n) : f = ∑ α ∈ NSym.compsOfWeight n, coeffM α f • monomial α :=
  QuasisymmetricFunction.ext <| by
    simpa only [toPowerSeries_sum, toPowerSeries_smul, toPowerSeries_monomial, coeffM_def] using
      eq_sum_compsOfWeight_monomSeries (mem_grade_iff.mp hf) f.isQuasisymmetric

noncomputable instance : SetLike.GradedMonoid (grade R) where
  one_mem := fun d hd ↦ by
    classical rw [toPowerSeries_one, MvPowerSeries.coeff_one, ite_eq_right_iff]
    intro h0; exact absurd (by simp [h0]) hd
  mul_mem {i j f g} hf hg d hd := by
    classical rw [toPowerSeries_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    have hw : monomWeight p.1 + monomWeight p.2 = monomWeight d := by rw [← monomWeight_add, hp]
    by_cases hi : monomWeight p.1 = i
    · rw [hg p.2 (by omega), mul_zero]
    · rw [hf p.1 hi, zero_mul]

variable (R) in
/-- The homogeneous decomposition map sending a quasisymmetric function to its direct sum of
weight components. -/
@[expose] noncomputable def gradeDecompose : QuasisymmetricFunction R →ₗ[R] ⨁ n, grade R n :=
  (basisM R).constr R fun α ↦
    DirectSum.lof R ℕ (fun n ↦ grade R n) (NSym.compWeight α) ⟨monomial α, monomial_mem_grade rfl⟩

@[simp] theorem gradeDecompose_monomial (α : List ℕ+) :
    gradeDecompose R (monomial α) =
      DirectSum.lof R ℕ (fun n ↦ grade R n) (NSym.compWeight α)
        ⟨monomial α, monomial_mem_grade rfl⟩ := by
  conv_lhs => rw [gradeDecompose]; arg 2; rw [← basisM_apply (R := R) α]
  rw [Module.Basis.constr_basis]

noncomputable instance instGradedAlgebra : GradedAlgebra (grade R) :=
  { (inferInstance : SetLike.GradedMonoid (grade R)) with
    __ := DirectSum.Decomposition.ofLinearMap (grade R) (gradeDecompose R)
      ((basisM R).ext fun α ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, basisM_apply,
          gradeDecompose_monomial, DirectSum.coeLinearMap_lof])
      (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
        conv_lhs => rw [eq_sum_compsOfWeight_of_mem_grade x.2, ← Finset.sum_attach
          (NSym.compsOfWeight n) fun α ↦ coeffM α (x : QuasisymmetricFunction R) • monomial α,
          map_sum]
        have hcongr : (∑ a ∈ (NSym.compsOfWeight n).attach, gradeDecompose R
            (coeffM a.1 (x : QuasisymmetricFunction R) • monomial a.1)) =
            ∑ a ∈ (NSym.compsOfWeight n).attach, DirectSum.lof R ℕ (fun m ↦ grade R m) n
              (coeffM a.1 (x : QuasisymmetricFunction R) •
                ⟨monomial a.1, monomial_mem_grade (NSym.mem_compsOfWeight_iff.mp a.2)⟩) :=
          Finset.sum_congr rfl fun ⟨α, hα⟩ _ ↦ by
            rw [map_smul, gradeDecompose_monomial]
            have hw := NSym.mem_compsOfWeight_iff.mp hα; subst hw; exact (map_smul _ _ _).symm
        rw [hcongr, ← map_sum]; congr 1; apply Subtype.ext
        change (grade R n).subtype (∑ a ∈ (NSym.compsOfWeight n).attach,
          coeffM a.1 (x : QuasisymmetricFunction R) •
            ⟨monomial a.1, monomial_mem_grade (NSym.mem_compsOfWeight_iff.mp a.2)⟩) = ↑x
        rw [map_sum (grade R n).subtype]; simp only [Submodule.subtype_apply, Submodule.coe_smul]
        rw [Finset.sum_attach (NSym.compsOfWeight n) fun α ↦
          coeffM α (x : QuasisymmetricFunction R) • monomial α]
        exact (eq_sum_compsOfWeight_of_mem_grade x.2).symm) }

end WeightGrading

section Evaluation

variable {R : Type*} [CommSemiring R]

/-- Canonical inclusion `Fin d → ℕ+` sending `i` to `i + 1`. -/
@[expose] def truncIncl (d : ℕ) (i : Fin d) : ℕ+ := Nat.toPNat (i.1 + 1) (Nat.succ_pos _)

private lemma truncIncl_injective (d : ℕ) : Function.Injective (truncIncl d) :=
  fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val h))

private lemma mapDomain_truncIncl_eq_zero_iff (d : ℕ) (u : Fin d →₀ ℕ) :
    Finsupp.mapDomain (truncIncl d) u = 0 ↔ u = 0 :=
  (Finsupp.mapDomain_injective (truncIncl_injective d)).eq_iff' Finsupp.mapDomain_zero

private lemma coeff_truncVars_aux (d : ℕ) (f : QuasisymmetricFunction R) (u : Fin d →₀ ℕ) :
    (∑ v ∈ (Finsupp.finite_of_degree_lt (σ := Fin d) (f.isBoundedDegree.choose + 1)).toFinset,
      MvPolynomial.monomial v (f.toPowerSeries.coeff (Finsupp.mapDomain (truncIncl d) v))).coeff u =
      f.toPowerSeries.coeff (Finsupp.mapDomain (truncIncl d) u) := by
  classical rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  by_cases hu : u.degree < f.isBoundedDegree.choose + 1
  · have hmem : u ∈ (Finsupp.finite_of_degree_lt (σ := Fin d)
        (f.isBoundedDegree.choose + 1)).toFinset := by simpa using hu
    rw [Finset.sum_eq_single u (fun _ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hmem h),
      ite_eq_left rfl]
  · rw [f.isBoundedDegree.choose_spec _ (by rw [monomWeight_mapDomain]; omega)]
    refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun hEq ↦ ?_
    subst hEq; exact hu (by simpa using hv)

/-- Truncation of a quasisymmetric function to the first `d` variables $x_1, \dots, x_d$. -/
@[expose] noncomputable def truncVars (d : ℕ) :
    QuasisymmetricFunction R →ₐ[R] MvPolynomial (Fin d) R where
  toFun f := ∑ u ∈ (Finsupp.finite_of_degree_lt (σ := Fin d)
      (f.isBoundedDegree.choose + 1)).toFinset,
    MvPolynomial.monomial u (f.toPowerSeries.coeff (Finsupp.mapDomain (truncIncl d) u))
  map_one' := MvPolynomial.ext _ _ fun u ↦ by
    classical rw [coeff_truncVars_aux, toPowerSeries_one, MvPowerSeries.coeff_one,
      MvPolynomial.coeff_one]
    exact if_congr ((mapDomain_truncIncl_eq_zero_iff d u).trans eq_comm) rfl rfl
  map_mul' f g := MvPolynomial.ext _ _ fun u ↦ by
    rw [coeff_truncVars_aux, MvPolynomial.coeff_mul, toPowerSeries_mul, MvPowerSeries.coeff_mul,
      sum_antidiagonal_mapDomain _ (truncIncl_injective d)]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [coeff_truncVars_aux, coeff_truncVars_aux]
  map_zero' := MvPolynomial.ext _ _ fun u ↦ by
    rw [coeff_truncVars_aux, toPowerSeries_zero, MvPowerSeries.coeff_zero]
    exact (congrArg (fun c : (Fin d →₀ ℕ) →₀ R ↦ c u) AddMonoidAlgebra.coeff_zero).symm
  map_add' f g := MvPolynomial.ext _ _ fun u ↦ by
    have hadd (p q : MvPolynomial (Fin d) R) : (p + q).coeff u = p.coeff u + q.coeff u :=
      congrArg (fun c : (Fin d →₀ ℕ) →₀ R ↦ c u) (AddMonoidAlgebra.coeff_add p q)
    rw [hadd, coeff_truncVars_aux, coeff_truncVars_aux, coeff_truncVars_aux, toPowerSeries_add,
      map_add]
  commutes' r := MvPolynomial.ext _ _ fun u ↦ by
    classical rw [coeff_truncVars_aux, toPowerSeries_algebraMap, MvPowerSeries.coeff_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    exact if_congr ((mapDomain_truncIncl_eq_zero_iff d u).trans eq_comm) rfl rfl

@[simp] theorem coeff_truncVars (d : ℕ) (f : QuasisymmetricFunction R) (u : Fin d →₀ ℕ) :
    (truncVars d f).coeff u = f.toPowerSeries.coeff (Finsupp.mapDomain (truncIncl d) u) :=
  coeff_truncVars_aux d f u

/-- When `d < α.length`, `truncVars d (monomial α) = 0`. -/
theorem truncVars_monomial_eq_zero_of_lt_length {d : ℕ} {α : List ℕ+} (hd : d < α.length) :
    truncVars d (monomial α : QuasisymmetricFunction R) = 0 := by
  refine MvPolynomial.ext _ _ fun u ↦ ?_
  rw [coeff_truncVars, toPowerSeries_monomial, coeff_monomSeries,
    show (0 : MvPolynomial (Fin d) R).coeff u = 0 from
      congrArg (fun c : (Fin d →₀ ℕ) →₀ R ↦ c u) AddMonoidAlgebra.coeff_zero, ite_eq_right_iff]
  intro hprof
  have hlen : (monomProfile (Finsupp.mapDomain (truncIncl d) u)).length ≤ d := by
    let emb : Fin d ↪ ℕ+ := ⟨_, truncIncl_injective d⟩
    rw [length_monomProfile]; change (Finsupp.mapDomain emb u).support.card ≤ d
    rw [Finsupp.support_mapDomain_embedding emb u, Finset.card_map]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  rw [hprof] at hlen; omega

/-- A quasisymmetric function is uniquely determined by its truncations `truncVars d f`. -/
theorem ext_truncVars {f g : QuasisymmetricFunction R}
    (h : ∀ d : ℕ, truncVars d f = truncVars d g) : f = g := by
  refine ext_coeffM fun α ↦ ?_
  let u : Fin α.length →₀ ℕ := ∑ r : Fin α.length, Finsupp.single r (α.get r : ℕ)
  have hu : Finsupp.mapDomain (truncIncl α.length) u = stdMonom α := mapDomain_finset_sum _ _ _
  have hcoeff := congrArg (fun p : MvPolynomial (Fin α.length) R ↦ p.coeff u) (h α.length)
  rwa [coeff_truncVars, coeff_truncVars, hu, ← coeffM_def, ← coeffM_def] at hcoeff

/-- Evaluation at $(1, 0, 0, \dots)$ as an $R$-algebra homomorphism
`QuasisymmetricFunction R →ₐ[R] R`. -/
@[expose] noncomputable def evalFirstOne : QuasisymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : R))).comp (truncVars 1)

/-- Definitional expansion of `QuasisymmetricFunction.evalFirstOne`. -/
theorem evalFirstOne_def (f : QuasisymmetricFunction R) :
    evalFirstOne f = MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : R)) (truncVars 1 f) := rfl

private lemma truncVars_one_monomial_singleton (a : ℕ+) :
    truncVars 1 (monomial [a] : QuasisymmetricFunction R) = MvPolynomial.X 0 ^ (a : ℕ) := by
  classical refine MvPolynomial.ext _ _ fun u ↦ ?_
  rw [coeff_truncVars, toPowerSeries_monomial, coeff_monomSeries, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial]
  have hu : u = Finsupp.single 0 (u 0) :=
    Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  have hmap : Finsupp.mapDomain (truncIncl 1) u = Finsupp.single (1 : ℕ+) (u 0) := by
    conv_lhs => rw [hu]; rw [Finsupp.mapDomain_single]
    exact congrArg (fun x ↦ Finsupp.single x (u 0)) (PNat.eq rfl)
  rw [hmap]; by_cases h0 : u 0 = 0
  · have hu0 : u = 0 := by rw [hu, h0, Finsupp.single_zero]
    rw [h0, Finsupp.single_zero, monomProfile_zero, ite_eq_right (List.cons_ne_nil a []).symm,
      ite_eq_right (fun heq ↦ by simpa [hu0] using congrArg (fun q : Fin 1 →₀ ℕ ↦ q 0) heq)]
  · let k : ℕ+ := Nat.toPNat (u 0) (Nat.pos_of_ne_zero h0)
    have hk : (k : ℕ) = u 0 := rfl; rw [← hk, monomProfile_single]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · obtain rfl : k = a := (List.cons.inj h).1; rw [hu, ← hk]
    · have hval := congrArg (fun q : Fin 1 →₀ ℕ ↦ q 0) h; simp only [Finsupp.single_eq_same] at hval
      exact congrArg (fun x ↦ [x]) (PNat.eq (hk.trans hval.symm))

/-- Evaluation at $(1, 0, 0, \dots)$ of `monomial α`: `1` if `α.length ≤ 1` and `0` otherwise. -/
@[simp] theorem evalFirstOne_monomial (α : List ℕ+) :
    evalFirstOne (monomial α : QuasisymmetricFunction R) = if α.length ≤ 1 then 1 else 0 := by
  cases α with
  | nil => simp
  | cons a β => cases β with
    | nil => rw [evalFirstOne_def, truncVars_one_monomial_singleton, map_pow,
        MvPolynomial.aeval_X, one_pow, ite_eq_left (by simp)]
    | cons b γ => rw [evalFirstOne_def, truncVars_monomial_eq_zero_of_lt_length (by simp),
        map_zero, ite_eq_right (by simp)]

end Evaluation

section Witnesses

private lemma compsOfWeight_two : NSym.compsOfWeight 2 = {[(1 : ℕ+), 1], [(2 : ℕ+)]} := by
  ext α; rw [NSym.mem_compsOfWeight_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
  · intro hw; cases α with
    | nil => simp at hw
    | cons a β => rw [NSym.compWeight_cons] at hw; cases β with
      | nil => right; rw [NSym.compWeight_nil, add_zero] at hw; exact congrArg ([·]) (PNat.eq hw)
      | cons b γ =>
        rw [NSym.compWeight_cons] at hw; have ha := a.pos; have hb := b.pos
        obtain rfl : γ = [] := NSym.compWeight_eq_zero_iff.mp (by omega)
        rw [NSym.compWeight_nil, add_zero] at hw
        left; rw [PNat.eq (show (a : ℕ) = ((1 : ℕ+) : ℕ) by simp only [PNat.val_ofNat]; omega),
          PNat.eq (show (b : ℕ) = ((1 : ℕ+) : ℕ) by simp only [PNat.val_ofNat]; omega)]
  · rintro (rfl | rfl) <;> simp

private lemma eq_single_of_monomProfile_eq_singleton_one {p : ℕ+ →₀ ℕ}
    (hp : monomProfile p = [(1 : ℕ+)]) : ∃ k : ℕ+, p = Finsupp.single k 1 := by
  have hw : p.degree = 1 := by
    change monomWeight p = 1; rw [← compWeight_monomProfile, hp, NSym.compWeight_singleton]; rfl
  simpa [Set.mem_range, eq_comm] using Finsupp.range_single_one.symm.subset hw

private lemma sum_antidiagonal_monomSeries_one (d : ℕ+ →₀ ℕ) :
    (∑ p ∈ Finset.antidiagonal d,
      (monomSeries ℤ [(1 : ℕ+)]).coeff p.1 * (monomSeries ℤ [(1 : ℕ+)]).coeff p.2) =
    (((Finset.antidiagonal d).filter fun p ↦
      monomProfile p.1 = [(1 : ℕ+)] ∧ monomProfile p.2 = [(1 : ℕ+)]).card : ℤ) := by
  classical rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : monomProfile p.1 = [(1 : ℕ+)] <;> by_cases h2 : monomProfile p.2 = [(1 : ℕ+)] <;>
    simp [h1, h2]

/-- Concrete multiplication witness: $M_{[1]} \cdot M_{[1]} = 2 M_{[1, 1]} + M_{[2]}$. -/
theorem monomial_one_mul_monomial_one :
    (monomial [(1 : ℕ+)] : QuasisymmetricFunction ℤ) * monomial [(1 : ℕ+)] =
      (2 : ℤ) • monomial [(1 : ℕ+), 1] + monomial [(2 : ℕ+)] := by
  classical
  have hmul := monomial_mul (R := ℤ) [(1 : ℕ+)] [(1 : ℕ+)]
  have hne : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)] := by decide
  rw [show NSym.compWeight [(1 : ℕ+)] + NSym.compWeight [(1 : ℕ+)] = 2 from rfl,
    compsOfWeight_two, Finset.sum_pair hne] at hmul
  let p₁ : ℕ+ →₀ ℕ := Finsupp.single (1 : ℕ+) 1
  let p₂ : ℕ+ →₀ ℕ := Finsupp.single (2 : ℕ+) 1
  have hp12 : p₁ ≠ p₂ := fun h ↦ by simpa [p₁, p₂] using congrArg (fun f : ℕ+ →₀ ℕ ↦ f 1) h
  have hc11 : coeffM [(1 : ℕ+), 1]
      ((monomial [(1 : ℕ+)] : QuasisymmetricFunction ℤ) * monomial [(1 : ℕ+)]) = 2 := by
    have hstd : stdMonom [(1 : ℕ+), 1] = p₁ + p₂ := by
      ext x; simp [stdMonom_def, Fin.sum_univ_two, p₁, p₂, Nat.toPNat]
    rw [coeffM_def, toPowerSeries_mul, MvPowerSeries.coeff_mul, toPowerSeries_monomial, hstd,
      sum_antidiagonal_monomSeries_one]
    have hfilt : (Finset.antidiagonal (p₁ + p₂)).filter
        (fun p ↦ monomProfile p.1 = [(1 : ℕ+)] ∧ monomProfile p.2 = [(1 : ℕ+)]) =
        {(p₁, p₂), (p₂, p₁)} := by
      ext ⟨a, b⟩; rw [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
        Finset.mem_singleton]; constructor
      · rintro ⟨hab, ha, _⟩; rcases eq_single_of_monomProfile_eq_singleton_one ha with ⟨k, rfl⟩
        by_cases hk1 : k = 1
        · subst hk1; exact Or.inl (Prod.ext rfl (add_left_cancel hab))
        · by_cases hk2 : k = 2
          · subst hk2; exact Or.inr (Prod.ext rfl (add_left_cancel (hab.trans (add_comm p₁ p₂))))
          · have h0 := congrArg (fun f : ℕ+ →₀ ℕ ↦ f k) hab; dsimp only [p₁, p₂] at h0
            rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk2] at h0; omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, monomProfile_single 1 1, monomProfile_single 2 1⟩
        · exact ⟨add_comm p₂ p₁, monomProfile_single 2 1, monomProfile_single 1 1⟩
    rw [hfilt, Finset.card_pair (fun h ↦ hp12 (congrArg Prod.fst h))]; rfl
  have hc2 : coeffM [(2 : ℕ+)]
      ((monomial [(1 : ℕ+)] : QuasisymmetricFunction ℤ) * monomial [(1 : ℕ+)]) = 1 := by
    have hstd : stdMonom [(2 : ℕ+)] = p₁ + p₁ := by
      ext x; simp [stdMonom_def, p₁, Nat.toPNat, Finsupp.single_apply]; split_ifs <;> omega
    rw [coeffM_def, toPowerSeries_mul, MvPowerSeries.coeff_mul, toPowerSeries_monomial, hstd,
      sum_antidiagonal_monomSeries_one]
    have hfilt : (Finset.antidiagonal (p₁ + p₁)).filter
        (fun p ↦ monomProfile p.1 = [(1 : ℕ+)] ∧ monomProfile p.2 = [(1 : ℕ+)]) = {(p₁, p₁)} := by
      ext ⟨a, b⟩; rw [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton]; constructor
      · rintro ⟨hab, ha, _⟩; rcases eq_single_of_monomProfile_eq_singleton_one ha with ⟨k, rfl⟩
        by_cases hk1 : k = 1
        · subst hk1; exact Prod.ext rfl (add_left_cancel hab)
        · have h0 := congrArg (fun f : ℕ+ →₀ ℕ ↦ f k) hab; dsimp only [p₁] at h0
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hk1] at h0; omega
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, monomProfile_single 1 1, monomProfile_single 1 1⟩
    rw [hfilt, Finset.card_singleton]; rfl
  rw [hmul, hc11, hc2, Algebra.smul_def (1 : ℤ), map_one, one_mul]

/-- Evaluation witness: `evalFirstOne (monomial [1, 1]) = 0`. -/
theorem evalFirstOne_monomial_one_one {R : Type*} [CommSemiring R] :
    evalFirstOne (monomial [(1 : ℕ+), 1] : QuasisymmetricFunction R) = 0 := by simp

end Witnesses

end QuasisymmetricFunction

end PaperLib
