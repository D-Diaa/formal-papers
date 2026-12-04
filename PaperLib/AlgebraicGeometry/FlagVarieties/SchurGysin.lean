module

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Bialternant Schur Coefficient Extraction and Grassmann-Bundle Gysin Push-Forward

General algebraic infrastructure over arbitrary commutative rings for extracting Schur-basis
coordinates of symmetric polynomials via Jacobi's bialternant identity, and for evaluating
Darondeau–Pragacz Grassmann-bundle Gysin push-forwards via shifted Jacobi–Trudi determinants.

## Main declarations

- `MvPolynomial.betaWeight`, `MvPolynomial.betaWeight_def`, `MvPolynomial.betaWeight_apply`,
  `MvPolynomial.betaWeight_injective_on_colLen_le`, `MvPolynomial.degree_betaWeight`.
- `MvPolynomial.staircaseAlt`, `MvPolynomial.staircaseAlt_def`,
  `MvPolynomial.isHomogeneous_staircaseAlt`, `MvPolynomial.schurSym_mul_staircaseAlt`,
  `MvPolynomial.coeff_alternant_betaNumber_betaWeight`.
- `MvPolynomial.coeff_mul_staircaseAlt_eq_schurSymBasis_repr`,
  `MvPolynomial.schurSymBasis_repr_eq_zero_of_card_ne`,
  `MvPolynomial.eq_sum_boxDiagram_of_isHomogeneous`.
- `MvPolynomial.grassmannSchurPush`, `MvPolynomial.grassmannSchurPush_def`,
  `MvPolynomial.map_grassmannSchurPush`, `MvPolynomial.grassmannSchurPush_eq_zero_of_rowLen_lt`,
  `MvPolynomial.grassmannSchurPush_eq_det_shifted`,
  `MvPolynomial.grassmannSchurPush_eq_map_schubertClass`.
- `MvPolynomial.grassmannGysinPush`, `MvPolynomial.grassmannGysinPush_def`,
  `MvPolynomial.grassmannGysinPush_schurSym`, `MvPolynomial.map_grassmannGysinPush`,
  `MvPolynomial.grassmannGysinPush_schurSym_eq_zero_of_rowLen_lt`,
  `MvPolynomial.grassmannGysinPush_eq_sum_boxDiagram_of_isHomogeneous`.
- `MvPolynomial.grassmannGysinPush_witness_ne_zero`,
  `MvPolynomial.grassmannGysinPush_witness_eq_zero`.
-/

public section

namespace MvPolynomial

/-! ### Part 1: Bialternant Schur Coefficient Extraction -/

/-- The finitely supported exponent vector `β_r(μ) : Fin r →₀ ℕ` whose `j`-th coordinate is the
beta-number `μ.betaNumber r j = μ_j + r - 1 - j`. -/
noncomputable def betaWeight (r : ℕ) (μ : YoungDiagram) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin r ↦ μ.betaNumber r j)

/-- Unfolds `MvPolynomial.betaWeight`. -/
theorem betaWeight_def (r : ℕ) (μ : YoungDiagram) :
    betaWeight r μ = Finsupp.equivFunOnFinite.symm (fun j : Fin r ↦ μ.betaNumber r j) := (rfl)

/-- Evaluates `betaWeight r μ` at index `j : Fin r`. -/
@[simp, grind =]
theorem betaWeight_apply (r : ℕ) (μ : YoungDiagram) (j : Fin r) :
    betaWeight r μ j = μ.betaNumber r j := by
  rw [betaWeight_def]
  simp

/-- On Young diagrams with at most `r` rows, `betaWeight r` is injective. -/
theorem betaWeight_injective_on_colLen_le (r : ℕ) :
    Set.InjOn (betaWeight r) {μ : YoungDiagram | μ.colLen 0 ≤ r} := by
  intro μ hμ ν hν h
  refine YoungDiagram.eq_of_betaNumber_eq hμ hν fun i hi ↦ ?_
  have hfun := congrFun (Finsupp.equivFunOnFinite.symm.injective h) ⟨i, hi⟩
  exact hfun

/-- For a Young diagram with at most `r` rows, the total degree of `betaWeight r μ` equals
`μ.card + ∑ j : Fin r, (r - 1 - j)`. -/
theorem degree_betaWeight {r : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ r) :
    (betaWeight r μ).degree = μ.card + ∑ j : Fin r, (r - 1 - (j : ℕ)) := by
  change (betaWeight r μ).sum (fun _ m ↦ m) = _
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simpa only [betaWeight_apply] using μ.sum_betaNumber hμ

/-- The Vandermonde staircase alternant `a_δ ∈ R[X_0, …, X_{r-1}]` with exponent vector
`δ_j = r - 1 - j`. -/
noncomputable def staircaseAlt (R : Type*) [CommRing R] (r : ℕ) : MvPolynomial (Fin r) R :=
  TauCeti.alternant (Fin r) R (fun j : Fin r ↦ r - 1 - (j : ℕ))

/-- Unfolds `MvPolynomial.staircaseAlt`. -/
theorem staircaseAlt_def (R : Type*) [CommRing R] (r : ℕ) :
    staircaseAlt R r = TauCeti.alternant (Fin r) R (fun j : Fin r ↦ r - 1 - (j : ℕ)) := (rfl)

/-- The staircase alternant `staircaseAlt R r` is homogeneous of degree
`∑ j : Fin r, (r - 1 - j)`. -/
theorem isHomogeneous_staircaseAlt (R : Type*) [CommRing R] (r : ℕ) :
    (staircaseAlt R r).IsHomogeneous (∑ j : Fin r, (r - 1 - (j : ℕ))) :=
  TauCeti.isHomogeneous_alternant (R := R) (fun j : Fin r ↦ r - 1 - (j : ℕ))

/-- **Jacobi's bialternant identity** for `schurSym`: for `μ.colLen 0 ≤ r`,
`s_μ · a_δ = a_{μ + δ}`. -/
theorem schurSym_mul_staircaseAlt {R : Type*} [CommRing R] {r : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ r) :
    (schurSym R r μ : MvPolynomial (Fin r) R) * staircaseAlt R r =
      TauCeti.alternant (Fin r) R (fun j : Fin r ↦ μ.betaNumber r j) := by
  rw [coe_schurSym, staircaseAlt_def]
  exact TauCeti.diagramSchurPoly_mul_alternant r μ hμ

private theorem perm_eq_one_of_strictAnti_comp {r : ℕ} {f g : Fin r → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g) {τ : Equiv.Perm (Fin r)} (hcomp : f ∘ τ = g) :
    τ = 1 := by
  have hmono : StrictMono τ := by
    intro i j hij
    have hlt : f (τ j) < f (τ i) := by
      change (f ∘ τ) j < (f ∘ τ) i
      rw [hcomp]
      exact hg hij
    exact hf.lt_iff_gt.mp hlt
  have hle : ∀ i : Fin r, i ≤ τ i := fun i ↦ hmono.id_le i
  have hge : ∀ i : Fin r, τ i ≤ i := by
    intro i
    by_contra hlt
    rw [not_le] at hlt
    have hsum_eq : ∑ j : Fin r, (τ j : ℕ) = ∑ j : Fin r, (j : ℕ) :=
      Equiv.sum_comp τ (fun j : Fin r ↦ (j : ℕ))
    have hsum_lt : ∑ j : Fin r, (j : ℕ) < ∑ j : Fin r, (τ j : ℕ) :=
      Finset.sum_lt_sum (fun j _ ↦ Fin.le_def.mp (hle j)) ⟨i, Finset.mem_univ i, Fin.lt_def.mp hlt⟩
    omega
  ext i
  exact le_antisymm (hge i) (hle i)

/-- Extracting the `betaWeight r μ`-coefficient of the beta-number alternant `a_{ν + δ}` gives the
Kronecker delta `if ν = μ then 1 else 0` when both diagrams have at most `r` rows. -/
theorem coeff_alternant_betaNumber_betaWeight {R : Type*} [CommRing R] {r : ℕ}
    {ν μ : YoungDiagram} (hν : ν.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r) :
    (TauCeti.alternant (Fin r) R (fun j : Fin r ↦ ν.betaNumber r j)).coeff (betaWeight r μ) =
      if ν = μ then 1 else 0 := by
  rw [TauCeti.coeff_alternant]
  have hfilt : Finset.univ.filter
      (fun τ : Equiv.Perm (Fin r) ↦ ⇑(betaWeight r μ) ∘ ⇑τ = fun j : Fin r ↦ ν.betaNumber r j) =
      if ν = μ then {1} else ∅ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hEq
    · subst hEq
      simp only [Finset.mem_singleton]
      constructor
      · intro hcomp
        have hcomp' :
            (fun j : Fin r ↦ ν.betaNumber r j) ∘ ⇑τ = fun j : Fin r ↦ ν.betaNumber r j := by
          funext j
          simpa only [Function.comp_apply, betaWeight_apply] using congrFun hcomp j
        exact perm_eq_one_of_strictAnti_comp (ν.strictAnti_betaNumber r)
          (ν.strictAnti_betaNumber r) hcomp'
      · rintro rfl
        funext j
        simp
    · simp only [Finset.notMem_empty, iff_false]
      intro hcomp
      have hcomp' :
          (fun j : Fin r ↦ μ.betaNumber r j) ∘ ⇑τ = fun j : Fin r ↦ ν.betaNumber r j := by
        funext j
        simpa only [Function.comp_apply, betaWeight_apply] using congrFun hcomp j
      have hτ : τ = 1 := perm_eq_one_of_strictAnti_comp (μ.strictAnti_betaNumber r)
        (ν.strictAnti_betaNumber r) hcomp'
      subst hτ
      apply hEq
      refine YoungDiagram.eq_of_betaNumber_eq hν hμ fun i hi ↦ ?_
      exact (congrFun hcomp' ⟨i, hi⟩).symm
  rw [hfilt]
  split_ifs <;> simp

/-- **Bialternant Schur-coefficient extraction**: for every symmetric polynomial
`f ∈ Λ_r(R)` and Young diagram `μ` with at most `r` rows, the coefficient of the beta-weight
monomial `X^{β_r(μ)}` in `f · a_δ` equals the `s_μ`-coordinate of `f` in `schurSymBasis R r`. -/
theorem coeff_mul_staircaseAlt_eq_schurSymBasis_repr {R : Type*} [CommRing R] {r : ℕ}
    (f : symmetricSubalgebra (Fin r) R) (μ : {ν : YoungDiagram // ν.colLen 0 ≤ r}) :
    ((f : MvPolynomial (Fin r) R) * staircaseAlt R r).coeff (betaWeight r μ.1) =
      (schurSymBasis R r).repr f μ := by
  have hexp : (f : MvPolynomial (Fin r) R) * staircaseAlt R r =
      ((schurSymBasis R r).repr f).sum fun ν c ↦
        c • TauCeti.alternant (Fin r) R (fun j : Fin r ↦ ν.1.betaNumber r j) := by
    conv_lhs => rw [← (schurSymBasis R r).linearCombination_repr f]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Subalgebra.val_apply, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, Subalgebra.val_apply, schurSymBasis_apply, smul_mul_assoc,
      schurSym_mul_staircaseAlt ν.2]
  rw [hexp, Finsupp.sum, coeff_sum]
  by_cases hmem : μ ∈ ((schurSymBasis R r).repr f).support
  · rw [Finset.sum_eq_single μ]
    · rw [coeff_smul, coeff_alternant_betaNumber_betaWeight μ.2 μ.2, ite_eq_left rfl, smul_eq_mul,
        mul_one]
    · intro ν _ hne
      have hne_val : ν.1 ≠ μ.1 := fun h ↦ hne (Subtype.ext h)
      rw [coeff_smul, coeff_alternant_betaNumber_betaWeight ν.2 μ.2, ite_eq_right hne_val,
        smul_zero]
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero, (Finsupp.notMem_support_iff.mp hmem).symm]
    intro ν hν
    have hne_val : ν.1 ≠ μ.1 := fun h ↦ hmem (Subtype.ext h ▸ hν)
    rw [coeff_smul, coeff_alternant_betaNumber_betaWeight ν.2 μ.2, ite_eq_right hne_val, smul_zero]

/-- For a homogeneous symmetric polynomial `f ∈ Λ_r(R)` of degree `n`, every Schur-basis coordinate
at a Young diagram `μ` with `μ.card ≠ n` vanishes. -/
theorem schurSymBasis_repr_eq_zero_of_card_ne {R : Type*} [CommRing R] {r n : ℕ}
    {f : symmetricSubalgebra (Fin r) R} (hf : (f : MvPolynomial (Fin r) R).IsHomogeneous n)
    {μ : {ν : YoungDiagram // ν.colLen 0 ≤ r}} (hcard : μ.1.card ≠ n) :
    (schurSymBasis R r).repr f μ = 0 := by
  rw [← coeff_mul_staircaseAlt_eq_schurSymBasis_repr]
  have hhom := hf.mul (isHomogeneous_staircaseAlt R r)
  refine hhom.coeff_eq_zero ?_
  rw [degree_betaWeight μ.2]
  omega

private theorem rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  have hsub : (Finset.range (μ.rowLen 0)).image (fun j ↦ (0, j)) ⊆ μ.cells := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)
  calc μ.rowLen 0 = (Finset.range (μ.rowLen 0)).card := (Finset.card_range _).symm
    _ = ((Finset.range (μ.rowLen 0)).image (fun j ↦ (0, j))).card :=
        (Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)).symm
    _ ≤ μ.cells.card := Finset.card_le_card hsub

/-- **Homogeneous bialternant Schur expansion**: every homogeneous symmetric polynomial
`f ∈ Λ_r(R)` of degree `n` expands over the box diagrams `μ ∈ ℬ(r, n)` of size `n` with
coefficients `coeff (betaWeight r μ) (f · a_δ)`. -/
theorem eq_sum_boxDiagram_of_isHomogeneous {R : Type*} [CommRing R] {r n : ℕ}
    {f : symmetricSubalgebra (Fin r) R} (hf : (f : MvPolynomial (Fin r) R).IsHomogeneous n) :
    f = ∑ μ ∈ (Finset.univ : Finset (YoungDiagram.BoxDiagram r n)).filter (fun μ ↦ μ.1.card = n),
      ((f : MvPolynomial (Fin r) R) * staircaseAlt R r).coeff (betaWeight r μ.1) •
        schurSym R r μ.1 := by
  classical
  have hrhs : ∑ μ ∈ (Finset.univ : Finset (YoungDiagram.BoxDiagram r n)).filter
        (fun μ ↦ μ.1.card = n),
      ((f : MvPolynomial (Fin r) R) * staircaseAlt R r).coeff (betaWeight r μ.1) •
        schurSym R r μ.1 =
      ∑ μ ∈ ((Finset.univ : Finset (YoungDiagram.BoxDiagram r n)).filter
          (fun μ ↦ μ.1.card = n)).filter
          (fun μ ↦ (⟨μ.1, μ.colLen_zero_le⟩ : {ν : YoungDiagram // ν.colLen 0 ≤ r}) ∈
            ((schurSymBasis R r).repr f).support),
        (schurSymBasis R r).repr f ⟨μ.1, μ.colLen_zero_le⟩ • schurSym R r μ.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun μ : YoungDiagram.BoxDiagram r n ↦
        (⟨μ.1, μ.colLen_zero_le⟩ : {ν : YoungDiagram // ν.colLen 0 ≤ r}) ∈
          ((schurSymBasis R r).repr f).support)]
    have hzero : ∑ μ ∈ ((Finset.univ : Finset (YoungDiagram.BoxDiagram r n)).filter
            (fun μ ↦ μ.1.card = n)).filter
            (fun μ ↦ ¬ (⟨μ.1, μ.colLen_zero_le⟩ : {ν : YoungDiagram // ν.colLen 0 ≤ r}) ∈
              ((schurSymBasis R r).repr f).support),
          ((f : MvPolynomial (Fin r) R) * staircaseAlt R r).coeff (betaWeight r μ.1) •
            schurSym R r μ.1 = 0 := by
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      have hnot := (Finset.mem_filter.mp hμ).2
      rw [coeff_mul_staircaseAlt_eq_schurSymBasis_repr f ⟨μ.1, μ.colLen_zero_le⟩,
        Finsupp.notMem_support_iff.mp hnot, zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [coeff_mul_staircaseAlt_eq_schurSymBasis_repr f ⟨μ.1, μ.colLen_zero_le⟩]
  rw [hrhs]
  conv_lhs => rw [← (schurSymBasis R r).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_bij
    (fun ν hν ↦
      have hcard : ν.1.card = n := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hν (schurSymBasis_repr_eq_zero_of_card_ne hf hne)
      (⟨ν.1, YoungDiagram.fitsInBox_iff.mpr ⟨ν.2, hcard ▸ rowLen_zero_le_card ν.1⟩⟩ :
        YoungDiagram.BoxDiagram r n))
    (fun ν hν ↦ by
      have hcard : ν.1.card = n := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hν (schurSymBasis_repr_eq_zero_of_card_ne hf hne)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, hν⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val (p := YoungDiagram.FitsInBox r n)) heq))
    (fun μ hμ ↦ ⟨⟨μ.1, μ.colLen_zero_le⟩, (Finset.mem_filter.mp hμ).2, rfl⟩)
    (fun ν _ ↦ by rw [schurSymBasis_apply])

/-! ### Part 2: Algebraic Grassmann-Bundle Gysin Push-Forward (Darondeau–Pragacz) -/

/-- The shifted Jacobi–Trudi determinant `det(q(μ_i - m - i + j))_{0 ≤ i, j < d}` computing the
Grassmann-bundle Gysin push-forward of a Schur class `s_μ` for a bundle of rank `d` and quotient
rank `m` with Segre/special Schubert classes `q : ℤ → A`. -/
def grassmannSchurPush {A : Type*} [CommRing A] (q : ℤ → A) (d m : ℕ) (μ : YoungDiagram) : A :=
  (Matrix.of fun i j : Fin d ↦ q ((μ.rowLen i : ℤ) - (m : ℤ) - (i : ℕ) + (j : ℕ))).det

/-- Unfolds `MvPolynomial.grassmannSchurPush`. -/
theorem grassmannSchurPush_def {A : Type*} [CommRing A] (q : ℤ → A) (d m : ℕ)
    (μ : YoungDiagram) :
    grassmannSchurPush q d m μ =
      (Matrix.of fun i j : Fin d ↦ q ((μ.rowLen i : ℤ) - (m : ℤ) - (i : ℕ) + (j : ℕ))).det :=
  (rfl)

/-- Ring homomorphisms commute with `grassmannSchurPush`. -/
theorem map_grassmannSchurPush {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (q : ℤ → A) (d m : ℕ) (μ : YoungDiagram) :
    φ (grassmannSchurPush q d m μ) = grassmannSchurPush (φ ∘ q) d m μ := by
  rw [grassmannSchurPush_def, grassmannSchurPush_def, RingHom.map_det]
  rfl

/-- Vanishing criterion for `grassmannSchurPush`: if `d > 0`, `q` vanishes on negative integers,
and the last row `μ_{d - 1}` is strictly less than `m`, then the last row of the shifted
Jacobi–Trudi matrix is identically zero and hence `grassmannSchurPush q d m μ = 0`. -/
theorem grassmannSchurPush_eq_zero_of_rowLen_lt {A : Type*} [CommRing A] {q : ℤ → A}
    {d m : ℕ} {μ : YoungDiagram} (hd : 0 < d) (hq : ∀ k < 0, q k = 0)
    (hrow : μ.rowLen (d - 1) < m) :
    grassmannSchurPush q d m μ = 0 := by
  rw [grassmannSchurPush_def]
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ fun j ↦ ?_
  simp only [Matrix.of_apply]
  exact hq _ (by have hj := j.isLt; omega)

/-- If `μ` is obtained from `ν` by prepending `m` full columns on the first `d` rows
(`ν_i + m = μ_i` for all `i < d`), then `grassmannSchurPush q d m μ` equals the unshifted
Jacobi–Trudi determinant of `ν`. -/
theorem grassmannSchurPush_eq_det_shifted {A : Type*} [CommRing A] (q : ℤ → A) {d m : ℕ}
    {μ ν : YoungDiagram} (hshift : ∀ i < d, ν.rowLen i + m = μ.rowLen i) :
    grassmannSchurPush q d m μ =
      (Matrix.of fun i j : Fin d ↦ q ((ν.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [grassmannSchurPush_def]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  have hi := hshift i i.isLt
  omega

/-- **Compatibility with the Grassmannian Schubert ring**: if a ring homomorphism
`φ : SchubertRing R d r →+* A` sends each special Schubert class `σ_j` to `q j`, and `μ` shifts
`ν ∈ ℬ(d, r)` by `m` full columns on the first `d` rows, then
`φ(σ_ν) = grassmannSchurPush q d m μ`. -/
theorem grassmannSchurPush_eq_map_schubertClass {R A : Type*} [CommRing R] [CommRing A]
    {d r m : ℕ} (φ : SchubertRing R d r →+* A) (q : ℤ → A)
    (hq : ∀ j : ℤ, φ (specialSchubertClass R d r j) = q j)
    {μ : YoungDiagram} (ν : YoungDiagram.BoxDiagram d r)
    (hshift : ∀ i < d, ν.1.rowLen i + m = μ.rowLen i) :
    φ (schubertClass R d r ν.1) = grassmannSchurPush q d m μ := by
  rw [schubertClass_eq_det_specialSchubertClass R ν, RingHom.map_det,
    grassmannSchurPush_eq_det_shifted q hshift]
  congr 1
  ext i j
  simp [hq]

/-- The **algebraic Grassmann-bundle Gysin push-forward** `Λ_d(R) →ₗ[R] A` determined on the
Schur basis `{s_μ : μ.colLen 0 ≤ d}` by `s_μ ↦ grassmannSchurPush q d m μ`. -/
noncomputable def grassmannGysinPush {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : ℤ → A) (d m : ℕ) : symmetricSubalgebra (Fin d) R →ₗ[R] A :=
  (schurSymBasis R d).constr R fun μ ↦ grassmannSchurPush q d m μ.1

/-- Unfolds `MvPolynomial.grassmannGysinPush`. -/
theorem grassmannGysinPush_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : ℤ → A) (d m : ℕ) :
    (grassmannGysinPush q d m : symmetricSubalgebra (Fin d) R →ₗ[R] A) =
      (schurSymBasis R d).constr R fun μ ↦ grassmannSchurPush q d m μ.1 := (rfl)

/-- Evaluates `grassmannGysinPush q d m` on a Schur polynomial `s_μ` with `μ.colLen 0 ≤ d`. -/
@[simp, grind =]
theorem grassmannGysinPush_schurSym {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : ℤ → A) {d m : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ d) :
    grassmannGysinPush q d m (schurSym R d μ) = grassmannSchurPush q d m μ := by
  rw [grassmannGysinPush_def, ← schurSymBasis_apply R d ⟨μ, hμ⟩, Module.Basis.constr_basis]

/-- Algebra homomorphisms commute with `grassmannGysinPush`. -/
theorem map_grassmannGysinPush {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (ψ : A →ₐ[R] B) (q : ℤ → A) (d m : ℕ)
    (f : symmetricSubalgebra (Fin d) R) :
    ψ (grassmannGysinPush q d m f) = grassmannGysinPush (ψ ∘ q) d m f := by
  have h : ψ.toLinearMap.comp (grassmannGysinPush q d m) = grassmannGysinPush (ψ ∘ q) d m := by
    refine (schurSymBasis R d).ext fun μ ↦ ?_
    change ψ (grassmannGysinPush q d m (schurSymBasis R d μ)) =
      grassmannGysinPush (ψ ∘ q) d m (schurSymBasis R d μ)
    rw [schurSymBasis_apply, grassmannGysinPush_schurSym q μ.2,
      grassmannGysinPush_schurSym (ψ ∘ q) μ.2]
    exact map_grassmannSchurPush ψ.toRingHom q d m μ.1
  exact LinearMap.congr_fun h f

/-- Vanishing of `grassmannGysinPush q d m (schurSym R d μ)` whenever `d > 0`, `q` vanishes on
negative integers, and `μ_{d - 1} < m`. -/
theorem grassmannGysinPush_schurSym_eq_zero_of_rowLen_lt {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {q : ℤ → A} {d m : ℕ} {μ : YoungDiagram} (hd : 0 < d) (hq : ∀ k < 0, q k = 0)
    (hrow : μ.rowLen (d - 1) < m) :
    grassmannGysinPush q d m (schurSym R d μ) = 0 := by
  by_cases hcol : μ.colLen 0 ≤ d
  · rw [grassmannGysinPush_schurSym q hcol, grassmannSchurPush_eq_zero_of_rowLen_lt hd hq hrow]
  · rw [schurSym_eq_zero_of_lt_colLen (not_le.mp hcol), map_zero]

/-- **Homogeneous Darondeau–Pragacz push-forward formula**: for `d > 0`, `q` vanishing on
negative integers, and homogeneous `f ∈ Λ_d(R)` of degree `n`, the push-forward
`grassmannGysinPush q d m f` sums over box diagrams `μ ∈ ℬ(d, n)` with `|μ| = n` and
`m ≤ μ_{d - 1}`, weighted by the bialternant coefficients `coeff (betaWeight d μ) (f · a_δ)`. -/
theorem grassmannGysinPush_eq_sum_boxDiagram_of_isHomogeneous {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {q : ℤ → A} {d m n : ℕ} (hd : 0 < d) (hq : ∀ k < 0, q k = 0)
    {f : symmetricSubalgebra (Fin d) R} (hf : (f : MvPolynomial (Fin d) R).IsHomogeneous n) :
    grassmannGysinPush q d m f =
      ∑ μ ∈ (Finset.univ : Finset (YoungDiagram.BoxDiagram d n)).filter
          (fun μ ↦ μ.1.card = n ∧ m ≤ μ.1.rowLen (d - 1)),
        ((f : MvPolynomial (Fin d) R) * staircaseAlt R d).coeff (betaWeight d μ.1) •
          grassmannSchurPush q d m μ.1 := by
  classical
  conv_lhs => rw [eq_sum_boxDiagram_of_isHomogeneous hf]
  rw [map_sum]
  have hterm : ∀ μ ∈ (Finset.univ : Finset (YoungDiagram.BoxDiagram d n)).filter
        (fun μ ↦ μ.1.card = n),
      grassmannGysinPush q d m
        (((f : MvPolynomial (Fin d) R) * staircaseAlt R d).coeff (betaWeight d μ.1) •
          schurSym R d μ.1) =
        ((f : MvPolynomial (Fin d) R) * staircaseAlt R d).coeff (betaWeight d μ.1) •
          grassmannSchurPush q d m μ.1 := fun μ _ ↦ by
    rw [map_smul, grassmannGysinPush_schurSym q μ.colLen_zero_le]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_add_sum_filter_not _
    (fun μ : YoungDiagram.BoxDiagram d n ↦ m ≤ μ.1.rowLen (d - 1))]
  have hzero : ∑ μ ∈ ((Finset.univ : Finset (YoungDiagram.BoxDiagram d n)).filter
          (fun μ ↦ μ.1.card = n)).filter
          (fun μ ↦ ¬ m ≤ μ.1.rowLen (d - 1)),
        ((f : MvPolynomial (Fin d) R) * staircaseAlt R d).coeff (betaWeight d μ.1) •
          grassmannSchurPush q d m μ.1 = 0 := by
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hlt : μ.1.rowLen (d - 1) < m := not_le.mp (Finset.mem_filter.mp hμ).2
    rw [grassmannSchurPush_eq_zero_of_rowLen_lt hd hq hlt, smul_zero]
  rw [hzero, add_zero, Finset.filter_filter]

/-! ### Part 3: Nontrivial Positive and Negative Witnesses -/

/-- Positive non-vacuity witness for `grassmannGysinPush` over any nontrivial commutative ring `R`:
for `d = 2`, `m = 1`, `q = 1_{[0, 1]}`, and `μ = (1, 1)`, the push-forward evaluates to `1 ≠ 0`. -/
theorem grassmannGysinPush_witness_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (q : ℤ → R) (μ : YoungDiagram),
      μ.rowLen 0 = 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 ≤ 2 ∧
      grassmannGysinPush q 2 1 (schurSym R 2 μ) = 1 ∧
      grassmannGysinPush q 2 1 (schurSym R 2 μ) ≠ 0 := by
  have hanti : Antitone (![1, 1] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let q : ℤ → R := fun k ↦ if k = 0 then 1 else if k = 1 then 1 else 0
  let μ : YoungDiagram := YoungDiagram.ofRowLensFin ![1, 1] hanti
  have hcol : μ.colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti
  have hr0 : μ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin ![1, 1] hanti 0
  have hr1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin ![1, 1] hanti 1
  have hval : grassmannGysinPush q 2 1 (schurSym R 2 μ) = 1 := by
    rw [grassmannGysinPush_schurSym q hcol, grassmannSchurPush_def, Matrix.det_fin_two]
    simp [Matrix.of_apply, q, hr0, hr1]
  exact ⟨q, μ, hr0, hr1, hcol, hval, hval.symm ▸ one_ne_zero⟩

/-- Negative (nontrivial kernel) witness for `grassmannGysinPush` over any nontrivial commutative
ring `R`: for `d = 2`, `m = 1`, `q = 1_{[0, 1]}`, and `μ = (2, 0)`, `schurSym R 2 μ ≠ 0` while its
Gysin push-forward vanishes. -/
theorem grassmannGysinPush_witness_eq_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (q : ℤ → R) (μ : YoungDiagram),
      μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 0 ∧ μ.colLen 0 ≤ 2 ∧
      schurSym R 2 μ ≠ 0 ∧ grassmannGysinPush q 2 1 (schurSym R 2 μ) = 0 := by
  have hanti : Antitone (![2, 0] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let q : ℤ → R := fun k ↦ if k = 0 then 1 else if k = 1 then 1 else 0
  let μ : YoungDiagram := YoungDiagram.ofRowLensFin ![2, 0] hanti
  have hcol : μ.colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti
  have hr0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLensFin ![2, 0] hanti 0
  have hr1 : μ.rowLen 1 = 0 := YoungDiagram.rowLen_ofRowLensFin ![2, 0] hanti 1
  refine ⟨q, μ, hr0, hr1, hcol, ?_, ?_⟩
  · intro hzero
    have h1 := congrArg (fun x ↦ (schurSymBasis R 2).repr x ⟨μ, hcol⟩) hzero
    rw [← schurSymBasis_apply R 2 ⟨μ, hcol⟩, Module.Basis.repr_self, Finsupp.single_eq_same,
      map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  · refine grassmannGysinPush_schurSym_eq_zero_of_rowLen_lt (by omega) ?_ ?_
    · intro k hk
      simp only [q]
      rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1)]
    · simpa only [Nat.reduceSub, hr1] using Nat.zero_lt_one

end MvPolynomial
