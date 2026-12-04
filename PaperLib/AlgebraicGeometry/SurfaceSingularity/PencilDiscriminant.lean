module

public import PaperLib.AlgebraicGeometry.PlaneCurveBranch.IteratedPencil
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GoodResolution

/-!
# Divisorial Pencil Resolutions, Nodal-Dicritical Trees, and Discriminant Decomposition

Divisorial valuation decompositions of analytic branch intersection multiplicities along good
resolutions of normal complex surface singularities, graded nodal-dicritical boundary trees with
rational and infinite polar weights, critical-branch tree realizations, and the
Lê–Maugendre–Weber / Michel / Delgado–Maugendre critical-locus decomposition for holomorphic
pencils.

## Main declarations

* `PaperLib.AlgebraicGeometry.DivisorialPencilResolution`,
  `PaperLib.AlgebraicGeometry.DivisorialPencilResolution.natDivVal`,
  `PaperLib.AlgebraicGeometry.DivisorialPencilResolution.natStrictInterMult`,
  `PaperLib.AlgebraicGeometry.DivisorialPencilResolution.exceptionalCycleOf`,
  `PaperLib.AlgebraicGeometry.DivisorialPencilResolution.interMult_eq_strictTransform_add_sum`,
  `PaperLib.AlgebraicGeometry.DivisorialPencilResolution` smooth-point, disjoint, and polar-ratio
  lemmas (`interMult_eq_strictTransform_add_divisorialVal`,
  `interMult_eq_excInterMult_mul_of_disjoint`, `polarRatio_eq_divValRatio`,
  `IsCompatibleWithGoodResolution`, `divVal_eq_coeff_pullbackDivisor`): divisorial valuations along
  exceptional components, total-transform intersection decomposition across the exceptional divisor,
  smooth-point specialization along `E_α`, disjoint strict-transform specialization, polar-ratio
  invariance, and compatibility with scheme-theoretic `GoodSurfaceResolution` pullback divisors.
* `PaperLib.AlgebraicGeometry.NodalBoundaryType`,
  `PaperLib.AlgebraicGeometry.DiscriminantPencilTree`,
  `PaperLib.AlgebraicGeometry.DiscriminantPencilTree.iteratedParent`,
  `PaperLib.AlgebraicGeometry.MaximalBranch`,
  `PaperLib.AlgebraicGeometry.MaximalBranch.weightSeq`,
  `PaperLib.AlgebraicGeometry.MaximalBranch.monotone_weightSeq`,
  `PaperLib.AlgebraicGeometry.MaximalBranch.IsEventualWeight`: four nodal-dicritical boundary
  regimes, graded boundary trees with bonding maps and `WithTop ℚ` weights equal to `⊤` on
  `.inftyLeaf`, and maximal ordered sequences with monotone weight profiles.
* `PaperLib.AlgebraicGeometry.IsCriticalBranch`,
  `PaperLib.AlgebraicGeometry.isCriticalBranch_def`,
  `PaperLib.AlgebraicGeometry.isCriticalBranch_comp_algEquiv_iff`,
  `PaperLib.AlgebraicGeometry.planeShearEquiv`,
  `PaperLib.AlgebraicGeometry.CriticalTreeRealization`,
  `PaperLib.AlgebraicGeometry.CriticalTreeRealization.weight_eq_divValRatio`,
  `PaperLib.AlgebraicGeometry.CriticalTreeRealization.polarRatio_eq_weight`,
  `PaperLib.AlgebraicGeometry.CriticalTreeRealization.ratio_eq_weight`,
  `PaperLib.AlgebraicGeometry.CriticalTreeRealization.infty_iff`,
  `PaperLib.AlgebraicGeometry.CriticalTreeRealization.exists_imageBranch_pullback_ratio`:
  non-contracted ramified critical-branch predicate (`1 < branchDirectImageDegree`), invariance
  under local automorphisms and plane shears, and geometric tree realization along a maximal
  branch deriving polar-ratio weight matching, iterated pencil slopes, and pencil termination.
* `PaperLib.AlgebraicGeometry.enatToWithTopRat`,
  `PaperLib.AlgebraicGeometry.HasPencilDiscriminantDecomposition` and its packet/shear lemmas
  (`card_critBranches_eq_sum_card_packet`, `critBranches_isCritical_shearedHom`,
  `interMult_specialFiberCurve_eq`, `interMult_specialFiberGen_eq_of_lt`, `reducedCritDivisor`,
  `divisorInterMult_reducedCritDivisor_eq_sum`): disjoint packet decomposition
  `𝒞(φ) = ⨆_{B ∈ ℬ⁰} 𝒥_B`, special-fibre alignment `ξ_B = g₁`, critical-locus invariance under
  pencil shear, and `WeilDivisor` intersection formulas.
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section DivisorialResolution

/-- A **divisorial pencil resolution** over a normal complex local domain `(A, 𝔪_A)` with
exceptional components indexed by a finite type `ι` packages the weighted dual resolution graph,
the divisorial valuations `divVal α : A → ℕ∞` along each exceptional component `E_α`, the local
strict-transform intersection multiplicities `strictInterMult h γ`, the exceptional intersection
multiplicities `excInterMult α γ`, and the total-transform intersection decomposition over all
exceptional components `E_α`. -/
structure DivisorialPencilResolution (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A] (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Weighted dual resolution graph of the exceptional divisor `E = ⋃_{α ∈ ι} E_α`. -/
  graph : ResolutionGraph ι
  /-- Divisorial valuation `v_{E_α} : A → ℕ∞` along each exceptional component `E_α`. -/
  divVal : ι → A → ℕ∞
  /-- `divVal α 0 = ⊤`. -/
  divVal_zero : ∀ α : ι, divVal α 0 = ⊤
  /-- `divVal α 1 = 0`. -/
  divVal_one : ∀ α : ι, divVal α 1 = 0
  /-- Additivity of `divVal α` on products. -/
  divVal_mul : ∀ (α : ι) (h₁ h₂ : A), divVal α (h₁ * h₂) = divVal α h₁ + divVal α h₂
  /-- Ultrametric inequality for the divisorial valuation `divVal α`. -/
  min_le_divVal_add : ∀ (α : ι) (h₁ h₂ : A), min (divVal α h₁) (divVal α h₂) ≤ divVal α (h₁ + h₂)
  /-- `divVal α h = ⊤` iff `h = 0`. -/
  divVal_eq_top_iff : ∀ (α : ι) (h : A), divVal α h = ⊤ ↔ h = 0
  /-- Intersection multiplicity `(Ṽ(h), γ̃) ∈ ℕ∞` of the strict transform of `h` with the lifted
  branch `γ̃`. -/
  strictInterMult : A → AnalyticBranch A → ℕ∞
  /-- `strictInterMult 0 γ = ⊤`. -/
  strictInterMult_zero : ∀ γ : AnalyticBranch A, strictInterMult 0 γ = ⊤
  /-- `strictInterMult 1 γ = 0`. -/
  strictInterMult_one : ∀ γ : AnalyticBranch A, strictInterMult 1 γ = 0
  /-- Additivity of `strictInterMult` on products. -/
  strictInterMult_mul : ∀ (h₁ h₂ : A) (γ : AnalyticBranch A),
    strictInterMult (h₁ * h₂) γ = strictInterMult h₁ γ + strictInterMult h₂ γ
  /-- Local intersection multiplicity `(E_α, γ̃) ∈ ℕ` of the exceptional component `E_α` with
  the lifted branch `γ̃`. -/
  excInterMult : ι → AnalyticBranch A → ℕ
  /-- Total-transform intersection decomposition along the exceptional divisor `E`:
  `I_o(h, γ) = (Ṽ(h), γ̃) + ∑_{α ∈ ι} (E_α, γ̃) · v_{E_α}(h)`. -/
  totalTransform_decomp : ∀ (h : A) (γ : AnalyticBranch A),
    γ.interMult h = strictInterMult h γ + ∑ α : ι, (excInterMult α γ : ℕ∞) * divVal α h

namespace DivisorialPencilResolution

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (P : DivisorialPencilResolution A ι)

attribute [simp] divVal_zero divVal_one divVal_mul divVal_eq_top_iff
  strictInterMult_zero strictInterMult_one strictInterMult_mul

/-- `P.divVal α (-1) = 0`. -/
theorem divVal_neg_one (α : ι) : P.divVal α (-1) = 0 := by
  have hmul : P.divVal α ((-1 : A) * (-1)) = 0 := by rw [neg_one_mul, neg_neg, P.divVal_one]
  rw [P.divVal_mul] at hmul
  exact (add_eq_zero.mp hmul).1

/-- Invariance of `P.divVal α` under negation. -/
@[simp]
theorem divVal_neg (α : ι) (h : A) : P.divVal α (-h) = P.divVal α h := by
  rw [← neg_one_mul h, P.divVal_mul, P.divVal_neg_one, zero_add]

/-- Ultrametric equality when two elements have distinct divisorial valuations along `E_α`. -/
theorem divVal_add_of_ne (α : ι) {h₁ h₂ : A} (hne : P.divVal α h₁ ≠ P.divVal α h₂) :
    P.divVal α (h₁ + h₂) = min (P.divVal α h₁) (P.divVal α h₂) := by
  wlog hlt : P.divVal α h₁ < P.divVal α h₂ generalizing h₁ h₂
  · rw [add_comm, min_comm]
    exact this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine le_antisymm ?_ (P.min_le_divVal_add α h₁ h₂)
  rw [min_eq_left hlt.le]
  have hmin := P.min_le_divVal_add α (h₁ + h₂) (-h₂)
  rw [add_neg_cancel_right, P.divVal_neg] at hmin
  rcases le_or_gt (P.divVal α (h₁ + h₂)) (P.divVal α h₁) with hle | hgt
  · exact hle
  · exact False.elim (lt_irrefl _ (lt_of_lt_of_le (lt_min hgt hlt) hmin))

/-- Compatibility of `P.divVal α` with natural powers. -/
@[simp]
theorem divVal_pow (α : ι) (h : A) (n : ℕ) : P.divVal α (h ^ n) = n • P.divVal α h := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, P.divVal_mul, ih, succ_nsmul, add_comm]

/-- Compatibility of `P.strictInterMult` with natural powers. -/
@[simp]
theorem strictInterMult_pow (h : A) (γ : AnalyticBranch A) (n : ℕ) :
    P.strictInterMult (h ^ n) γ = n • P.strictInterMult h γ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, P.strictInterMult_mul, ih, succ_nsmul, add_comm]

/-- Natural-number-valued divisorial valuation `(P.divVal α h).toNat` (faithful for `h ≠ 0`). -/
@[expose]
noncomputable def natDivVal (α : ι) (h : A) : ℕ := (P.divVal α h).toNat

/-- Definitional unfolding of `natDivVal`. -/
theorem natDivVal_def (α : ι) (h : A) : P.natDivVal α h = (P.divVal α h).toNat := rfl

/-- Positivity of `P.natDivVal α h` implies `h ≠ 0`. -/
theorem ne_zero_of_natDivVal_pos {α : ι} {h : A} (hpos : 0 < P.natDivVal α h) : h ≠ 0 := by
  intro h0
  subst h0
  rw [natDivVal_def, P.divVal_zero, ENat.toNat_top] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Outside `0`, `(P.natDivVal α h : ℕ∞)` faithfully recovers `P.divVal α h`. -/
theorem natCast_natDivVal (α : ι) {h : A} (hh : h ≠ 0) :
    (P.natDivVal α h : ℕ∞) = P.divVal α h :=
  ENat.natCast_toNat ((P.divVal_eq_top_iff α h).not.mpr hh)

/-- Natural-number-valued strict-transform intersection `(P.strictInterMult h γ).toNat`. -/
@[expose]
noncomputable def natStrictInterMult (h : A) (γ : AnalyticBranch A) : ℕ :=
  (P.strictInterMult h γ).toNat

/-- Definitional unfolding of `natStrictInterMult`. -/
theorem natStrictInterMult_def (h : A) (γ : AnalyticBranch A) :
    P.natStrictInterMult h γ = (P.strictInterMult h γ).toNat := rfl

/-- The exceptional cycle `∑ α, (P.natDivVal α h : ℤ) [E_α]` of `h ∈ A`. -/
@[expose]
noncomputable def exceptionalCycleOf (h : A) : ExceptionalCycle ι :=
  fun α ↦ (P.natDivVal α h : ℤ)

/-- Definitional unfolding of `exceptionalCycleOf`. -/
theorem exceptionalCycleOf_def (h : A) (α : ι) :
    P.exceptionalCycleOf h α = (P.natDivVal α h : ℤ) := rfl

/-- **Full total-transform intersection decomposition**:
`I_o(h, γ) = (Ṽ(h), γ̃) + ∑_{α ∈ ι} (E_α, γ̃) · v_{E_α}(h)`. -/
theorem interMult_eq_strictTransform_add_sum (h : A) (γ : AnalyticBranch A) :
    γ.interMult h =
      P.strictInterMult h γ + ∑ α : ι, (P.excInterMult α γ : ℕ∞) * P.divVal α h :=
  P.totalTransform_decomp h γ

/-- **Single-component smooth-point total-transform decomposition**: when `γ̃` meets no exceptional
component other than `E_α` (`∀ β ≠ α, P.excInterMult β γ = 0`), `γ.interMult h` decomposes as
`P.strictInterMult h γ + (P.excInterMult α γ : ℕ∞) * P.divVal α h`. -/
theorem interMult_eq_strictTransform_add_divisorialVal
    (α : ι) (h : A) (γ : AnalyticBranch A)
    (hother : ∀ β : ι, β ≠ α → P.excInterMult β γ = 0) :
    γ.interMult h =
      P.strictInterMult h γ + (P.excInterMult α γ : ℕ∞) * P.divVal α h := by
  rw [P.totalTransform_decomp h γ]
  congr 1
  refine Finset.sum_eq_single α ?_ ?_
  · intro β _ hβα
    rw [hother β hβα, Nat.cast_zero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ α))

/-- **Disjoint strict-transform corollary**: when `γ̃` meets only `E_α` and the strict transform of
`h` does not meet `γ̃` (`P.strictInterMult h γ = 0`), the intersection multiplicity reduces to
`(P.excInterMult α γ : ℕ∞) * P.divVal α h`. -/
theorem interMult_eq_excInterMult_mul_of_disjoint
    {α : ι} {h : A} {γ : AnalyticBranch A}
    (hdisj : P.strictInterMult h γ = 0)
    (hother : ∀ β : ι, β ≠ α → P.excInterMult β γ = 0) :
    γ.interMult h = (P.excInterMult α γ : ℕ∞) * P.divVal α h := by
  rw [P.interMult_eq_strictTransform_add_divisorialVal α h γ hother, hdisj, zero_add]

/-- Every divisorial contribution `(P.excInterMult α γ : ℕ∞) * P.divVal α h` bounds `γ.interMult h`
from below. -/
theorem excInterMult_mul_divVal_le_interMult (α : ι) (h : A) (γ : AnalyticBranch A) :
    (P.excInterMult α γ : ℕ∞) * P.divVal α h ≤ γ.interMult h := by
  rw [P.totalTransform_decomp h γ]
  have hsingle : (P.excInterMult α γ : ℕ∞) * P.divVal α h ≤
      ∑ β : ι, (P.excInterMult β γ : ℕ∞) * P.divVal β h :=
    Finset.single_le_sum (f := fun β ↦ (P.excInterMult β γ : ℕ∞) * P.divVal β h)
      (fun _ _ ↦ bot_le) (Finset.mem_univ α)
  exact hsingle.trans le_add_self

/-- The strict-transform intersection `P.strictInterMult h γ` bounds `γ.interMult h` from below. -/
theorem strictInterMult_le_interMult (h : A) (γ : AnalyticBranch A) :
    P.strictInterMult h γ ≤ γ.interMult h := by
  rw [P.totalTransform_decomp h γ]; exact le_self_add

/-- When `γ̃` meets no exceptional component (`∀ α, P.excInterMult α γ = 0`), `γ.interMult h`
coincides with `P.strictInterMult h γ`. -/
theorem interMult_eq_strictTransform_of_excInterMult_eq_zero
    {γ : AnalyticBranch A} (hexc : ∀ α : ι, P.excInterMult α γ = 0) (h : A) :
    γ.interMult h = P.strictInterMult h γ := by
  rw [P.totalTransform_decomp h γ]
  have hsum : (∑ α : ι, (P.excInterMult α γ : ℕ∞) * P.divVal α h) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hexc α, Nat.cast_zero, zero_mul]
  rw [hsum, add_zero]

/-- For every `h : A`, the strict transform of `h` contains `γ̃` (`P.strictInterMult h γ = ⊤`)
if and only if `h ∈ γ.branchPrime`. -/
theorem strictInterMult_eq_top_iff {h : A} {γ : AnalyticBranch A} :
    P.strictInterMult h γ = ⊤ ↔ h ∈ γ.branchPrime := by
  rw [← γ.interMult_eq_top_iff]
  constructor
  · intro htop
    exact top_le_iff.mp (htop ▸ P.strictInterMult_le_interMult h γ)
  · intro htop
    by_cases hh : h = 0
    · subst hh; exact P.strictInterMult_zero γ
    have hsum_ne : (∑ α : ι, (P.excInterMult α γ : ℕ∞) * P.divVal α h) ≠ ⊤ := by
      have hterm : ∀ α ∈ (Finset.univ : Finset ι),
          (P.excInterMult α γ : ℕ∞) * P.divVal α h < ⊤ := fun α _ ↦
        WithTop.mul_lt_top (WithTop.coe_lt_top _)
          (lt_top_iff_ne_top.mpr ((P.divVal_eq_top_iff α h).not.mpr hh))
      exact ne_of_lt (WithTop.sum_lt_top.mpr hterm)
    have hdecomp := P.totalTransform_decomp h γ
    rw [htop] at hdecomp
    by_contra hne
    have hs_lt : P.strictInterMult h γ < ⊤ := lt_top_iff_ne_top.mpr hne
    have hsum_lt : (∑ α : ι, (P.excInterMult α γ : ℕ∞) * P.divVal α h) < ⊤ :=
      lt_top_iff_ne_top.mpr hsum_ne
    exact ne_of_lt (WithTop.add_lt_top.mpr ⟨hs_lt, hsum_lt⟩) hdecomp.symm

/-- Natural-number total-transform decomposition across all exceptional components for
`h ∉ γ.branchPrime` with `h ≠ 0`. -/
theorem natInterMult_eq_strictTransform_add_sum
    {h : A} {γ : AnalyticBranch A} (hh : h ≠ 0) (hbr : h ∉ γ.branchPrime) :
    γ.natInterMult h =
      P.natStrictInterMult h γ + ∑ α : ι, P.excInterMult α γ * P.natDivVal α h := by
  have hdecomp := P.totalTransform_decomp h γ
  have hsum : (∑ α : ι, (P.excInterMult α γ : ℕ∞) * P.divVal α h) =
      ((∑ α : ι, P.excInterMult α γ * P.natDivVal α h : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [← P.natCast_natDivVal α hh, Nat.cast_mul]
  rw [← γ.natCast_natInterMult hbr, hsum] at hdecomp
  have hs_ne : P.strictInterMult h γ ≠ ⊤ :=
    (P.strictInterMult_eq_top_iff).not.mpr hbr
  rw [← ENat.natCast_toNat hs_ne, ← Nat.cast_add, Nat.cast_inj] at hdecomp
  exact hdecomp

/-- Natural-number total-transform decomposition at a smooth point of `E_α` for `h ∉ γ.branchPrime`
with `h ≠ 0`. -/
theorem natInterMult_eq_strictTransform_add_divisorialVal
    (α : ι) {h : A} {γ : AnalyticBranch A} (hh : h ≠ 0) (hbr : h ∉ γ.branchPrime)
    (hother : ∀ β : ι, β ≠ α → P.excInterMult β γ = 0) :
    γ.natInterMult h = P.natStrictInterMult h γ + P.excInterMult α γ * P.natDivVal α h := by
  have hdecomp := P.interMult_eq_strictTransform_add_divisorialVal α h γ hother
  rw [← γ.natCast_natInterMult hbr, ← P.natCast_natDivVal α hh] at hdecomp
  have hs_ne : P.strictInterMult h γ ≠ ⊤ := (P.strictInterMult_eq_top_iff).not.mpr hbr
  rw [← ENat.natCast_toNat hs_ne, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj] at hdecomp
  exact hdecomp

/-- Natural-number disjoint strict-transform formula when `γ̃` meets only `E_α`,
`P.strictInterMult h γ = 0`, and `h ≠ 0`. -/
theorem natInterMult_eq_excInterMult_mul_of_disjoint
    {α : ι} {h : A} {γ : AnalyticBranch A} (hh : h ≠ 0)
    (hdisj : P.strictInterMult h γ = 0)
    (hother : ∀ β : ι, β ≠ α → P.excInterMult β γ = 0) :
    γ.natInterMult h = P.excInterMult α γ * P.natDivVal α h := by
  have hdecomp := P.interMult_eq_excInterMult_mul_of_disjoint hdisj hother
  rw [← P.natCast_natDivVal α hh, ← Nat.cast_mul] at hdecomp
  rw [γ.natInterMult_def, hdecomp, ENat.toNat_natCast]

/-- **Polar-ratio invariance along an exceptional component**: if `γ̃` meets only `E_α` cleanly
(`∀ β ≠ α, P.excInterMult β γ = 0` and `0 < P.excInterMult α γ`), two nonzero elements `f, g ∈ A`
have strict transforms disjoint from `γ̃`, and `P.natDivVal α g > 0`, then the rational intersection
ratio `I_o(f, γ) / I_o(g, γ)` equals the divisorial valuation ratio `v_{E_α}(f) / v_{E_α}(g)`. -/
theorem polarRatio_eq_divValRatio
    {α : ι} {f g : A} {γ : AnalyticBranch A} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdisj_f : P.strictInterMult f γ = 0) (hdisj_g : P.strictInterMult g γ = 0)
    (hother : ∀ β : ι, β ≠ α → P.excInterMult β γ = 0)
    (hexc : 0 < P.excInterMult α γ) (hvg : 0 < P.natDivVal α g) :
    (γ.natInterMult f : ℚ) / (γ.natInterMult g : ℚ) =
      (P.natDivVal α f : ℚ) / (P.natDivVal α g : ℚ) := by
  have hexc_q : (P.excInterMult α γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hexc.ne'
  have hvg_q : (P.natDivVal α g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hvg.ne'
  rw [P.natInterMult_eq_excInterMult_mul_of_disjoint hf hdisj_f hother,
    P.natInterMult_eq_excInterMult_mul_of_disjoint hg hdisj_g hother, Nat.cast_mul, Nat.cast_mul]
  field_simp

/-- Compatibility of a `DivisorialPencilResolution A ι` with a scheme-theoretic
`GoodSurfaceResolution ι` along a localization ring homomorphism `φ : Γ(R.base, ⊤) →+* A`. -/
def IsCompatibleWithGoodResolution (R : GoodSurfaceResolution ι)
    (φ : Γ(R.base, ⊤) →+* A) : Prop :=
  P.graph = R.graph ∧
    ∀ (α : ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0),
      P.divVal α (φ f) = ((R.exceptionalPart f hf α).toNat : ℕ∞)

/-- When `P.IsCompatibleWithGoodResolution R φ`, the divisorial valuation `P.divVal α (φ f)`
matches the coefficient of `R.exceptionalPoint α` in the total-transform `WeilDivisor`
`R.pullbackDivisor f hf`. -/
theorem divVal_eq_coeff_pullbackDivisor {R : GoodSurfaceResolution ι}
    {φ : Γ(R.base, ⊤) →+* A} (hcompat : P.IsCompatibleWithGoodResolution R φ)
    (α : ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    P.divVal α (φ f) =
      ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (R.pullbackDivisor f hf) (R.exceptionalPoint α)).toNat : ℕ∞) := by
  rw [hcompat.2 α f hf, R.coeff_pullbackDivisor, R.exceptionalPart_apply]

end DivisorialPencilResolution

end DivisorialResolution

section NodalDicriticalTree

/-- Canonical embedding `ℕ∞ → WithTop ℚ` mapping `⊤ ↦ ⊤` and `(n : ℕ) ↦ (n : ℚ)`. -/
@[expose]
def enatToWithTopRat : ℕ∞ → WithTop ℚ
  | ⊤ => ⊤
  | (n : ℕ) => ((n : ℚ) : WithTop ℚ)

@[simp] theorem enatToWithTopRat_top : enatToWithTopRat ⊤ = ⊤ := rfl
@[simp] theorem enatToWithTopRat_natCast (n : ℕ) :
    enatToWithTopRat (n : ℕ∞) = ((n : ℚ) : WithTop ℚ) := rfl
@[simp] theorem enatToWithTopRat_zero : enatToWithTopRat 0 = 0 := rfl
@[simp] theorem enatToWithTopRat_one : enatToWithTopRat 1 = 1 := rfl

/-- Additivity of `enatToWithTopRat`. -/
@[simp]
theorem enatToWithTopRat_add (a b : ℕ∞) :
    enatToWithTopRat (a + b) = enatToWithTopRat a + enatToWithTopRat b := by
  cases a with
  | top => simp
  | coe m =>
      cases b with
      | top => simp
      | coe n =>
          rw [← Nat.cast_add, enatToWithTopRat_natCast, enatToWithTopRat_natCast,
            enatToWithTopRat_natCast, Nat.cast_add, WithTop.coe_add]

/-- Multiplicativity of `enatToWithTopRat` on natural numbers. -/
theorem enatToWithTopRat_natCast_mul (m n : ℕ) :
    enatToWithTopRat ((m * n : ℕ) : ℕ∞) =
      ((m : ℚ) : WithTop ℚ) * ((n : ℚ) : WithTop ℚ) := by
  rw [enatToWithTopRat_natCast, Nat.cast_mul, WithTop.coe_mul]

/-- Classification of boundary pieces in the nodal-dicritical tree of a pencil `φ = (f, g)`:
* `nodalZone`: nodal separator zone between dicritical components;
* `dicriticalComplement`: open dicritical zone away from critical points of `φ|_{E_α}`;
* `dicriticalCriticalPoint`: critical point of the restriction `φ|_{E_α}` on a dicritical
  component;
* `inftyLeaf`: infinite-weight terminal leaf corresponding to a strict-transform component of
  `f = 0`. -/
inductive NodalBoundaryType where
  | nodalZone
  | dicriticalComplement
  | dicriticalCriticalPoint
  | inftyLeaf
  deriving DecidableEq, Repr

/-- A **graded discriminant pencil tree** packaging the inverse system of boundary pieces
`level : ℕ → Type*`, bonding maps `parent : ∀ n, level (n + 1) → level n`, nodal-dicritical
boundary types, and rational/infinite weights `weight : ∀ n, level n → WithTop ℚ` equal to `⊤`
precisely on `.inftyLeaf`. -/
structure DiscriminantPencilTree where
  /-- Graded boundary sets `ℬ_n` at depth `n : ℕ`. -/
  level : ℕ → Type*
  /-- Boundary type of each node `B ∈ ℬ_n`. -/
  boundaryType : ∀ n : ℕ, level n → NodalBoundaryType
  /-- Bonding maps `π_{n+1, n} : ℬ_{n+1} → ℬ_n` toward the root. -/
  parent : ∀ n : ℕ, level (n + 1) → level n
  /-- Rational or infinite polar-ratio weight `q(B) ∈ WithTop ℚ`. -/
  weight : ∀ n : ℕ, level n → WithTop ℚ
  /-- A node has weight `⊤` if and only if its boundary type is `.inftyLeaf`. -/
  weight_eq_top_iff : ∀ (n : ℕ) (B : level n), weight n B = ⊤ ↔ boundaryType n B = .inftyLeaf
  /-- Monotonicity of weights outward along the tree: `weight n (parent n B) ≤ weight (n + 1) B`. -/
  weight_parent_le : ∀ (n : ℕ) (B : level (n + 1)), weight n (parent n B) ≤ weight (n + 1) B
  /-- Descendants of `.inftyLeaf` nodes remain `.inftyLeaf`. -/
  inftyLeaf_stable : ∀ (n : ℕ) (B : level (n + 1)),
    boundaryType n (parent n B) = .inftyLeaf → boundaryType (n + 1) B = .inftyLeaf

namespace DiscriminantPencilTree

variable (T : DiscriminantPencilTree)

/-- Weight of an `.inftyLeaf` boundary node is `⊤`. -/
@[simp]
theorem weight_of_inftyLeaf {n : ℕ} {B : T.level n}
    (hB : T.boundaryType n B = .inftyLeaf) : T.weight n B = ⊤ :=
  (T.weight_eq_top_iff n B).mpr hB

/-- Weight of any non-`.inftyLeaf` boundary node is finite (`≠ ⊤`). -/
theorem weight_ne_top_of_ne_inftyLeaf {n : ℕ} {B : T.level n}
    (hB : T.boundaryType n B ≠ .inftyLeaf) : T.weight n B ≠ ⊤ :=
  (T.weight_eq_top_iff n B).not.mpr hB

/-- Iterated bonding map `π_{n, m} : T.level n → T.level m` for `m ≤ n`. -/
@[expose]
def iteratedParent : ∀ {m n : ℕ}, m ≤ n → T.level n → T.level m
  | _, 0, hmn, B => by have hm0 : _ = 0 := Nat.eq_zero_of_le_zero hmn; subst hm0; exact B
  | m, n + 1, hmn, B =>
      if h : m = n + 1 then h ▸ B
      else iteratedParent (Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)) (T.parent n B)

/-- Iterated bonding map at equal levels is the identity. -/
@[simp]
theorem iteratedParent_refl (n : ℕ) (B : T.level n) : T.iteratedParent (le_refl n) B = B := by
  cases n with | zero => rfl | succ n => simp [iteratedParent]

/-- Iterated bonding map at one step `n ≤ n + 1` equals `T.parent n`. -/
@[simp]
theorem iteratedParent_succ (n : ℕ) (B : T.level (n + 1)) :
    T.iteratedParent (Nat.le_succ n) B = T.parent n B := by
  simp [iteratedParent]

/-- Monotonicity of `T.weight` under `T.iteratedParent`. -/
theorem weight_iteratedParent_le :
    ∀ {m n : ℕ} (hmn : m ≤ n) (B : T.level n),
      T.weight m (T.iteratedParent hmn B) ≤ T.weight n B
  | _, 0, hmn, B => by have hm0 : _ = 0 := Nat.eq_zero_of_le_zero hmn; subst hm0; exact le_rfl
  | m, n + 1, hmn, B => by
      simp only [iteratedParent]; split_ifs with h
      · subst h; exact le_rfl
      · exact (weight_iteratedParent_le _ (T.parent n B)).trans (T.weight_parent_le n B)

/-- Stability of `.inftyLeaf` under `T.iteratedParent`. -/
theorem inftyLeaf_iteratedParent :
    ∀ {m n : ℕ} (hmn : m ≤ n) (B : T.level n),
      T.boundaryType m (T.iteratedParent hmn B) = .inftyLeaf →
        T.boundaryType n B = .inftyLeaf
  | _, 0, hmn, B, hleaf => by
      have hm0 : _ = 0 := Nat.eq_zero_of_le_zero hmn; subst hm0; exact hleaf
  | m, n + 1, hmn, B, hleaf => by
      simp only [iteratedParent] at hleaf; split_ifs at hleaf with h
      · subst h; exact hleaf
      · exact T.inftyLeaf_stable n B (inftyLeaf_iteratedParent _ (T.parent n B) hleaf)

end DiscriminantPencilTree

/-- A **maximal ordered sequence** (coherent projective thread) in a `DiscriminantPencilTree` `T`,
consisting of a node `seq n : T.level n` at every depth `n : ℕ` compatible with `T.parent`. -/
@[ext]
structure MaximalBranch (T : DiscriminantPencilTree) where
  /-- Node at level `n`. -/
  seq : ∀ n : ℕ, T.level n
  /-- Projective compatibility `T.parent n (seq (n + 1)) = seq n`. -/
  parent_seq : ∀ n : ℕ, T.parent n (seq (n + 1)) = seq n

namespace MaximalBranch

variable {T : DiscriminantPencilTree} (β : MaximalBranch T)

/-- Compatibility of a `MaximalBranch` with `T.iteratedParent`. -/
theorem iteratedParent_seq :
    ∀ {m n : ℕ} (hmn : m ≤ n), T.iteratedParent hmn (β.seq n) = β.seq m
  | _, 0, hmn => by have hm0 : _ = 0 := Nat.eq_zero_of_le_zero hmn; subst hm0; rfl
  | m, n + 1, hmn => by
      simp only [DiscriminantPencilTree.iteratedParent]; split_ifs with h
      · subst h; rfl
      · rw [β.parent_seq n, iteratedParent_seq]

/-- Sequence of weights `n ↦ T.weight n (β.seq n)` along a maximal branch `β`. -/
@[expose]
def weightSeq (n : ℕ) : WithTop ℚ := T.weight n (β.seq n)

/-- Definitional unfolding of `weightSeq`. -/
theorem weightSeq_def (n : ℕ) : β.weightSeq n = T.weight n (β.seq n) := rfl

/-- The weight sequence along any `MaximalBranch` is monotone nondecreasing in `WithTop ℚ`. -/
theorem monotone_weightSeq : Monotone β.weightSeq := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [weightSeq_def, weightSeq_def, ← β.parent_seq n]
  exact T.weight_parent_le n (β.seq (n + 1))

/-- Predicate asserting that the weight sequence along `β` stabilizes eventually to `q`. -/
def IsEventualWeight (q : WithTop ℚ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, β.weightSeq n = q

/-- Uniqueness of the eventual weight along a maximal branch. -/
theorem IsEventualWeight.unique {q₁ q₂ : WithTop ℚ}
    (h₁ : β.IsEventualWeight q₁) (h₂ : β.IsEventualWeight q₂) : q₁ = q₂ := by
  obtain ⟨N₁, hN₁⟩ := h₁; obtain ⟨N₂, hN₂⟩ := h₂
  exact (hN₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (hN₂ (max N₁ N₂) (le_max_right _ _))

/-- If `β` enters `.inftyLeaf` at level `m`, its weight equals `⊤` at all levels `n ≥ m`. -/
theorem weightSeq_eq_top_of_inftyLeaf {m n : ℕ}
    (hm : T.boundaryType m (β.seq m) = .inftyLeaf) (hmn : m ≤ n) :
    β.weightSeq n = ⊤ :=
  top_unique <| (T.weight_of_inftyLeaf hm).symm.trans_le (β.monotone_weightSeq hmn)

/-- If `β` enters `.inftyLeaf` at level `m`, its eventual weight is `⊤`. -/
theorem isEventualWeight_top_of_inftyLeaf {m : ℕ}
    (hm : T.boundaryType m (β.seq m) = .inftyLeaf) : β.IsEventualWeight ⊤ :=
  ⟨m, fun _ hmn ↦ β.weightSeq_eq_top_of_inftyLeaf hm hmn⟩

end MaximalBranch

section CriticalBranchRealization

/-- An analytic branch `γ : AnalyticBranch A` is **critical** for a plane projection
`φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A` if `γ` is not contracted by `φ` (there
exists an image branch `δ` with `δ.branchPrime = γ.branchPrime.comap φ.toRingHom`) and for every
such image branch `δ`, the direct image ramification degree `branchDirectImageDegree φ γ δ himg`
is strictly greater than `1`. -/
def IsCriticalBranch {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A]
    (φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A) (γ : AnalyticBranch A) : Prop :=
  (∃ δ : AnalyticBranch (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)),
      δ.branchPrime = γ.branchPrime.comap φ.toRingHom) ∧
    ∀ (δ : AnalyticBranch (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)))
      (himg : δ.branchPrime = γ.branchPrime.comap φ.toRingHom),
      1 < branchDirectImageDegree φ γ δ himg

/-- Definitional unfolding of `IsCriticalBranch`. -/
theorem isCriticalBranch_def {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A]
    (φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A) (γ : AnalyticBranch A) :
    IsCriticalBranch φ γ ↔
      (∃ δ : AnalyticBranch (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)),
          δ.branchPrime = γ.branchPrime.comap φ.toRingHom) ∧
        ∀ (δ : AnalyticBranch (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)))
          (himg : δ.branchPrime = γ.branchPrime.comap φ.toRingHom),
          1 < branchDirectImageDegree φ γ δ himg :=
  Iff.rfl

private noncomputable def pushforwardBranchByEquiv {B : Type*} [CommRing B] [IsDomain B]
    [IsLocalRing B] [Algebra ℂ B] [IsComplexResidueLocal B]
    (σ : B ≃ₐ[ℂ] B) (δ : AnalyticBranch B) : AnalyticBranch B where
  param := δ.param.comp σ.symm.toAlgHom
  ker_ne_bot := by
    have hex : ∃ b : B, b ∈ δ.branchPrime ∧ b ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact δ.ker_ne_bot (Ideal.ext fun b ↦ ⟨fun hb ↦ hnone b hb, fun hb ↦ by
        rw [Ideal.mem_bot] at hb; subst hb; exact Submodule.zero_mem _⟩)
    obtain ⟨b, hb, hb0⟩ := hex
    intro hbot
    apply hb0
    have hmem : σ b ∈ RingHom.ker (δ.param.comp σ.symm.toAlgHom).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
        AlgEquiv.coe_toAlgHom, Function.comp_apply, σ.symm_apply_apply]
      exact δ.mem_branchPrime_iff.mp hb
    have h0 : σ b ∈ (⊥ : Ideal B) := hbot ▸ hmem
    rw [Ideal.mem_bot] at h0
    exact σ.injective (by simpa using h0)
  ker_ne_maximalIdeal := by
    have hlocal : IsLocalHom σ.symm.toAlgHom.toRingHom := isLocalHom_of_localEval σ.symm.toAlgHom
    intro heq
    obtain ⟨b, hb_max, hb_not⟩ := δ.exists_mem_maximalIdeal_notMem_branchPrime
    apply hb_not
    have hσ : σ b ∈ IsLocalRing.maximalIdeal B := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb_max ⊢
      intro hu
      exact hb_max (isUnit_of_map_unit σ.symm.toAlgHom.toRingHom _ (by simpa using hu))
    rw [← heq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, σ.symm_apply_apply] at hσ
    exact δ.mem_branchPrime_iff.mpr hσ
  finite_quotient_range := by
    have hrange : (δ.param.comp σ.symm.toAlgHom).range = δ.param.range := by
      ext z
      simp only [AlgHom.mem_range, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨σ.symm b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨σ b, by simpa using hb⟩⟩
    rw [hrange]
    exact δ.finite_quotient_range

private lemma branchDirectImageDegree_comp_algEquiv {B A : Type*}
    [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℂ B] [IsComplexResidueLocal B]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A] [IsComplexResidueLocal A]
    (φ : B →ₐ[ℂ] A) (σ : B ≃ₐ[ℂ] B) (γ : AnalyticBranch A) (δ : AnalyticBranch B)
    (himg : δ.branchPrime = γ.branchPrime.comap (φ.comp σ.toAlgHom).toRingHom) :
    let δ' := pushforwardBranchByEquiv σ δ
    ∃ himg' : δ'.branchPrime = γ.branchPrime.comap φ.toRingHom,
      branchDirectImageDegree (φ.comp σ.toAlgHom) γ δ himg =
        branchDirectImageDegree φ γ δ' himg' := by
  intro δ'
  have himg' : δ'.branchPrime = γ.branchPrime.comap φ.toRingHom := by
    ext b
    rw [AnalyticBranch.mem_branchPrime_iff, Ideal.mem_comap, γ.mem_branchPrime_iff]
    change δ.param (σ.symm b) = 0 ↔ γ.param (φ b) = 0
    rw [← δ.mem_branchPrime_iff, himg, Ideal.mem_comap, γ.mem_branchPrime_iff]
    simp
  refine ⟨himg', ?_⟩
  obtain ⟨b, hb_max, hb_not⟩ := δ.exists_mem_maximalIdeal_notMem_branchPrime
  have hb_ne_top : δ.interMult b ≠ ⊤ := δ.interMult_eq_top_iff.not.mpr hb_not
  have hb_pos : 0 < δ.interMult b :=
    lt_of_lt_of_le (zero_lt_one) (δ.one_le_interMult_iff.mpr hb_max)
  have h1 := interMult_pullback_eq_mul (φ.comp σ.toAlgHom) γ δ himg b
  have h2 := interMult_pullback_eq_mul φ γ δ' himg' (σ b)
  have hδ'_inter : δ'.interMult (σ b) = δ.interMult b := by
    dsimp only [δ', pushforwardBranchByEquiv]
    rw [AnalyticBranch.interMult_def, AnalyticBranch.interMult_def, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, σ.symm_apply_apply]
  change γ.interMult (φ (σ b)) =
    (branchDirectImageDegree (φ.comp σ.toAlgHom) γ δ himg : ℕ∞) * δ.interMult b at h1
  rw [hδ'_inter, h1] at h2
  obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp hb_ne_top
  rw [← hnb] at h2 hb_pos
  have hnb_pos : 0 < nb := by simpa using hb_pos
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at h2
  exact Nat.eq_of_mul_eq_mul_right hnb_pos h2

/-- Criticality is invariant under precomposition by any `ℂ`-algebra automorphism of `ℂ{x, y}`. -/
theorem isCriticalBranch_comp_algEquiv_iff {A : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A] [IsComplexResidueLocal A]
    (φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A)
    (σ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) ≃ₐ[ℂ] TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ))
    (γ : AnalyticBranch A) :
    IsCriticalBranch (φ.comp σ.toAlgHom) γ ↔ IsCriticalBranch φ γ := by
  have haux : ∀ (ψ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A)
      (τ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) ≃ₐ[ℂ] TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)),
      IsCriticalBranch (ψ.comp τ.toAlgHom) γ → IsCriticalBranch ψ γ := by
    intro ψ τ ⟨⟨δ, himg⟩, hdeg⟩
    have hcomp := branchDirectImageDegree_comp_algEquiv ψ τ γ δ himg
    refine ⟨⟨pushforwardBranchByEquiv τ δ, hcomp.choose⟩, fun δ₀ himg₀ ↦ ?_⟩
    have himg₀' : δ₀.branchPrime =
        γ.branchPrime.comap ((ψ.comp τ.toAlgHom).comp τ.symm.toAlgHom).toRingHom := by
      ext b
      simp [himg₀, Ideal.mem_comap]
    have hback := branchDirectImageDegree_comp_algEquiv (ψ.comp τ.toAlgHom) τ.symm γ δ₀ himg₀'
    have hdeg_pos : 1 < branchDirectImageDegree (ψ.comp τ.toAlgHom) γ
        (pushforwardBranchByEquiv τ.symm δ₀) hback.choose :=
      hdeg _ hback.choose
    have heq : branchDirectImageDegree ((ψ.comp τ.toAlgHom).comp τ.symm.toAlgHom) γ δ₀ himg₀' =
        branchDirectImageDegree ψ γ δ₀ himg₀ := by
      obtain ⟨b, hb_max, hb_not⟩ := δ₀.exists_mem_maximalIdeal_notMem_branchPrime
      have hb_ne_top : δ₀.interMult b ≠ ⊤ := δ₀.interMult_eq_top_iff.not.mpr hb_not
      have hb_pos : 0 < δ₀.interMult b :=
        lt_of_lt_of_le zero_lt_one (δ₀.one_le_interMult_iff.mpr hb_max)
      have hL := interMult_pullback_eq_mul ((ψ.comp τ.toAlgHom).comp τ.symm.toAlgHom) γ δ₀
        himg₀' b
      have hR := interMult_pullback_eq_mul ψ γ δ₀ himg₀ b
      have hval : ((ψ.comp τ.toAlgHom).comp τ.symm.toAlgHom) b = ψ b := by simp
      change γ.interMult (((ψ.comp τ.toAlgHom).comp τ.symm.toAlgHom) b) =
        (branchDirectImageDegree ((ψ.comp τ.toAlgHom).comp τ.symm.toAlgHom) γ δ₀ himg₀' : ℕ∞) *
          δ₀.interMult b at hL
      rw [hval] at hL
      rw [hL] at hR
      obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp hb_ne_top
      rw [← hnb] at hR hb_pos
      have hnb_pos : 0 < nb := by simpa using hb_pos
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at hR
      exact Nat.eq_of_mul_eq_mul_right hnb_pos hR
    rw [← heq, hback.choose_spec]
    exact hdeg_pos
  refine ⟨haux φ σ, fun hψ ↦ ?_⟩
  have hcomp : ((φ.comp σ.toAlgHom).comp σ.symm.toAlgHom) = φ := by
    ext x; simp
  rw [← hcomp] at hψ
  exact haux (φ.comp σ.toAlgHom) σ.symm hψ

/-- The shear `ℂ`-algebra automorphism `(x, y) ↦ (x, y + λ x)` on
`TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
@[expose]
noncomputable def planeShearEquiv (lam : ℂ) :
    TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) ≃ₐ[ℂ] TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) where
  toFun := TauCeti.analyticGerms.pullbackAlgHom
    (fun z : Fin 2 → ℂ ↦ ![z 0, z 1 + lam * z 0])
    (AnalyticAt.pi fun i ↦ by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).add
          (analyticAt_const.mul
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)))
    (by ext i; fin_cases i <;> simp)
  invFun := TauCeti.analyticGerms.pullbackAlgHom
    (fun z : Fin 2 → ℂ ↦ ![z 0, z 1 + (-lam) * z 0])
    (AnalyticAt.pi fun i ↦ by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).add
          (analyticAt_const.mul
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)))
    (by ext i; fin_cases i <;> simp)
  left_inv g := by
    obtain ⟨fg, hfg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt g
    simp only [TauCeti.analyticGerms.pullbackAlgHom_apply,
      TauCeti.analyticGerms.pullback_ofAnalyticAt]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun z : Fin 2 → ℂ ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1; ext i; fin_cases i <;> simp
  right_inv g := by
    obtain ⟨fg, hfg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt g
    simp only [TauCeti.analyticGerms.pullbackAlgHom_apply,
      TauCeti.analyticGerms.pullback_ofAnalyticAt]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun z : Fin 2 → ℂ ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1; ext i; fin_cases i <;> simp
  map_mul' x y := map_mul _ x y
  map_add' x y := map_add _ x y
  commutes' c := AlgHom.commutes _ c

/-- `planeShearEquiv lam` fixes `planeCoordGerm 0`. -/
@[simp]
theorem planeShearEquiv_planeCoordGerm_zero (lam : ℂ) :
    planeShearEquiv lam (planeCoordGerm 0) = planeCoordGerm 0 := by
  have happly : ∀ g, planeShearEquiv lam g = TauCeti.analyticGerms.pullbackAlgHom
      (fun z : Fin 2 → ℂ ↦ ![z 0, z 1 + lam * z 0])
      (AnalyticAt.pi fun i ↦ by
        fin_cases i
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).add
            (analyticAt_const.mul
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)))
      (by ext i; fin_cases i <;> simp) g := fun _ ↦ rfl
  rw [happly, planeCoordGerm_def, TauCeti.analyticGerms.coordGerm_def,
    TauCeti.analyticGerms.pullbackAlgHom_apply, TauCeti.analyticGerms.pullback_ofAnalyticAt]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun z : Fin 2 → ℂ ↦ ?_)
  simp

/-- `planeShearEquiv lam` maps `planeCoordGerm 1` to `planeCoordGerm 1 + λ • planeCoordGerm 0`. -/
@[simp]
theorem planeShearEquiv_planeCoordGerm_one (lam : ℂ) :
    planeShearEquiv lam (planeCoordGerm 1) =
      planeCoordGerm 1 + algebraMap ℂ (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)) lam *
        planeCoordGerm 0 := by
  have happly : ∀ g, planeShearEquiv lam g = TauCeti.analyticGerms.pullbackAlgHom
      (fun z : Fin 2 → ℂ ↦ ![z 0, z 1 + lam * z 0])
      (AnalyticAt.pi fun i ↦ by
        fin_cases i
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).add
            (analyticAt_const.mul
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)))
      (by ext i; fin_cases i <;> simp) g := fun _ ↦ rfl
  rw [happly, planeCoordGerm_def, planeCoordGerm_def,
    TauCeti.analyticGerms.coordGerm_def, TauCeti.analyticGerms.coordGerm_def,
    TauCeti.analyticGerms.pullbackAlgHom_apply, TauCeti.analyticGerms.pullback_ofAnalyticAt]
  apply Subtype.ext
  simp only [TauCeti.analyticGerms.coe_ofAnalyticAt, Subring.coe_add, Subring.coe_mul,
    TauCeti.analyticGerms.coe_algebraMap]
  refine Filter.Germ.coe_eq.2 (.of_forall fun z : Fin 2 → ℂ ↦ ?_)
  simp

/-- **Geometric tree realization** of a critical branch `γ : AnalyticBranch A`
(`IsCriticalBranch φ γ`) along a maximal branch `B : MaximalBranch T` in a graded discriminant
pencil tree `T : DiscriminantPencilTree` with respect to
`φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A`.

At every depth `i : ℕ`, `resP i : DivisorialPencilResolution A (resIdx i)` models the good
divisorial resolution of the `i`-th pencil `(stepDenom i, stepNumer i)` with exceptional component
`resComp i : resIdx i` representing `B.seq i`:
* `strictTransformMeets i` and `strictTransformSmooth i` record that `γ̃` meets `E_{α_i}` smoothly
  (`(E_{α_i}, γ̃) > 0` and `(E_β, γ̃) = 0` for `β ≠ α_i`);
* outside `.inftyLeaf`, the strict transforms of `stepDenom i` and
  `stepNumer i = (iteratedPencilSeq ... i).g` avoid `γ̃`, `stepDenom i` tracks the cumulative gcd
  order `e_{i-1}` (with `stepDenom 0 = φ(x)`), and `T.weight i (B.seq i)` aligns with the
  divisorial valuation ratio `v_{α_i}(g_i) / v_{α_i}(f_i)`;
* on `.inftyLeaf`, `γ̃` lies inside the strict transform of `stepNumer i`
  (`strictInterMult = ⊤`). -/
structure CriticalTreeRealization {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A]
    (T : DiscriminantPencilTree) (φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A)
    (γ : AnalyticBranch A) (B : MaximalBranch T) where
  /-- `γ` is a critical branch of `φ` (`k > 1`). -/
  isCritical : IsCriticalBranch φ γ
  /-- Initial pencil ordering `I_o(φ(x), γ) ≤ I_o(φ(y), γ)`. -/
  initial_interMult_le : γ.interMult (φ (planeCoordGerm 0)) ≤ γ.interMult (φ (planeCoordGerm 1))
  /-- Finite index type of exceptional components in the good resolution of the `i`-th pencil. -/
  resIdx : ℕ → Type*
  [fintypeResIdx : ∀ i : ℕ, Fintype (resIdx i)]
  [decidableEqResIdx : ∀ i : ℕ, DecidableEq (resIdx i)]
  /-- Divisorial pencil resolution at depth `i`. -/
  resP : ∀ i : ℕ, DivisorialPencilResolution A (resIdx i)
  /-- Exceptional component representing `B.seq i`. -/
  resComp : ∀ i : ℕ, resIdx i
  /-- The strict transform of `γ` meets `E_{α_i}` (`(E_{α_i}, γ̃) > 0`) at every step `i`. -/
  strictTransformMeets : ∀ i : ℕ, 0 < (resP i).excInterMult (resComp i) γ
  /-- Outside `.inftyLeaf`, `γ̃` meets `E_{α_i}` at a smooth point (`(E_β, γ̃) = 0` for
  `β ≠ α_i`). -/
  strictTransformSmooth : ∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
    ∀ β : resIdx i, β ≠ resComp i → (resP i).excInterMult β γ = 0
  /-- Denominator pencil element `f_i ∈ A` at step `i` (`f_0 = φ(x)`). -/
  stepDenom : ℕ → A
  /-- At `i = 0`, `stepDenom 0 = φ (planeCoordGerm 0)`. -/
  stepDenom_zero : stepDenom 0 = φ (planeCoordGerm 0)
  /-- At every active successor step `i + 1`, `stepDenom (i + 1)` carries the cumulative gcd
  multiplicity `e_i` along `γ`. -/
  natInterMult_stepDenom_succ : ∀ i : ℕ, T.boundaryType (i + 1) (B.seq (i + 1)) ≠ .inftyLeaf →
    γ.natInterMult (stepDenom (i + 1)) =
      pencilCumGcd γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) (i : ℤ)
  /-- Nonvanishing of `(iteratedPencilSeq ... i).g` when `B.seq i` is not `.inftyLeaf`. -/
  stepNumer_ne_zero : ∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
    (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).g ≠ 0
  /-- Strict transform of `stepDenom i` is disjoint from `γ̃` outside `.inftyLeaf`. -/
  strictDisjoint_denom : ∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
    (resP i).strictInterMult (stepDenom i) γ = 0
  /-- Strict transform of `(iteratedPencilSeq ... i).g` is disjoint from `γ̃` outside `.inftyLeaf`.
  -/
  strictDisjoint_numer : ∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
    (resP i).strictInterMult
      (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).g γ = 0
  /-- On `.inftyLeaf`, `γ̃` lies inside the strict transform of `(iteratedPencilSeq ... i).g`. -/
  strictContains_numer_of_inftyLeaf : ∀ i : ℕ, T.boundaryType i (B.seq i) = .inftyLeaf →
    (resP i).strictInterMult
      (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).g γ = ⊤
  /-- Positive divisorial valuation of `stepDenom i` along `resComp i` outside `.inftyLeaf`. -/
  divVal_denom_pos : ∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
    0 < (resP i).natDivVal (resComp i) (stepDenom i)
  /-- Divisorial valuation matching along `E_{α_i}` outside `.inftyLeaf`:
  `v_{α_i}(g_i) = q(B_i) · v_{α_i}(f_i)` in `WithTop ℚ`. -/
  divVal_weight_spec : ∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
    enatToWithTopRat
        ((resP i).divVal (resComp i)
          (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).g) =
      T.weight i (B.seq i) * enatToWithTopRat ((resP i).divVal (resComp i) (stepDenom i))

attribute [instance]
  CriticalTreeRealization.fintypeResIdx
  CriticalTreeRealization.decidableEqResIdx

namespace CriticalTreeRealization

section WithRealization

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A] {T : DiscriminantPencilTree}
  {φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A}
  {γ : AnalyticBranch A} {B : MaximalBranch T}

/-- The `i`-th iterated pencil numerator element `g_i` along `γ` for `(φ(x), φ(y))`. -/
@[expose]
noncomputable def stepNumer (_R : CriticalTreeRealization T φ γ B) (i : ℕ) : A :=
  (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).g

/-- Definitional unfolding of `stepNumer`. -/
theorem stepNumer_def (R : CriticalTreeRealization T φ γ B) (i : ℕ) :
    R.stepNumer i = (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).g := rfl

variable (R : CriticalTreeRealization T φ γ B)

/-- Nonvanishing of `R.stepDenom i` outside `.inftyLeaf`, deduced from `divVal_denom_pos`. -/
theorem stepDenom_ne_zero {i : ℕ} (hB : T.boundaryType i (B.seq i) ≠ .inftyLeaf) :
    R.stepDenom i ≠ 0 :=
  (R.resP i).ne_zero_of_natDivVal_pos (R.divVal_denom_pos i hB)

/-- For every non-`.inftyLeaf` step `i`, the tree weight `T.weight i (B.seq i)` equals the
divisorial valuation ratio `v_{α_i}(g_i) / v_{α_i}(f_i)`. -/
theorem weight_eq_divValRatio {i : ℕ} (hB : T.boundaryType i (B.seq i) ≠ .inftyLeaf) :
    T.weight i (B.seq i) =
      ((((R.resP i).natDivVal (R.resComp i) (R.stepNumer i) : ℚ) /
        ((R.resP i).natDivVal (R.resComp i) (R.stepDenom i) : ℚ)) : WithTop ℚ) := by
  have hspec := R.divVal_weight_spec i hB
  have hnum_ne : R.stepNumer i ≠ 0 := R.stepNumer_ne_zero i hB
  rw [← R.stepNumer_def i, ← (R.resP i).natCast_natDivVal (R.resComp i) hnum_ne,
    ← (R.resP i).natCast_natDivVal (R.resComp i) (R.stepDenom_ne_zero hB),
    enatToWithTopRat_natCast, enatToWithTopRat_natCast] at hspec
  have hwt_ne : T.weight i (B.seq i) ≠ ⊤ := T.weight_ne_top_of_ne_inftyLeaf hB
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hwt_ne
  rw [← hq, ← WithTop.coe_mul, WithTop.coe_eq_coe] at hspec
  have hd_ne : ((R.resP i).natDivVal (R.resComp i) (R.stepDenom i) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (R.divVal_denom_pos i hB).ne'
  rw [← hq, WithTop.coe_eq_coe]
  exact eq_div_of_mul_eq hd_ne hspec.symm

/-- Along a geometric tree realization, for any non-`.inftyLeaf` step `i`, the branch polar
ratio `I_z(g_i, γ) / I_z(f_i, γ)` equals the tree weight `T.weight i (B.seq i)`. -/
theorem polarRatio_eq_weight {i : ℕ} (hB : T.boundaryType i (B.seq i) ≠ .inftyLeaf) :
    (((γ.natInterMult (R.stepNumer i) : ℚ) /
      (γ.natInterMult (R.stepDenom i) : ℚ)) : WithTop ℚ) =
      T.weight i (B.seq i) := by
  have hdiv := (R.resP i).polarRatio_eq_divValRatio
    (R.stepNumer_ne_zero i hB) (R.stepDenom_ne_zero hB)
    (R.strictDisjoint_numer i hB) (R.strictDisjoint_denom i hB)
    (R.strictTransformSmooth i hB) (R.strictTransformMeets i) (R.divVal_denom_pos i hB)
  rw [← R.stepNumer_def i] at hdiv
  rw [R.weight_eq_divValRatio hB, hdiv]

private theorem interMult_stepNumer_lt_top (R : CriticalTreeRealization T φ γ B) {i : ℕ}
    (hB : T.boundaryType i (B.seq i) ≠ .inftyLeaf) :
    γ.interMult (R.stepNumer i) < ⊤ := by
  refine lt_top_iff_ne_top.mpr (γ.interMult_eq_top_iff.not.mpr ?_)
  rw [← (R.resP i).strictInterMult_eq_top_iff, R.stepNumer_def, R.strictDisjoint_numer i hB]
  exact WithTop.zero_ne_top

private theorem interMult_coordZero_pos :
    0 < γ.interMult (φ (planeCoordGerm 0)) := by
  have hloc : IsLocalHom φ.toRingHom := isLocalHom_of_localEval φ
  have hx_max : planeCoordGerm 0 ∈
      IsLocalRing.maximalIdeal (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)) := by
    rw [TauCeti.analyticGerms.mem_maximalIdeal_iff, planeCoordGerm_def,
      TauCeti.analyticGerms.eval_coordGerm]
  have hφ_max : φ (planeCoordGerm 0) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx_max ⊢
    intro hu
    exact hx_max (isUnit_of_map_unit φ.toRingHom _ hu)
  exact lt_of_lt_of_le zero_lt_one (γ.one_le_interMult_iff.mpr hφ_max)

/-- Along a geometric tree realization, the iterated pencil terminates at step `i` if and only if
`B.seq i` has boundary type `.inftyLeaf`, proved from `DivisorialPencilResolution` and
`IteratedPencil` termination invariants. -/
theorem infty_iff (R : CriticalTreeRealization T φ γ B) (i : ℕ) :
    (iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).ratio = .infty ↔
      T.boundaryType i (B.seq i) = .inftyLeaf := by
  set f₀ := φ (planeCoordGerm 0)
  set g₀ := φ (planeCoordGerm 1)
  by_cases hB0 : T.boundaryType 0 (B.seq 0) = .inftyLeaf
  · have hBi : T.boundaryType i (B.seq i) = .inftyLeaf := by
      have hpar := T.inftyLeaf_iteratedParent (Nat.zero_le i) (B.seq i)
      rw [B.iteratedParent_seq (Nat.zero_le i)] at hpar
      exact hpar hB0
    have hg0_top : γ.interMult g₀ = ⊤ := by
      have hs0 := R.strictContains_numer_of_inftyLeaf 0 hB0
      rw [iteratedPencilSeq_zero_g] at hs0
      exact top_le_iff.mp (hs0 ▸ (R.resP 0).strictInterMult_le_interMult g₀ γ)
    have hrat0 : (iteratedPencilSeq γ f₀ g₀ 0).ratio = .infty := by
      have hnot : ¬ (0 < γ.interMult f₀ ∧ γ.interMult f₀ ≤ γ.interMult g₀ ∧ γ.interMult g₀ < ⊤) :=
        fun ⟨_, _, hlt⟩ ↦ lt_irrefl ⊤ (hg0_top ▸ hlt)
      change (mkInitialPencilStep γ f₀ g₀).ratio = .infty
      exact congrArg IteratedPencilStep.ratio (dite_eq_right hnot)
    have hrati : (iteratedPencilSeq γ f₀ g₀ i).ratio = .infty := by
      cases i with
      | zero => exact hrat0
      | succ m =>
          have hst := iteratedPencilSeq_of_eq_infty γ f₀ g₀ hrat0 m
          rw [zero_add] at hst
          rw [hst]
    exact ⟨fun _ ↦ hBi, fun _ ↦ hrati⟩
  · have hf0_pos : 0 < γ.interMult f₀ := interMult_coordZero_pos
    have hg0_lt : γ.interMult g₀ < ⊤ := by
      have h0 := interMult_stepNumer_lt_top R hB0
      rwa [R.stepNumer_def, iteratedPencilSeq_zero_g] at h0
    constructor
    · intro hinf
      by_contra hBi
      have hmem := g_mem_branchPrime_of_ratio_eq_infty γ hf0_pos R.initial_interMult_le hg0_lt hinf
      have hlt : γ.interMult (R.stepNumer i) < ⊤ := interMult_stepNumer_lt_top R hBi
      rw [R.stepNumer_def, γ.interMult_eq_top_iff.mpr hmem] at hlt
      exact lt_irrefl ⊤ hlt
    · intro hBi
      cases i with
      | zero => exact False.elim (hB0 hBi)
      | succ m =>
          have htop : γ.interMult (iteratedPencilSeq γ f₀ g₀ m).next = ⊤ := by
            have hs := R.strictContains_numer_of_inftyLeaf (m + 1) hBi
            rw [← iteratedPencilSeq_succ_g]
            exact top_le_iff.mp (hs ▸ (R.resP (m + 1)).strictInterMult_le_interMult _ γ)
          by_contra hne
          have hinv := activePencilInv_of_ne_infty γ hf0_pos R.initial_interMult_le hg0_lt hne
            (m + 1) le_rfl
          have hg_lt := hinv.g_lt_top
          rw [iteratedPencilSeq_succ_g, htop] at hg_lt
          exact lt_irrefl ⊤ hg_lt

/-- Along a geometric tree realization, for any non-`.inftyLeaf` step `i`, the iterated pencil
slope `(iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).ratio.slope` equals
the tree weight `T.weight i (B.seq i)`. -/
theorem ratio_eq_weight (R : CriticalTreeRealization T φ γ B) {i : ℕ}
    (hB : T.boundaryType i (B.seq i) ≠ .inftyLeaf) :
    (((iteratedPencilSeq γ (φ (planeCoordGerm 0)) (φ (planeCoordGerm 1)) i).ratio.slope : ℚ) :
      WithTop ℚ) =
      T.weight i (B.seq i) := by
  set f₀ := φ (planeCoordGerm 0)
  set g₀ := φ (planeCoordGerm 1)
  have hB0 : T.boundaryType 0 (B.seq 0) ≠ .inftyLeaf := fun h0 ↦ by
    have hpar := T.inftyLeaf_iteratedParent (Nat.zero_le i) (B.seq i)
    rw [B.iteratedParent_seq (Nat.zero_le i)] at hpar
    exact hB (hpar h0)
  have hg0_lt : γ.interMult g₀ < ⊤ := by
    have h0 := interMult_stepNumer_lt_top R hB0
    rwa [R.stepNumer_def, iteratedPencilSeq_zero_g] at h0
  have hne_inf : (iteratedPencilSeq γ f₀ g₀ i).ratio ≠ .infty :=
    (R.infty_iff i).not.mpr hB
  have hinv := activePencilInv_of_ne_infty γ interMult_coordZero_pos R.initial_interMult_le
    hg0_lt hne_inf i le_rfl
  have hpeq := hinv.p_eq
  dsimp only at hpeq
  have he_pos : 0 < pencilCumGcd γ f₀ g₀ (i : ℤ) := pencilCumGcd_pos_of_active γ hinv
  have hdvd_val : pencilCumGcd γ f₀ g₀ (i : ℤ) ∣ pencilValueSeq γ f₀ g₀ (i : ℤ) :=
    pencilCumGcd_dvd_value γ f₀ g₀ i
  have hdvd_prev : pencilCumGcd γ f₀ g₀ (i : ℤ) ∣ pencilCumGcd γ f₀ g₀ ((i : ℤ) - 1) :=
    pencilCumGcd_dvd_prev γ f₀ g₀ i
  have hslope_eq : (iteratedPencilSeq γ f₀ g₀ i).ratio.slope =
      (γ.natInterMult (R.stepNumer i) : ℚ) / (γ.natInterMult (R.stepDenom i) : ℚ) := by
    rw [hpeq, PencilRatio.slope_rat]
    have hnumer : pencilValueSeq γ f₀ g₀ (i : ℤ) = γ.natInterMult (R.stepNumer i) := by
      rw [pencilValueSeq_def, pencilElem_ofNat, R.stepNumer_def]
    have hdenom : pencilCumGcd γ f₀ g₀ ((i : ℤ) - 1) = γ.natInterMult (R.stepDenom i) := by
      cases i with
      | zero =>
          rw [R.stepDenom_zero, Nat.cast_zero, zero_sub, pencilCumGcd_neg_one,
            pencilValueSeq_neg_one]
      | succ n =>
          rw [Nat.cast_succ, add_sub_cancel_right, R.natInterMult_stepDenom_succ n hB]
    have he_q : (pencilCumGcd γ f₀ g₀ (i : ℤ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    have hneg1_pos : 0 < pencilValueSeq γ f₀ g₀ (-1) :=
      natInterMult_pos_of_pos γ interMult_coordZero_pos
        (lt_of_le_of_lt R.initial_interMult_le hg0_lt)
    have hprev_pos : 0 < pencilCumGcd γ f₀ g₀ ((i : ℤ) - 1) :=
      Nat.pos_of_dvd_of_pos (pencilCumGcd_dvd_neg_one γ f₀ g₀ i) hneg1_pos
    have hjmp_pos : 0 < pencilJumpRatio γ f₀ g₀ i :=
      pencilJumpRatio_pos_of_active γ hinv
    have hdiv1 :
        ((pencilValueSeq γ f₀ g₀ (i : ℤ) / pencilCumGcd γ f₀ g₀ (i : ℤ) : ℕ) : ℚ) =
          (pencilValueSeq γ f₀ g₀ (i : ℤ) : ℚ) / (pencilCumGcd γ f₀ g₀ (i : ℤ) : ℚ) :=
      Nat.cast_div hdvd_val he_q
    have hdiv2 : ((pencilJumpRatio γ f₀ g₀ i : ℕ) : ℚ) =
        (pencilCumGcd γ f₀ g₀ ((i : ℤ) - 1) : ℚ) / (pencilCumGcd γ f₀ g₀ (i : ℤ) : ℚ) := by
      rw [pencilJumpRatio_def]
      exact Nat.cast_div hdvd_prev he_q
    rw [hdiv1, hdiv2, ← hnumer, ← hdenom]
    have hprev_q : (pencilCumGcd γ f₀ g₀ ((i : ℤ) - 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hprev_pos.ne'
    field_simp
  rw [hslope_eq, R.polarRatio_eq_weight hB]

/-- Using `R.isCritical`, exhibits a non-contracted image branch `δ` on `(ℂ², 0)` with direct image
ramification degree `k > 1` whose iterated pencil ratios match the tree weights and termination of
`R`. -/
theorem exists_imageBranch_pullback_ratio (R : CriticalTreeRealization T φ γ B) :
    ∃ (δ : AnalyticBranch (TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)))
      (himg : δ.branchPrime = γ.branchPrime.comap φ.toRingHom),
      1 < branchDirectImageDegree φ γ δ himg ∧
        (∀ i : ℕ, T.boundaryType i (B.seq i) ≠ .inftyLeaf →
          (((iteratedPencilSeq δ (planeCoordGerm 0) (planeCoordGerm 1) i).ratio.slope : ℚ) :
            WithTop ℚ) = T.weight i (B.seq i)) ∧
        (∀ i : ℕ, (iteratedPencilSeq δ (planeCoordGerm 0) (planeCoordGerm 1) i).ratio = .infty ↔
          T.boundaryType i (B.seq i) = .inftyLeaf) := by
  obtain ⟨δ, himg⟩ := R.isCritical.1
  have hdeg := R.isCritical.2 δ himg
  have hpb := iteratedPencilSeq_pullback φ γ δ himg (planeCoordGerm 0) (planeCoordGerm 1)
  refine ⟨δ, himg, hdeg, fun i hB ↦ ?_, fun i ↦ ?_⟩
  · rw [← hpb.2.2.1 i, R.ratio_eq_weight hB]
  · rw [← hpb.2.2.1 i, R.infty_iff i]

end WithRealization

end CriticalTreeRealization

end CriticalBranchRealization

end NodalDicriticalTree

section PencilDiscriminantDecomposition

/-- **Discriminant decomposition** for a pencil `φ = (f, g)` on a normal complex local domain
`(A, 𝔪_A)` relative to a graded boundary tree `T`:
1. The critical locus `𝒞(φ)` (`critBranches`, each satisfying `IsCriticalBranch φ γ`) decomposes as
   a disjoint union `𝒞(φ) = ⨆_{B ∈ ℬ⁰} 𝒥_B` indexed by active finite-weight boundary nodes
   `B ∈ ℬ⁰`.
2. Along each packet `𝒥_B`, every critical branch `γ` has polar intersection ratio matching
   `T.weight` at `B`.
3. Under a pencil shear `g₁ = g + λ f` realized by `φ.comp (planeShearEquiv λ).toAlgHom`, the
   special-fibre curves `ξ_B` align with `g₁` up to units in `A`, and `𝒞(φ₁) = 𝒞(φ)`. -/
structure HasPencilDiscriminantDecomposition {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℂ A] [IsComplexResidueLocal A] (T : DiscriminantPencilTree) (f g : A) where
  /-- Finite index type `ℬ⁰` of active nodal/dicritical boundary zones. -/
  BoundaryIdx : Type*
  [fintypeBoundaryIdx : Fintype BoundaryIdx]
  [decidableEqBoundaryIdx : DecidableEq BoundaryIdx]
  /-- Tree depth of each active boundary zone `B ∈ ℬ⁰`. -/
  boundaryLevel : BoundaryIdx → ℕ
  /-- Node in `T.level (boundaryLevel B)` representing `B ∈ ℬ⁰`. -/
  boundaryNode : ∀ b : BoundaryIdx, T.level (boundaryLevel b)
  /-- Active boundary zones have finite polar weight (not `.inftyLeaf`). -/
  boundaryNode_ne_inftyLeaf : ∀ b : BoundaryIdx,
    T.boundaryType (boundaryLevel b) (boundaryNode b) ≠ .inftyLeaf
  /-- Irreducible analytic branches of the critical locus `𝒞(φ)`. -/
  critBranches : Finset (AnalyticBranch A)
  /-- Critical branch packet `𝒥_B` attached to each active boundary zone `B ∈ ℬ⁰`. -/
  packet : BoundaryIdx → Finset (AnalyticBranch A)
  /-- Pairwise disjointness of the packets `𝒥_B` across `B ∈ ℬ⁰`. -/
  packet_pairwiseDisjoint : (Set.univ : Set BoundaryIdx).PairwiseDisjoint packet
  /-- Partition membership `γ ∈ 𝒞(φ) ↔ ∃ B ∈ ℬ⁰, γ ∈ 𝒥_B`. -/
  mem_critBranches_iff : ∀ γ : AnalyticBranch A, γ ∈ critBranches ↔ ∃ b : BoundaryIdx, γ ∈ packet b
  /-- Polar-ratio alignment: for `γ ∈ 𝒥_B`, `I_o(f, γ) = q_B · I_o(g, γ)` in `WithTop ℚ`. -/
  packet_polarRatio : ∀ (b : BoundaryIdx) (γ : AnalyticBranch A),
    γ ∈ packet b →
      enatToWithTopRat (γ.interMult f) =
        T.weight (boundaryLevel b) (boundaryNode b) * enatToWithTopRat (γ.interMult g)
  /-- Pencil shear parameter `λ ∈ ℂ` defining `g₁ = g + λ f`. -/
  pencilShear : ℂ
  /-- Special-fibre curve `ξ_B ∈ A` associated to each boundary zone `B ∈ ℬ⁰`. -/
  specialFiberCurve : BoundaryIdx → A
  /-- Unit multiplier `u_B ∈ Aˣ` witnessing principal ideal equality `(ξ_B) = (g + λ f)`. -/
  specialFiberUnit : BoundaryIdx → Aˣ
  /-- Special-fibre alignment `ξ_B = (g + λ f) · u_B` on each boundary zone `B ∈ ℬ⁰`. -/
  specialFiberCurve_eq : ∀ b : BoundaryIdx,
    specialFiberCurve b = (g + algebraMap ℂ A pencilShear * f) * (specialFiberUnit b : A)
  /-- Plane projection `ℂ{x, y} →ₐ[ℂ] A` realizing the pencil `(f, g)`. -/
  φ : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A
  /-- Compatibility of `φ` with `f = φ(x)`. -/
  φ_coord_zero : φ (planeCoordGerm 0) = f
  /-- Compatibility of `φ` with `g = φ(y)`. -/
  φ_coord_one : φ (planeCoordGerm 1) = g
  /-- Every branch in `critBranches` is a critical branch of `φ` (`k > 1`). -/
  critBranches_isCritical : ∀ γ ∈ critBranches, IsCriticalBranch φ γ

attribute [instance]
  HasPencilDiscriminantDecomposition.fintypeBoundaryIdx
  HasPencilDiscriminantDecomposition.decidableEqBoundaryIdx

namespace HasPencilDiscriminantDecomposition

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
  [IsComplexResidueLocal A] {T : DiscriminantPencilTree} {f g : A}
  (D : HasPencilDiscriminantDecomposition T f g)

/-- Modified special-fibre generator `g₁ = g + λ f ∈ A`. -/
@[expose]
def specialFiberGen : A := g + algebraMap ℂ A D.pencilShear * f

/-- Definitional unfolding of `specialFiberGen`. -/
theorem specialFiberGen_def :
    D.specialFiberGen = g + algebraMap ℂ A D.pencilShear * f := rfl

/-- Sheared plane projection `φ₁ = φ ∘ σ_λ : ℂ{x, y} →ₐ[ℂ] A` realizing `(f, g + λ f)`. -/
@[expose]
noncomputable def shearedHom : TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A :=
  D.φ.comp (planeShearEquiv D.pencilShear).toAlgHom

/-- Compatibility of `D.shearedHom` with `f = φ₁(x)`. -/
theorem shearedHom_coord_zero : D.shearedHom (planeCoordGerm 0) = f := by
  rw [shearedHom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    planeShearEquiv_planeCoordGerm_zero, D.φ_coord_zero]

/-- Compatibility of `D.shearedHom` with `g₁ = φ₁(y) = g + λ f`. -/
theorem shearedHom_coord_one : D.shearedHom (planeCoordGerm 1) = D.specialFiberGen := by
  rw [shearedHom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    planeShearEquiv_planeCoordGerm_one, map_add, map_mul, AlgHom.commutes,
    D.φ_coord_zero, D.φ_coord_one, specialFiberGen_def]

/-- Critical-branch invariance under pencil shear:
`IsCriticalBranch D.shearedHom γ ↔ IsCriticalBranch D.φ γ`. -/
theorem isCriticalBranch_shearedHom_iff (γ : AnalyticBranch A) :
    IsCriticalBranch D.shearedHom γ ↔ IsCriticalBranch D.φ γ :=
  isCriticalBranch_comp_algEquiv_iff D.φ (planeShearEquiv D.pencilShear) γ

/-- Every branch in `D.critBranches` remains a critical branch for the sheared pencil
`D.shearedHom`. -/
theorem critBranches_isCritical_shearedHom :
    ∀ γ ∈ D.critBranches, IsCriticalBranch D.shearedHom γ :=
  fun γ hγ ↦ (D.isCriticalBranch_shearedHom_iff γ).mpr (D.critBranches_isCritical γ hγ)

/-- Critical-locus set invariance under the pencil shear: `𝒞(φ₁) = 𝒞(φ)`. -/
theorem criticalLocus_shearedHom_eq :
    {γ : AnalyticBranch A | IsCriticalBranch D.shearedHom γ} =
      {γ : AnalyticBranch A | IsCriticalBranch D.φ γ} :=
  Set.ext fun γ ↦ D.isCriticalBranch_shearedHom_iff γ

/-- `Finset.biUnion` form of the critical-locus decomposition `𝒞(φ) = ⨆_{B ∈ ℬ⁰} 𝒥_B`. -/
theorem critBranches_eq_biUnion [DecidableEq (AnalyticBranch A)] :
    D.critBranches = Finset.univ.biUnion D.packet := by
  ext γ; simp [D.mem_critBranches_iff]

/-- Cardinality of `𝒞(φ)` equals the sum of packet cardinalities `∑_{B ∈ ℬ⁰} |𝒥_B|`. -/
theorem card_critBranches_eq_sum_card_packet :
    D.critBranches.card = ∑ b : D.BoundaryIdx, (D.packet b).card := by
  classical
  rw [D.critBranches_eq_biUnion]
  exact Finset.card_biUnion fun a _ b _ hab ↦ D.packet_pairwiseDisjoint trivial trivial hab

/-- Every special-fibre curve `ξ_B` has the same intersection multiplicity as `g₁ = g + λ f` along
every analytic branch `γ`. -/
theorem interMult_specialFiberCurve_eq (b : D.BoundaryIdx) (γ : AnalyticBranch A) :
    γ.interMult (D.specialFiberCurve b) = γ.interMult D.specialFiberGen := by
  rw [D.specialFiberCurve_eq b, ← D.specialFiberGen_def, γ.interMult_mul,
    γ.interMult_eq_zero_iff.mpr (D.specialFiberUnit b).isUnit, add_zero]

/-- When `I_o(g, γ) < I_o(f, γ)` (i.e. `q_B > 1`) and `λ ≠ 0`, the sheared special fibre
`g₁ = g + λ f` preserves the intersection multiplicity `I_o(g₁, γ) = I_o(g, γ)`. -/
theorem interMult_specialFiberGen_eq_of_lt {γ : AnalyticBranch A}
    (hlt : γ.interMult g < γ.interMult f) (hlam : D.pencilShear ≠ 0) :
    γ.interMult D.specialFiberGen = γ.interMult g := by
  rw [D.specialFiberGen_def]
  have hterm : γ.interMult (algebraMap ℂ A D.pencilShear * f) = γ.interMult f := by
    rw [γ.interMult_mul, γ.interMult_C, ite_eq_right hlam, zero_add]
  have hne : γ.interMult g ≠ γ.interMult (algebraMap ℂ A D.pencilShear * f) := by
    rw [hterm]; exact ne_of_lt hlt
  rw [γ.interMult_add_of_ne hne, hterm, min_eq_left hlt.le]

/-- Reduced critical-locus divisor `∑_{γ ∈ 𝒞(φ)} [γ] ∈ WeilDivisor (AnalyticBranch A)`. -/
@[expose]
noncomputable def reducedCritDivisor :
    TauCeti.AlgebraicGeometry.WeilDivisor (AnalyticBranch A) :=
  ∑ γ ∈ D.critBranches, TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint γ

/-- Intersection multiplicity of `h ∈ A` with the reduced critical-locus divisor decomposes as the
sum over active boundary zones `B ∈ ℬ⁰` of the packet intersection sums. -/
theorem divisorInterMult_reducedCritDivisor_eq_sum (h : A) :
    divisorInterMult h D.reducedCritDivisor =
      ∑ b : D.BoundaryIdx, ∑ γ ∈ D.packet b, (γ.natInterMult h : ℤ) := by
  classical
  rw [HasPencilDiscriminantDecomposition.reducedCritDivisor, map_sum, D.critBranches_eq_biUnion,
    Finset.sum_biUnion fun a _ b _ hab ↦ D.packet_pairwiseDisjoint trivial trivial hab]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun γ _ ↦ divisorInterMult_ofPoint h γ

end HasPencilDiscriminantDecomposition

end PencilDiscriminantDecomposition

end PaperLib.AlgebraicGeometry
