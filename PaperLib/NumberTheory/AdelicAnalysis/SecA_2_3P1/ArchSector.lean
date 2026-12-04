module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.Regulator
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.ArchFundamentalDomain

import all PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.ArchFundamentalDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Archimedean Angular Sectors and the Fundamental Domain of Units

For a number field `K` and a chosen archimedean place `v₀ : InfinitePlace K`, the finite cyclic
torsion subgroup `NumberField.Units.torsion K` of order `w := NumberField.Units.torsionOrder K`
embeds via `v₀.embedding` onto the group of `w`-th roots of unity in `ℂˣ`. Restricting the complex
argument at `v₀` to the half-open angular sector `[0, 2π / w)` defines the measurable sector
`archSectorSet v₀ ⊆ (InfiniteAdeleRing K)ˣ`, which slices the diagonal action of
`NumberField.Units.torsion K` with unique representatives:
* when `v₀` is real, `w = 2` and `archSectorSet v₀` selects the positive real half-line at `v₀`;
* when `v₀` is complex, `archSectorSet v₀` selects elements whose `v₀`-coordinate has polar angle
  in `[0, 2π / w)`.

Intersecting the pullback of the logarithmic fundamental parallelotope `logParallelotopeOf b`
along `logMapNormOneFun K` with `archSectorSet v₀` produces the archimedean fundamental domain
`archFundamentalDomainOf b v₀ ⊆ infiniteNormOne K` (and its canonical specialization
`archFundamentalDomain K v₀` for `NumberField.Units.basisModTorsion K`). We establish that this
domain is relatively compact, has nonempty interior, is Borel measurable, tiles `infiniteNormOne K`
disjointly under left translation by global units `unitToInfiniteNormOne K`, and is a
measure-theoretic fundamental domain for `(unitToInfiniteNormOne K).range`.

## Main definitions

* `NumberField.AdelicAnalysis.archSectorSet`: angular sector at an infinite place `v₀` selecting
  `Complex.arg (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)) ∈ [0, 2π / w)`.
* `NumberField.AdelicAnalysis.archSectorOpen`: open interior sector inside `archSectorSet v₀`,
  taking the positive half-line at real places and the open angle interval `(0, 2π / w)` at
  complex places.
* `NumberField.AdelicAnalysis.archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.archFundamentalDomain`: archimedean fundamental domain in
  `infiniteNormOne K` associated to a `ℤ`-basis of `(𝓞 K)ˣ ⧸ torsion K` and a place `v₀`.

## Main results

* `NumberField.AdelicAnalysis.two_dvd_torsionOrder`,
  `NumberField.AdelicAnalysis.two_le_torsionOrder`,
  `NumberField.AdelicAnalysis.two_pi_div_torsionOrder_pos`,
  `NumberField.AdelicAnalysis.two_pi_div_torsionOrder_le_pi`,
  `NumberField.AdelicAnalysis.torsion_eq_one_or_neg_one_of_isReal`,
  `NumberField.AdelicAnalysis.torsionOrder_eq_two_of_isReal`,
  `NumberField.AdelicAnalysis.mem_torsion_iff_exists_pow_eq_one`,
  `NumberField.AdelicAnalysis.extensionEmbedding_unitToInfiniteAdele`,
  `NumberField.AdelicAnalysis.exists_torsion_extensionEmbedding_eq_exp`:
  order, real-place classification, and complex-embedding surjectivity of `torsion K` onto the
  `w`-th roots of unity.
* `NumberField.AdelicAnalysis.mem_archSectorSet_of_isReal`,
  `NumberField.AdelicAnalysis.mem_archSectorSet_of_isComplex`,
  `NumberField.AdelicAnalysis.isOpen_archSectorOpen`,
  `NumberField.AdelicAnalysis.archSectorOpen_subset_archSectorSet`,
  `NumberField.AdelicAnalysis.measurableSet_archSectorSet`,
  `NumberField.AdelicAnalysis.existsUnique_torsion_mul_mem_archSectorSet`:
  real/complex descriptions, openness, measurability, and unique torsion slicing of
  `archSectorSet v₀`.
* `NumberField.AdelicAnalysis.infiniteNormOne_eq_normOne`,
  `NumberField.AdelicAnalysis.mem_archFundamentalDomain_iff_infiniteIdele`,
  `NumberField.AdelicAnalysis.coe_image_archFundamentalDomain_eq`,
  `NumberField.AdelicAnalysis.archFundamentalDomain_eq_archFundamentalDomainOf`:
  subgroup equality and equivalence between the forwarded `archFundamentalDomain` and
  `archFundamentalDomainOf (NumberField.Units.basisModTorsion K)`.
* `NumberField.AdelicAnalysis.isCompact_closure_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.isCompact_closure_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.nonempty_interior_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.nonempty_interior_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.existsUnique_unit_mul_mem_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.existsUnique_unit_mul_mem_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.units_mul_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.units_mul_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.iUnion_unit_mul_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.iUnion_unit_mul_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.disjoint_unit_mul_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.disjoint_unit_mul_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.pairwise_disjoint_unit_mul_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.pairwise_disjoint_unit_mul_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.measurableSet_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.measurableSet_archFundamentalDomain`,
  `NumberField.AdelicAnalysis.isFundamentalDomain_archFundamentalDomainOf`,
  `NumberField.AdelicAnalysis.isFundamentalDomain_archFundamentalDomain`:
  relative compactness, nonempty interior, disjoint covering, measurability, and fundamental-domain
  property of the archimedean fundamental domain.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion Set Topology

namespace NumberField.AdelicAnalysis

section TorsionHelpers

variable {K : Type*} [Field K]

/-- A global unit lies in the torsion subgroup if and only if some positive integer power of it
equals `1` in `K`. -/
theorem mem_torsion_iff_exists_pow_eq_one {u : (𝓞 K)ˣ} :
    u ∈ NumberField.Units.torsion K ↔ ∃ n : ℕ, 0 < n ∧ (u : K) ^ n = 1 := by
  rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [← NumberField.Units.coe_pow, ← NumberField.Units.coe_one,
    (NumberField.Units.coe_injective K).eq_iff]

/-- The extension embedding at `v` of a diagonally embedded global unit `u` agrees with
`v.embedding (u : K)`. -/
theorem extensionEmbedding_unitToInfiniteAdele (v : InfinitePlace K) (u : (𝓞 K)ˣ) :
    extensionEmbedding v (infinitePlaceUnit v (unitToInfiniteAdele K u)) = v.embedding (u : K) := by
  rw [coe_infinitePlaceUnit_unitToInfiniteAdele, AbsoluteValue.Completion.algebraMap_def,
    extensionEmbedding_coe, WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
    WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]

variable [NumberField K]

variable (K) in
/-- The number of roots of unity in a number field is even. -/
theorem two_dvd_torsionOrder : 2 ∣ NumberField.Units.torsionOrder K :=
  even_iff_two_dvd.mp (NumberField.Units.even_torsionOrder K)

variable (K) in
/-- Every number field contains at least two roots of unity (`±1`). -/
theorem two_le_torsionOrder : 2 ≤ NumberField.Units.torsionOrder K :=
  Nat.le_of_dvd (NumberField.Units.torsionOrder_pos K) (two_dvd_torsionOrder K)

variable (K) in
/-- The fundamental sector angle `2π / w` is strictly positive. -/
theorem two_pi_div_torsionOrder_pos :
    0 < 2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ) :=
  div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K))

variable (K) in
/-- The fundamental sector angle `2π / w` is at most `π`. -/
theorem two_pi_div_torsionOrder_le_pi :
    2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ) ≤ Real.pi := by
  have h2 : (2 : ℝ) ≤ (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast two_le_torsionOrder K
  have hw : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) := by linarith
  rw [div_le_iff₀ hw]
  nlinarith [Real.pi_pos]

/-- In a number field with a real infinite place, every torsion unit is `1` or `-1`. -/
theorem torsion_eq_one_or_neg_one_of_isReal {v : InfinitePlace K} (hv : v.IsReal)
    (ζ : NumberField.Units.torsion K) : (ζ : (𝓞 K)ˣ) = 1 ∨ (ζ : (𝓞 K)ˣ) = -1 :=
  TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal hv ζ

/-- In a number field with a real infinite place, the torsion order equals `2`. -/
theorem torsionOrder_eq_two_of_isReal {v : InfinitePlace K} (hv : v.IsReal) :
    NumberField.Units.torsionOrder K = 2 :=
  TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal hv

/-- Every `w`-th root of unity `exp (2π i k / w)` in `ℂ` arises as the image of a torsion unit of
`K` under the extension embedding at `v`. -/
theorem exists_torsion_extensionEmbedding_eq_exp (v : InfinitePlace K) (k : ℤ) :
    ∃ ζ : NumberField.Units.torsion K,
      extensionEmbedding v (infinitePlaceUnit v (unitToInfiniteAdele K ζ.1)) =
        Complex.exp (2 * Real.pi * k / (NumberField.Units.torsionOrder K : ℝ) * Complex.I) := by
  set w : ℕ := NumberField.Units.torsionOrder K
  set z : ℂ := Complex.exp (2 * Real.pi * k / (w : ℝ) * Complex.I)
  let zu : ℂˣ := Units.mk0 z (Complex.exp_ne_zero _)
  have hw0 : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero K)
  have hzu : zu ∈ rootsOfUnity w ℂ := by
    rw [_root_.mem_rootsOfUnity]
    ext
    change z ^ w = 1
    rw [← Complex.exp_nat_mul]
    have harg : (w : ℂ) * (2 * ↑Real.pi * ↑k / ↑(w : ℝ) * Complex.I) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      field_simp [hw0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [← NumberField.Units.map_complexEmbedding_torsion K v.embedding] at hzu
  rcases Subgroup.mem_map.mp hzu with ⟨ζ, hζ, hζz⟩
  refine ⟨⟨ζ, hζ⟩, ?_⟩
  rw [extensionEmbedding_unitToInfiniteAdele]
  have hval := congrArg Units.val hζz
  simpa [NumberField.Units.complexEmbedding_apply, zu] using hval

end TorsionHelpers

section ArchSector

variable {K : Type*} [Field K]

/-- The angular sector at an infinite place `v₀` consisting of infinite ideles whose
`v₀`-component has complex argument in `[0, 2π / w)`. -/
def archSectorSet (v₀ : InfinitePlace K) : Set (InfiniteAdeleRing K)ˣ :=
  {g | Complex.arg (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)) ∈
    Set.Ico 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ))}

@[simp]
theorem mem_archSectorSet_iff {v₀ : InfinitePlace K} {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ archSectorSet v₀ ↔
      Complex.arg (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)) ∈
        Set.Ico 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ)) :=
  Iff.rfl

/-- Open interior sector inside `archSectorSet v₀`: the positive real half-line when `v₀` is real,
and the open angular sector `(0, 2π / w)` when `v₀` is complex. -/
def archSectorOpen (v₀ : InfinitePlace K) : Set (InfiniteAdeleRing K)ˣ :=
  let := Classical.dec v₀.IsReal
  if hv : v₀.IsReal then
    {g | 0 < extensionEmbeddingOfIsReal hv (infinitePlaceUnit v₀ g)}
  else
    {g | Complex.arg (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)) ∈
      Set.Ioo 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ))}

/-- At a real infinite place `v₀`, `archSectorOpen v₀` is the set of infinite ideles with positive
real coordinate at `v₀`. -/
theorem mem_archSectorOpen_of_isReal {v₀ : InfinitePlace K} (hv₀ : v₀.IsReal)
    {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ archSectorOpen v₀ ↔ 0 < extensionEmbeddingOfIsReal hv₀ (infinitePlaceUnit v₀ g) := by
  let := Classical.dec v₀.IsReal
  change g ∈ (if hv : v₀.IsReal then _ else _) ↔ _
  simp [hv₀]

/-- At a complex infinite place `v₀`, `archSectorOpen v₀` is the open angular sector
`(0, 2π / w)`. -/
theorem mem_archSectorOpen_of_isComplex {v₀ : InfinitePlace K} (hv₀ : v₀.IsComplex)
    {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ archSectorOpen v₀ ↔
      Complex.arg (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)) ∈
        Set.Ioo 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ)) := by
  let := Classical.dec v₀.IsReal
  have hnot : ¬ v₀.IsReal := not_isReal_iff_isComplex.mpr hv₀
  change g ∈ (if hv : v₀.IsReal then _ else _) ↔ _
  simp [hnot]

/-- The angular sector `archSectorSet v₀` is Borel measurable in `(InfiniteAdeleRing K)ˣ`. -/
theorem measurableSet_archSectorSet [MeasurableSpace (InfiniteAdeleRing K)ˣ]
    [OpensMeasurableSpace (InfiniteAdeleRing K)ˣ] (v₀ : InfinitePlace K) :
    MeasurableSet (archSectorSet v₀) := by
  have hcont : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
      extensionEmbedding v₀ (infinitePlaceUnit v₀ g) :=
    ((isometry_extensionEmbedding v₀).continuous.comp Units.continuous_val).comp
      (continuous_infinitePlaceUnit v₀)
  exact measurableSet_Ico.preimage (Complex.measurable_arg.comp hcont.measurable)

private lemma arg_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hθ]

variable [NumberField K]

/-- The identity infinite idele belongs to `archSectorSet v₀`. -/
theorem one_mem_archSectorSet (v₀ : InfinitePlace K) :
    (1 : (InfiniteAdeleRing K)ˣ) ∈ archSectorSet v₀ := by
  rw [mem_archSectorSet_iff, map_one, Units.val_one, map_one, Complex.arg_one]
  exact ⟨le_rfl, two_pi_div_torsionOrder_pos K⟩

/-- At a real infinite place `v₀`, membership in `archSectorSet v₀` is equivalent to positivity
under the real extension embedding. -/
theorem mem_archSectorSet_of_isReal {v₀ : InfinitePlace K} (hv₀ : v₀.IsReal)
    {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ archSectorSet v₀ ↔
      0 < extensionEmbeddingOfIsReal hv₀ (infinitePlaceUnit v₀ g) := by
  rw [mem_archSectorSet_iff, torsionOrder_eq_two_of_isReal hv₀,
    ← extensionEmbeddingOfIsReal_apply hv₀]
  have hangle : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by norm_num
  rw [hangle]
  set x : ℝ := extensionEmbeddingOfIsReal hv₀ (infinitePlaceUnit v₀ g)
  have hx0 : x ≠ 0 := by
    intro hx
    exact infinitePlaceUnit_ne_zero v₀ g
      ((extensionEmbeddingOfIsReal hv₀).injective (by rw [map_zero]; exact hx))
  constructor
  · intro hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · exfalso
      rw [Complex.arg_ofReal_of_neg hneg] at hx
      exact lt_irrefl Real.pi hx.2
    · exact hpos
  · intro hpos
    rw [Complex.arg_ofReal_of_nonneg hpos.le]
    exact ⟨le_rfl, Real.pi_pos⟩

/-- At a complex infinite place `v₀`, membership in `archSectorSet v₀` is equivalent to polar
factorization `r * exp (θ * I)` with `r > 0` and `θ ∈ [0, 2π / w)`. -/
theorem mem_archSectorSet_of_isComplex {v₀ : InfinitePlace K} (hv₀ : v₀.IsComplex)
    {g : (InfiniteAdeleRing K)ˣ} :
    g ∈ archSectorSet v₀ ↔
      ∃ r : ℝ, 0 < r ∧
        ∃ θ ∈ Set.Ico 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ)),
          extensionEmbedding v₀ (infinitePlaceUnit v₀ g) =
            (r : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [mem_archSectorSet_iff]
  set u : ℂˣ := (mixedUnitsEquiv K g).2 ⟨v₀, hv₀⟩
  have hu : extensionEmbedding v₀ (infinitePlaceUnit v₀ g) = (u : ℂ) :=
    (mixedUnitsEquiv_apply_snd g ⟨v₀, hv₀⟩).symm
  rw [hu]
  constructor
  · intro harg
    refine ⟨‖(u : ℂ)‖, norm_pos_iff.mpr u.ne_zero, Complex.arg (u : ℂ), harg, ?_⟩
    exact (Complex.norm_mul_exp_arg_mul_I (u : ℂ)).symm
  · rintro ⟨r, hr, θ, hθ, heq⟩
    have hθIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le.trans (two_pi_div_torsionOrder_le_pi K)⟩
    rw [heq, arg_ofReal_mul_exp_mul_I hr hθIoc]
    exact hθ

/-- The open interior sector `archSectorOpen v₀` is open in `(InfiniteAdeleRing K)ˣ`. -/
theorem isOpen_archSectorOpen (v₀ : InfinitePlace K) : IsOpen (archSectorOpen v₀) := by
  by_cases hv : v₀.IsReal
  · have hset : archSectorOpen v₀ =
        {g : (InfiniteAdeleRing K)ˣ |
          0 < extensionEmbeddingOfIsReal hv (infinitePlaceUnit v₀ g)} :=
      Set.ext fun _ ↦ mem_archSectorOpen_of_isReal hv
    rw [hset]
    have hcont : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
        extensionEmbeddingOfIsReal hv (infinitePlaceUnit v₀ g) :=
      ((isometry_extensionEmbeddingOfIsReal hv).continuous.comp Units.continuous_val).comp
        (continuous_infinitePlaceUnit v₀)
    exact isOpen_lt continuous_const hcont
  · have hvc : v₀.IsComplex := not_isReal_iff_isComplex.mp hv
    have hset : archSectorOpen v₀ =
        (fun g : (InfiniteAdeleRing K)ˣ ↦ extensionEmbedding v₀ (infinitePlaceUnit v₀ g)) ⁻¹'
          (Complex.arg ⁻¹' Set.Ioo 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ))) :=
      Set.ext fun _ ↦ mem_archSectorOpen_of_isComplex hvc
    rw [hset]
    have hopen : IsOpen
        (Complex.arg ⁻¹' Set.Ioo 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ))) := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have harg_ne_pi : Complex.arg z ≠ Real.pi :=
        (lt_of_lt_of_le hz.2 (two_pi_div_torsionOrder_le_pi K)).ne
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [Set.mem_preimage, h0, Complex.arg_zero] at hz
        exact lt_irrefl 0 hz.1
      have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr ⟨harg_ne_pi, hz_ne⟩
      exact (Complex.continuousAt_arg hslit).preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)
    have hcont : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
        extensionEmbedding v₀ (infinitePlaceUnit v₀ g) :=
      ((isometry_extensionEmbedding v₀).continuous.comp Units.continuous_val).comp
        (continuous_infinitePlaceUnit v₀)
    exact hopen.preimage hcont

/-- The open interior sector `archSectorOpen v₀` is contained in `archSectorSet v₀`. -/
theorem archSectorOpen_subset_archSectorSet (v₀ : InfinitePlace K) :
    archSectorOpen v₀ ⊆ archSectorSet v₀ := by
  intro g hg
  by_cases hv : v₀.IsReal
  · exact (mem_archSectorSet_of_isReal hv).mpr ((mem_archSectorOpen_of_isReal hv).mp hg)
  · have hvc : v₀.IsComplex := not_isReal_iff_isComplex.mp hv
    exact Set.Ioo_subset_Ico_self ((mem_archSectorOpen_of_isComplex hvc).mp hg)

private lemma exists_torsion_mul_mem_archSectorSet (v₀ : InfinitePlace K)
    (g : (InfiniteAdeleRing K)ˣ) :
    ∃ ζ : NumberField.Units.torsion K,
      unitToInfiniteAdele K ζ.1 * g ∈ archSectorSet v₀ := by
  set w : ℕ := NumberField.Units.torsionOrder K
  set α : ℝ := 2 * Real.pi / (w : ℝ)
  have hα_pos : 0 < α := two_pi_div_torsionOrder_pos K
  have hα_le_pi : α ≤ Real.pi := two_pi_div_torsionOrder_le_pi K
  set z : ℂ := extensionEmbedding v₀ (infinitePlaceUnit v₀ g)
  have hz0 : z ≠ 0 := by
    intro h0
    exact infinitePlaceUnit_ne_zero v₀ g
      ((extensionEmbedding v₀).injective (by rw [map_zero]; exact h0))
  set θ : ℝ := Complex.arg z
  set k : ℤ := -⌊θ / α⌋
  obtain ⟨ζ₀, hζ₀⟩ := exists_torsion_extensionEmbedding_eq_exp v₀ k
  refine ⟨ζ₀, ?_⟩
  rw [mem_archSectorSet_iff]
  set φ : ℝ := θ + (k : ℝ) * α
  have hfloor_le : (⌊θ / α⌋ : ℝ) * α ≤ θ := (le_div_iff₀ hα_pos).mp (Int.floor_le (θ / α))
  have hlt_floor : θ < ((⌊θ / α⌋ : ℝ) + 1) * α :=
    (div_lt_iff₀ hα_pos).mp (Int.lt_floor_add_one (θ / α))
  have hφ_mem : φ ∈ Set.Ico 0 α := by
    have hk : (k : ℝ) = -(⌊θ / α⌋ : ℝ) := by simp [k]
    constructor <;> simp only [φ, hk] <;> linarith
  have hφ_Ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hφ_mem.1], hφ_mem.2.le.trans hα_le_pi⟩
  have hprod : extensionEmbedding v₀ (infinitePlaceUnit v₀ (unitToInfiniteAdele K ζ₀.1 * g)) =
      (‖z‖ : ℂ) * Complex.exp (φ * Complex.I) := by
    rw [map_mul, Units.val_mul, map_mul, hζ₀]
    have harg : (2 * ↑Real.pi * ↑k / ↑(w : ℝ) * Complex.I : ℂ) =
        (((k : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      simp only [α]
      push_cast
      ring
    rw [harg]
    change Complex.exp ((((k : ℝ) * α : ℝ) : ℂ) * Complex.I) * z =
      (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    change Complex.exp ((((k : ℝ) * α : ℝ) : ℂ) * Complex.I) *
        ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [φ]
    push_cast
    ring
  rw [hprod, arg_ofReal_mul_exp_mul_I (norm_pos_iff.mpr hz0) hφ_Ioc]
  exact hφ_mem

private lemma eq_of_torsion_mul_mem_archSectorSet {v₀ : InfinitePlace K}
    {g : (InfiniteAdeleRing K)ˣ} {ζ₀ ζ₁ : NumberField.Units.torsion K}
    (hζ₀ : unitToInfiniteAdele K ζ₀.1 * g ∈ archSectorSet v₀)
    (hζ₁ : unitToInfiniteAdele K ζ₁.1 * g ∈ archSectorSet v₀) :
    ζ₁ = ζ₀ := by
  set w : ℕ := NumberField.Units.torsionOrder K
  set α : ℝ := 2 * Real.pi / (w : ℝ)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
  have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
  set z : ℂ := extensionEmbedding v₀ (infinitePlaceUnit v₀ g)
  set z₁ : ℂ := extensionEmbedding v₀ (infinitePlaceUnit v₀ (unitToInfiniteAdele K ζ₁.1 * g))
  set z₀ : ℂ := extensionEmbedding v₀ (infinitePlaceUnit v₀ (unitToInfiniteAdele K ζ₀.1 * g))
  set η : NumberField.Units.torsion K := ζ₁ * ζ₀⁻¹
  set u : ℂ := v₀.embedding (η.1 : K)
  have hu_pow : u ^ w = 1 := by
    rw [← map_pow, ← NumberField.Units.coe_pow,
      NumberField.Units.pow_torsionOrder_eq_one K η.2, NumberField.Units.coe_one, map_one]
  have hu_norm : ‖u‖ = 1 := by
    have hpow : ‖u‖ ^ w = 1 := by rw [← norm_pow, hu_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (NumberField.Units.torsionOrder_ne_zero K)).mp
      hpow
  have hz₁_eq : z₁ = u * z₀ := by
    have hη_mul : η.1 * ζ₀.1 = ζ₁.1 := inv_mul_cancel_right ζ₁.1 ζ₀.1
    calc
      z₁ = v₀.embedding (ζ₁.1 : K) * z := by
        simp only [z₁, z, map_mul, Units.val_mul, extensionEmbedding_unitToInfiniteAdele]
      _ = v₀.embedding ((η.1 * ζ₀.1 : (𝓞 K)ˣ) : K) * z := by rw [hη_mul]
      _ = u * (v₀.embedding (ζ₀.1 : K) * z) := by
        rw [NumberField.Units.coe_mul, map_mul, mul_assoc]
      _ = u * z₀ := by
        simp only [z₀, z, map_mul, Units.val_mul, extensionEmbedding_unitToInfiniteAdele]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    exact infinitePlaceUnit_ne_zero v₀ (unitToInfiniteAdele K ζ₀.1 * g)
      ((extensionEmbedding v₀).injective (by rw [map_zero]; exact h0))
  have hnorm_eq : ‖z₁‖ = ‖z₀‖ := by rw [hz₁_eq, norm_mul, hu_norm, one_mul]
  set δ : ℝ := Complex.arg z₁ - Complex.arg z₀
  have hu_exp : u = Complex.exp ((δ : ℂ) * Complex.I) := by
    have hmul : u * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) := by
      have h1 : (‖z₀‖ : ℂ) * (u * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) =
          (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) := by
        calc
          (‖z₀‖ : ℂ) * (u * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I))
              = u * ((‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) := by ring
          _ = u * z₀ := by rw [Complex.norm_mul_exp_arg_mul_I]
          _ = z₁ := hz₁_eq.symm
          _ = (‖z₁‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I z₁).symm
          _ = (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) := by rw [hnorm_eq]
      have hnorm0 : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀_ne)
      exact mul_left_cancel₀ hnorm0 h1
    have hexp_ne : Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc
      u = u * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) *
            (Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I))⁻¹ := by
          rw [mul_inv_cancel_right₀ hexp_ne]
      _ = Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) *
            Complex.exp (-((Complex.arg z₀ : ℂ) * Complex.I)) := by
          rw [hmul, ← Complex.exp_neg]
      _ = Complex.exp ((δ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [δ]
          push_cast
          ring
  have hpow_exp : Complex.exp ((((w : ℝ) * δ : ℝ) : ℂ) * Complex.I) = 1 := by
    calc
      Complex.exp ((((w : ℝ) * δ : ℝ) : ℂ) * Complex.I)
          = Complex.exp ((w : ℂ) * ((δ : ℂ) * Complex.I)) := by
            congr 1
            push_cast
            ring
      _ = (Complex.exp ((δ : ℂ) * Complex.I)) ^ w := Complex.exp_nat_mul _ w
      _ = u ^ w := by rw [← hu_exp]
      _ = 1 := hu_pow
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hpow_exp
  have hn_im : (w : ℝ) * δ = (n : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simpa [mul_assoc] using him
  have hδ_lt : δ < α := by
    have h1 : Complex.arg z₁ < α := (mem_archSectorSet_iff.mp hζ₁).2
    have h0 : 0 ≤ Complex.arg z₀ := (mem_archSectorSet_iff.mp hζ₀).1
    linarith
  have hneg_lt_δ : -α < δ := by
    have h1 : 0 ≤ Complex.arg z₁ := (mem_archSectorSet_iff.mp hζ₁).1
    have h0 : Complex.arg z₀ < α := (mem_archSectorSet_iff.mp hζ₀).2
    linarith
  have hwα : (w : ℝ) * α = 2 * Real.pi := mul_div_cancel₀ _ hw_ne
  have hbd_upper : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    rw [← hn_im, ← hwα]
    exact mul_lt_mul_of_pos_left hδ_lt hw_pos
  have hbd_lower : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by
    rw [← hn_im, ← hwα, ← mul_neg]
    exact mul_lt_mul_of_pos_left hneg_lt_δ hw_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hn_lt : n < 1 := by
    have : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
    exact Int.cast_lt.mp this
  have hneg_lt_n : -1 < n := by
    have : ((-1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; nlinarith
    exact Int.cast_lt.mp this
  have hn0 : n = 0 := by omega
  have hδ0 : δ = 0 := by
    have h0 : (w : ℝ) * δ = 0 := by simp [hn_im, hn0]
    exact (mul_eq_zero.mp h0).resolve_left hw_ne
  have hu1 : u = 1 := by simp [hu_exp, hδ0]
  have hη1 : η.1 = 1 := by
    apply NumberField.Units.coe_injective K
    apply v₀.embedding.injective
    simpa [NumberField.Units.coe_one] using hu1
  exact Subtype.ext (mul_inv_eq_one.mp hη1)

/-- Every infinite idele `g` admits a unique torsion unit `ζ` translating `g` into
`archSectorSet v₀`. -/
theorem existsUnique_torsion_mul_mem_archSectorSet (v₀ : InfinitePlace K)
    (g : (InfiniteAdeleRing K)ˣ) :
    ∃! ζ : NumberField.Units.torsion K,
      unitToInfiniteAdele K ζ.1 * g ∈ archSectorSet v₀ := by
  obtain ⟨ζ₀, hζ₀⟩ := exists_torsion_mul_mem_archSectorSet v₀ g
  exact ⟨ζ₀, hζ₀, fun _ hζ₁ ↦ eq_of_torsion_mul_mem_archSectorSet hζ₀ hζ₁⟩

end ArchSector

section ArchFundamentalDomain

variable {K : Type*} [Field K] [NumberField K]

private lemma logMapNormOneFun_unitToInfiniteNormOne (u : (𝓞 K)ˣ) :
    logMapNormOneFun K (unitToInfiniteNormOne K u) = regulatorHom K (Additive.ofMul u) := by
  ext v
  rw [coe_logMapNormOneFun, coe_unitToInfiniteNormOne, logMapFun_unitToInfiniteAdele,
    coe_regulatorHom_apply]

private lemma logParallelotopeOf_basisModTorsion_eq :
    logParallelotopeOf (NumberField.Units.basisModTorsion K) = logParallelotope K := by
  rw [logParallelotopeOf_eq_image_unitHypercube, logParallelotope_eq_image_unitHypercube]
  congr 1
  funext t
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [regRealBasis_apply,
    regRealBasisOf_apply_of_mk (NumberField.Units.basisModTorsion K)
      (NumberField.Units.fundSystem_mk K i)]

/-- The archimedean fundamental domain in `infiniteNormOne K` associated to a `ℤ`-basis `b` of
`Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)` and an infinite place `v₀`. -/
def archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) : Set (infiniteNormOne K) :=
  (logMapNormOneFun K) ⁻¹' logParallelotopeOf b ∩ {g | g.1 ∈ archSectorSet v₀}

@[simp]
theorem mem_archFundamentalDomainOf_iff
    {b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K))}
    {v₀ : InfinitePlace K} {g : infiniteNormOne K} :
    g ∈ archFundamentalDomainOf b v₀ ↔
      logMapNormOneFun K g ∈ logParallelotopeOf b ∧ g.1 ∈ archSectorSet v₀ :=
  Iff.rfl

variable (K) in
/-- The norm-one infinite idele subgroups `infiniteNormOne K` and
`NumberField.InfiniteIdele.normOne K` coincide as subgroups of `(InfiniteAdeleRing K)ˣ`. -/
theorem infiniteNormOne_eq_normOne :
    infiniteNormOne K = NumberField.InfiniteIdele.normOne K := by
  ext g
  rw [mem_infiniteNormOne_iff, NumberField.InfiniteIdele.mem_normOne_iff]
  have h1 : infiniteNorm K g = 1 ↔ ‖(g : InfiniteAdeleRing K)‖ = 1 := by
    rw [← coe_infiniteNorm_eq_norm g]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Units.ext (NNReal.eq h)⟩
  have h2 : NumberField.InfiniteIdele.norm K g = 1 ↔ ‖(g : InfiniteAdeleRing K)‖ = 1 := by
    rw [← NumberField.InfiniteIdele.coe_norm_eq_norm g]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Units.ext (NNReal.eq h)⟩
  exact h1.trans h2.symm

variable (K) in
/-- Compatibility forwarding wrapper for `NumberField.InfiniteIdele.archFundamentalDomain`
on `infiniteNormOne K`. -/
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[expose] def archFundamentalDomain (v₀ : InfinitePlace K) : Set (infiniteNormOne K) :=
  (fun g : infiniteNormOne K ↦
    (⟨g.1, (infiniteNormOne_eq_normOne K) ▸ g.2⟩ : NumberField.InfiniteIdele.normOne K)) ⁻¹'
    NumberField.InfiniteIdele.archFundamentalDomain v₀

/-- Membership in `NumberField.AdelicAnalysis.archFundamentalDomain K v₀` in terms of
`NumberField.InfiniteIdele.archFundamentalDomain v₀`. -/
theorem mem_archFundamentalDomain_iff_infiniteIdele {v₀ : InfinitePlace K}
    {g : infiniteNormOne K} :
    g ∈ archFundamentalDomain K v₀ ↔
      (⟨g.1, (infiniteNormOne_eq_normOne K) ▸ g.2⟩ : NumberField.InfiniteIdele.normOne K) ∈
        NumberField.InfiniteIdele.archFundamentalDomain v₀ :=
  Iff.rfl

/-- As subsets of `(InfiniteAdeleRing K)ˣ`,
`NumberField.AdelicAnalysis.archFundamentalDomain K v₀` and
`NumberField.InfiniteIdele.archFundamentalDomain v₀` have identical images. -/
theorem coe_image_archFundamentalDomain_eq (v₀ : InfinitePlace K) :
    (Subtype.val : infiniteNormOne K → (InfiniteAdeleRing K)ˣ) ''
      archFundamentalDomain K v₀ =
    (Subtype.val : NumberField.InfiniteIdele.normOne K → (InfiniteAdeleRing K)ˣ) ''
      NumberField.InfiniteIdele.archFundamentalDomain v₀ := by
  ext x
  simp only [Set.mem_image, Subtype.exists, mem_archFundamentalDomain_iff_infiniteIdele]
  constructor
  · rintro ⟨a, ha, hmem, rfl⟩
    exact ⟨a, (infiniteNormOne_eq_normOne K) ▸ ha, hmem, rfl⟩
  · rintro ⟨a, ha, hmem, rfl⟩
    exact ⟨a, (infiniteNormOne_eq_normOne K).symm ▸ ha, hmem, rfl⟩

private lemma unitLogBasis_coe_eq_regRealBasis_coe (i : Fin (NumberField.Units.rank K)) :
    ((NumberField.InfiniteIdele.unitLogBasis K i :
      NumberField.InfiniteIdele.logHyperplane K) : InfinitePlace K → ℝ) =
    (regRealBasis K i : InfinitePlace K → ℝ) := by
  classical
  have hdef : NumberField.InfiniteIdele.unitLogBasis K =
      ((NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ
        (NumberField.Units.unitLattice K)).map (TauCeti.unitLogCoordinates K).symm :=
    rfl
  rw [hdef]
  simp only [Module.Basis.map_apply, Module.Basis.ofZLatticeBasis_apply]
  rw [← NumberField.Units.logEmbedding_fundSystem, ← TauCeti.unitLogCoordinates_embedding,
    LinearEquiv.symm_apply_apply]
  ext w
  rw [TauCeti.unitLogEmbedding_apply, toMul_ofMul, regRealBasis_apply,
    coe_regulatorHom_apply]

private lemma normOneLogHom_mem_logFundamentalBox_iff (g : infiniteNormOne K) :
    NumberField.InfiniteIdele.normOneLogHom K
        (Additive.ofMul (⟨g.1, (infiniteNormOne_eq_normOne K) ▸ g.2⟩ :
          NumberField.InfiniteIdele.normOne K)) ∈
      NumberField.InfiniteIdele.logFundamentalBox K ↔
    logMapNormOneFun K g ∈ logParallelotope K := by
  set g' : NumberField.InfiniteIdele.normOne K :=
    ⟨g.1, (infiniteNormOne_eq_normOne K) ▸ g.2⟩
  set y' : NumberField.InfiniteIdele.logHyperplane K :=
    NumberField.InfiniteIdele.normOneLogHom K (Additive.ofMul g')
  have hy'_coe : (y' : InfinitePlace K → ℝ) = (logMapNormOneFun K g : InfinitePlace K → ℝ) := by
    ext w
    rw [NumberField.InfiniteIdele.coe_normOneLogHom, NumberField.InfiniteIdele.logHom_apply,
      coe_logMapNormOneFun, logMapFun_apply]
    have hw : NumberField.InfiniteIdele.coord w g'.1 = infinitePlaceUnit w g.1 := by
      apply Units.ext
      rw [NumberField.InfiniteIdele.coe_coord, coe_infinitePlaceUnit]
    rw [hw]
  rw [NumberField.InfiniteIdele.mem_logFundamentalBox_iff,
    logParallelotope_eq_image_unitHypercube]
  constructor
  · intro hy'
    refine ⟨fun i ↦ (NumberField.InfiniteIdele.unitLogBasis K).repr y' i,
      mem_unitHypercube_iff.mpr hy', ?_⟩
    apply Subtype.coe_injective
    dsimp only
    have hsum : y' = ∑ i, (NumberField.InfiniteIdele.unitLogBasis K).repr y' i •
        NumberField.InfiniteIdele.unitLogBasis K i :=
      ((NumberField.InfiniteIdele.unitLogBasis K).sum_repr y').symm
    have hcoe : (y' : InfinitePlace K → ℝ) =
        ∑ i, (NumberField.InfiniteIdele.unitLogBasis K).repr y' i •
          ((NumberField.InfiniteIdele.unitLogBasis K i :
            NumberField.InfiniteIdele.logHyperplane K) : InfinitePlace K → ℝ) := by
      have hval := congrArg Subtype.val hsum
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
    rw [← hy'_coe, hcoe]
    simp only [Submodule.coe_sum, SetLike.val_smul, unitLogBasis_coe_eq_regRealBasis_coe]
  · rintro ⟨t, ht, hsum⟩ i
    have hcoe : (y' : InfinitePlace K → ℝ) =
        ((∑ j, t j • NumberField.InfiniteIdele.unitLogBasis K j :
          NumberField.InfiniteIdele.logHyperplane K) : InfinitePlace K → ℝ) := by
      have hsum' := congrArg Subtype.val hsum
      dsimp only at hsum'
      rw [hy'_coe, ← hsum']
      simp only [Submodule.coe_sum, SetLike.val_smul, unitLogBasis_coe_eq_regRealBasis_coe]
    have hy'_eq : y' = ∑ j, t j • NumberField.InfiniteIdele.unitLogBasis K j :=
      Subtype.coe_injective hcoe
    rw [hy'_eq, (NumberField.InfiniteIdele.unitLogBasis K).repr_sum_self]
    exact mem_unitHypercube_iff.mp ht i

private lemma coord_mem_torsionSector_iff (v₀ : InfinitePlace K)
    (g : (InfiniteAdeleRing K)ˣ) :
    NumberField.InfiniteIdele.coord v₀ g ∈ NumberField.InfiniteIdele.torsionSector v₀ ↔
      g ∈ archSectorSet v₀ := by
  have hcoord : NumberField.InfiniteIdele.coord v₀ g = infinitePlaceUnit v₀ g := by
    apply Units.ext
    rw [NumberField.InfiniteIdele.coe_coord, coe_infinitePlaceUnit]
  rw [hcoord]
  by_cases hv₀ : v₀.IsReal
  · have hsec : (infinitePlaceUnit v₀ g ∈ NumberField.InfiniteIdele.torsionSector v₀) ↔
        0 < extensionEmbeddingOfIsReal hv₀ (infinitePlaceUnit v₀ g) := by
      change (infinitePlaceUnit v₀ g ∈
        @dite (Set v₀.Completionˣ) v₀.IsReal (Classical.propDecidable _)
          (fun hv ↦ {u | 0 < extensionEmbeddingOfIsReal hv (u : v₀.Completion)})
          (fun _ ↦ {u | NumberField.InfiniteIdele.posArg
            (extensionEmbedding v₀ (u : v₀.Completion)) ∈
            Set.Ico 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ))})) ↔ _
      rw [dite_eq_left_of_eq_true (eq_true hv₀)]
      rfl
    rw [hsec, mem_archSectorSet_of_isReal hv₀]
  · have hsec : (infinitePlaceUnit v₀ g ∈ NumberField.InfiniteIdele.torsionSector v₀) ↔
        (if 0 ≤ (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)).arg then
          (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)).arg
        else (extensionEmbedding v₀ (infinitePlaceUnit v₀ g)).arg + 2 * Real.pi) ∈
          Set.Ico 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ)) := by
      change (infinitePlaceUnit v₀ g ∈
        @dite (Set v₀.Completionˣ) v₀.IsReal (Classical.propDecidable _)
          (fun hv ↦ {u | 0 < extensionEmbeddingOfIsReal hv (u : v₀.Completion)})
          (fun _ ↦ {u | NumberField.InfiniteIdele.posArg
            (extensionEmbedding v₀ (u : v₀.Completion)) ∈
            Set.Ico 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ))})) ↔ _
      rw [dite_eq_right_of_eq_false (eq_false hv₀)]
      rfl
    rw [hsec, mem_archSectorSet_iff]
    set z : ℂ := extensionEmbedding v₀ (infinitePlaceUnit v₀ g)
    by_cases harg : 0 ≤ z.arg
    · rw [ite_eq_left harg]
    · rw [ite_eq_right harg]
      constructor
      · intro hmem
        have h1 : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
        have h2 : 2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ) ≤ Real.pi :=
          two_pi_div_torsionOrder_le_pi K
        linarith [hmem.2]
      · intro hmem
        exact absurd hmem.1 harg

/-- `NumberField.AdelicAnalysis.archFundamentalDomain K v₀` (forwarded from
`NumberField.InfiniteIdele.archFundamentalDomain v₀`) coincides with
`archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀`. -/
theorem archFundamentalDomain_eq_archFundamentalDomainOf (v₀ : InfinitePlace K) :
    archFundamentalDomain K v₀ =
      archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ := by
  ext g
  rw [mem_archFundamentalDomain_iff_infiniteIdele,
    NumberField.InfiniteIdele.mem_archFundamentalDomain_iff,
    mem_archFundamentalDomainOf_iff, logParallelotopeOf_basisModTorsion_eq,
    normOneLogHom_mem_logFundamentalBox_iff]
  exact and_congr_right fun _ ↦ coord_mem_torsionSector_iff v₀ g.1

@[simp]
theorem mem_archFundamentalDomain_iff {v₀ : InfinitePlace K} {g : infiniteNormOne K} :
    g ∈ archFundamentalDomain K v₀ ↔
      logMapNormOneFun K g ∈ logParallelotope K ∧ g.1 ∈ archSectorSet v₀ := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf, mem_archFundamentalDomainOf_iff,
    logParallelotopeOf_basisModTorsion_eq]

/-- The identity belongs to `archFundamentalDomainOf b v₀`. -/
theorem one_mem_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) :
    (1 : infiniteNormOne K) ∈ archFundamentalDomainOf b v₀ := by
  rw [mem_archFundamentalDomainOf_iff, logMapNormOneFun_one]
  exact ⟨zero_mem_logParallelotopeOf b, one_mem_archSectorSet v₀⟩

/-- The identity belongs to `archFundamentalDomain K v₀`. -/
theorem one_mem_archFundamentalDomain (v₀ : InfinitePlace K) :
    (1 : infiniteNormOne K) ∈ archFundamentalDomain K v₀ := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact one_mem_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀

/-- `archFundamentalDomainOf b v₀` is relatively compact in `infiniteNormOne K`. -/
theorem isCompact_closure_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) :
    IsCompact (closure (archFundamentalDomainOf b v₀)) := by
  have hpre : IsCompact ((logMapNormOneFun K) ⁻¹' closure (logParallelotopeOf b)) :=
    isProperMap_logMapNormOneFun.isCompact_preimage (isCompact_closure_logParallelotopeOf b)
  have hsub : archFundamentalDomainOf b v₀ ⊆
      (logMapNormOneFun K) ⁻¹' closure (logParallelotopeOf b) := fun g hg ↦
    subset_closure (mem_archFundamentalDomainOf_iff.mp hg).1
  have hcl : IsClosed ((logMapNormOneFun K) ⁻¹' closure (logParallelotopeOf b)) :=
    isClosed_closure.preimage continuous_logMapNormOneFun
  exact hpre.of_isClosed_subset isClosed_closure (closure_minimal hsub hcl)

/-- `archFundamentalDomain K v₀` is relatively compact in `infiniteNormOne K`. -/
theorem isCompact_closure_archFundamentalDomain (v₀ : InfinitePlace K) :
    IsCompact (closure (archFundamentalDomain K v₀)) := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact isCompact_closure_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀

/-- `archFundamentalDomainOf b v₀` has nonempty interior in `infiniteNormOne K`. -/
theorem nonempty_interior_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) :
    (interior (archFundamentalDomainOf b v₀)).Nonempty := by
  let U : Set (infiniteNormOne K) :=
    (logMapNormOneFun K) ⁻¹' interior (logParallelotopeOf b) ∩
      (Subtype.val : infiniteNormOne K → (InfiniteAdeleRing K)ˣ) ⁻¹' archSectorOpen v₀
  have hU_open : IsOpen U :=
    (isOpen_interior.preimage continuous_logMapNormOneFun).inter
      ((isOpen_archSectorOpen v₀).preimage continuous_subtype_val)
  have hU_sub : U ⊆ archFundamentalDomainOf b v₀ := fun g hg ↦
    mem_archFundamentalDomainOf_iff.mpr
      ⟨interior_subset (Set.mem_preimage.mp hg.1), archSectorOpen_subset_archSectorSet v₀ hg.2⟩
  obtain ⟨y, hy⟩ := nonempty_interior_logParallelotopeOf b
  let g₁ : infiniteNormOne K := expSectionNormOne K y
  by_cases hv₀ : v₀.IsReal
  · refine ⟨g₁, interior_maximal hU_sub hU_open ⟨?_, ?_⟩⟩
    · simpa [g₁] using hy
    · rw [Set.mem_preimage, mem_archSectorOpen_of_isReal hv₀, coe_expSectionNormOne,
        infinitePlaceUnit_expSectionFun, coe_expRealCompletion,
        extensionEmbeddingOfIsReal_ofReal hv₀]
      exact Real.exp_pos _
  · have hvc : v₀.IsComplex := not_isReal_iff_isComplex.mp hv₀
    let := Classical.decEq {w : InfinitePlace K // w.IsComplex}
    set θ : ℝ := Real.pi / (NumberField.Units.torsionOrder K : ℝ)
    have hw_pos : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) :=
      Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
    have hθ_Ioo : θ ∈ Set.Ioo 0 (2 * Real.pi / (NumberField.Units.torsionOrder K : ℝ)) := by
      refine ⟨div_pos Real.pi_pos hw_pos, ?_⟩
      exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hw_pos
    have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, hθ_Ioo.1], hθ_Ioo.2.le.trans (two_pi_div_torsionOrder_le_pi K)⟩
    let p : CompactLogKernel K :=
      (fun _ ↦ 1, fun w ↦ if w = ⟨v₀, hvc⟩ then Circle.exp θ else 1)
    let k : logKer K := (logKerEquiv K).symm p
    let u : infiniteNormOne K := ⟨k.1, logKer_le_infiniteNormOne k.2⟩
    refine ⟨u * g₁, interior_maximal hU_sub hU_open ⟨?_, ?_⟩⟩
    · have hu_log : logMapNormOneFun K u = 0 := by
        ext v
        rw [coe_logMapNormOneFun, ZeroMemClass.coe_zero, Pi.zero_apply]
        exact congrFun (mem_logKer_iff.mp k.2) v
      simp only [Set.mem_preimage, logMapNormOneFun_mul, hu_log, zero_add, g₁,
        logMapNormOneFun_expSectionNormOne]
      exact hy
    · rw [Set.mem_preimage, mem_archSectorOpen_of_isComplex hvc]
      have hu_emb : extensionEmbedding v₀ (infinitePlaceUnit v₀ u.1) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← mixedUnitsEquiv_apply_snd u.1 ⟨v₀, hvc⟩]
        change ((mixedUnitsEquiv K ((logKerEquiv K).symm p : (InfiniteAdeleRing K)ˣ)).2
          ⟨v₀, hvc⟩ : ℂ) = _
        rw [mixedUnitsEquiv_coe_logKerEquiv_symm]
        simp [p, Circle.coe_exp]
      have hg₁_emb : extensionEmbedding v₀ (infinitePlaceUnit v₀ g₁.1) =
          (Real.exp (y.1 v₀ / v₀.mult) : ℂ) := by
        rw [coe_expSectionNormOne, infinitePlaceUnit_expSectionFun, coe_expRealCompletion,
          extensionEmbedding_ofReal, toAdd_ofAdd]
      rw [Subgroup.coe_mul, map_mul, Units.val_mul, map_mul, hu_emb, hg₁_emb,
        mul_comm (Complex.exp _), arg_ofReal_mul_exp_mul_I (Real.exp_pos _) hθ_Ioc]
      exact hθ_Ioo

/-- `archFundamentalDomain K v₀` has nonempty interior in `infiniteNormOne K`. -/
theorem nonempty_interior_archFundamentalDomain (v₀ : InfinitePlace K) :
    (interior (archFundamentalDomain K v₀)).Nonempty := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact nonempty_interior_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀

/-- Every norm-one infinite idele `g` admits a unique global unit `u : (𝓞 K)ˣ` translating `g`
into `archFundamentalDomainOf b v₀`. -/
theorem existsUnique_unit_mul_mem_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : infiniteNormOne K) :
    ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * g ∈ archFundamentalDomainOf b v₀ := by
  obtain ⟨ξ, hξ_mem, _⟩ :=
    existsUnique_regSubgroup_add_mem_logParallelotopeOf b (logMapNormOneFun K g)
  obtain ⟨u₁, hu₁⟩ := mem_regSubgroup_iff.mp ξ.2
  obtain ⟨ζ, hζ_mem, _⟩ :=
    existsUnique_torsion_mul_mem_archSectorSet v₀ (unitToInfiniteAdele K u₁ * g.1)
  refine ⟨ζ.1 * u₁, ?_, fun u' hu' ↦ ?_⟩
  · dsimp only
    rw [mem_archFundamentalDomainOf_iff]
    refine ⟨?_, ?_⟩
    · rw [logMapNormOneFun_mul, logMapNormOneFun_unitToInfiniteNormOne, ofMul_mul, map_add,
        regulatorHom_eq_zero_iff.mpr ζ.2, zero_add, hu₁]
      exact hξ_mem
    · rw [Subgroup.coe_mul, coe_unitToInfiniteNormOne, map_mul, mul_assoc]
      exact hζ_mem
  · have hlog₁ : (⟨regulatorHom K (Additive.ofMul u'),
        regulatorHom_mem_regSubgroup _⟩ : regSubgroup K).1 +
        logMapNormOneFun K g ∈ logParallelotopeOf b := by
      simpa only [logMapNormOneFun_mul, logMapNormOneFun_unitToInfiniteNormOne] using
        (mem_archFundamentalDomainOf_iff.mp hu').1
    have hlog₂ : (⟨regulatorHom K (Additive.ofMul (ζ.1 * u₁)),
        regulatorHom_mem_regSubgroup _⟩ : regSubgroup K).1 +
        logMapNormOneFun K g ∈ logParallelotopeOf b := by
      change regulatorHom K (Additive.ofMul (ζ.1 * u₁)) + logMapNormOneFun K g ∈
        logParallelotopeOf b
      rw [ofMul_mul, map_add, regulatorHom_eq_zero_iff.mpr ζ.2, zero_add, hu₁]
      exact hξ_mem
    have hreg_eq : regulatorHom K (Additive.ofMul u') =
        regulatorHom K (Additive.ofMul (ζ.1 * u₁)) :=
      congrArg Subtype.val
        ((existsUnique_regSubgroup_add_mem_logParallelotopeOf b
          (logMapNormOneFun K g)).unique hlog₁ hlog₂)
    have hη_mem : u' * (ζ.1 * u₁)⁻¹ ∈ NumberField.Units.torsion K := by
      rw [← regulatorHom_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg, hreg_eq,
        add_neg_cancel]
    set η : NumberField.Units.torsion K := ⟨u' * (ζ.1 * u₁)⁻¹, hη_mem⟩
    set h : (InfiniteAdeleRing K)ˣ := unitToInfiniteAdele K (ζ.1 * u₁) * g.1
    have h1 : unitToInfiniteAdele K η.1 * h ∈ archSectorSet v₀ := by
      have hmul : η.1 * (ζ.1 * u₁) = u' := inv_mul_cancel_right u' (ζ.1 * u₁)
      have heq : unitToInfiniteAdele K η.1 * h = (unitToInfiniteNormOne K u' * g).1 := by
        rw [Subgroup.coe_mul, coe_unitToInfiniteNormOne]
        simp only [h]
        rw [← mul_assoc, ← map_mul, hmul]
      rw [heq]
      exact (mem_archFundamentalDomainOf_iff.mp hu').2
    have h2 : unitToInfiniteAdele K (1 : NumberField.Units.torsion K).1 * h ∈ archSectorSet v₀ := by
      simp only [OneMemClass.coe_one, map_one, one_mul, h]
      rw [map_mul, mul_assoc]
      exact hζ_mem
    have hη_eq : η = 1 :=
      (existsUnique_torsion_mul_mem_archSectorSet v₀ h).unique h1 h2
    exact mul_inv_eq_one.mp (congrArg Subtype.val hη_eq)

/-- Every norm-one infinite idele `g` admits a unique global unit `u : (𝓞 K)ˣ` translating `g`
into `archFundamentalDomain K v₀`. -/
theorem existsUnique_unit_mul_mem_archFundamentalDomain (v₀ : InfinitePlace K)
    (g : infiniteNormOne K) :
    ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * g ∈ archFundamentalDomain K v₀ := by
  simp_rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact existsUnique_unit_mul_mem_archFundamentalDomainOf
    (NumberField.Units.basisModTorsion K) v₀ g

/-- Every norm-one infinite idele decomposes as a product of a global unit and an element of
`archFundamentalDomainOf b v₀`. -/
theorem units_mul_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (g : infiniteNormOne K) :
    ∃ u : (𝓞 K)ˣ, ∃ e ∈ archFundamentalDomainOf b v₀, unitToInfiniteNormOne K u * e = g := by
  obtain ⟨u, hu, _⟩ := existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀ g
  exact ⟨u⁻¹, unitToInfiniteNormOne K u * g, hu, by rw [map_inv, inv_mul_cancel_left]⟩

/-- Every norm-one infinite idele decomposes as a product of a global unit and an element of
`archFundamentalDomain K v₀`. -/
theorem units_mul_archFundamentalDomain (v₀ : InfinitePlace K) (g : infiniteNormOne K) :
    ∃ u : (𝓞 K)ˣ, ∃ e ∈ archFundamentalDomain K v₀, unitToInfiniteNormOne K u * e = g := by
  simp_rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact units_mul_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ g

/-- The global-unit translates of `archFundamentalDomainOf b v₀` cover `infiniteNormOne K`. -/
theorem iUnion_unit_mul_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) :
    (⋃ u : (𝓞 K)ˣ, (unitToInfiniteNormOne K u * ·) '' archFundamentalDomainOf b v₀) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  exact units_mul_archFundamentalDomainOf b v₀ g

/-- The global-unit translates of `archFundamentalDomain K v₀` cover `infiniteNormOne K`. -/
theorem iUnion_unit_mul_archFundamentalDomain (v₀ : InfinitePlace K) :
    (⋃ u : (𝓞 K)ˣ, (unitToInfiniteNormOne K u * ·) '' archFundamentalDomain K v₀) =
      Set.univ := by
  simp_rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact iUnion_unit_mul_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀

/-- Distinct global-unit translates of `archFundamentalDomainOf b v₀` are pairwise disjoint. -/
theorem pairwise_disjoint_unit_mul_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) :
    Pairwise fun u₁ u₂ : (𝓞 K)ˣ ↦
      Disjoint ((unitToInfiniteNormOne K u₁ * ·) '' archFundamentalDomainOf b v₀)
        ((unitToInfiniteNormOne K u₂ * ·) '' archFundamentalDomainOf b v₀) := by
  intro u₁ u₂ hne
  rw [Set.disjoint_left]
  rintro g ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hg⟩
  have h1 : unitToInfiniteNormOne K u₁⁻¹ * (unitToInfiniteNormOne K u₁ * e₁) ∈
      archFundamentalDomainOf b v₀ := by
    simpa only [map_inv, inv_mul_cancel_left] using he₁
  have h2 : unitToInfiniteNormOne K u₂⁻¹ * (unitToInfiniteNormOne K u₁ * e₁) ∈
      archFundamentalDomainOf b v₀ := by
    simpa only [← hg, map_inv, inv_mul_cancel_left] using he₂
  have heq := (existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀
    (unitToInfiniteNormOne K u₁ * e₁)).unique h1 h2
  exact hne (inv_injective heq)

/-- Distinct global-unit translates of `archFundamentalDomain K v₀` are pairwise disjoint. -/
theorem pairwise_disjoint_unit_mul_archFundamentalDomain (v₀ : InfinitePlace K) :
    Pairwise fun u₁ u₂ : (𝓞 K)ˣ ↦
      Disjoint ((unitToInfiniteNormOne K u₁ * ·) '' archFundamentalDomain K v₀)
        ((unitToInfiniteNormOne K u₂ * ·) '' archFundamentalDomain K v₀) := by
  simp_rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact pairwise_disjoint_unit_mul_archFundamentalDomainOf
    (NumberField.Units.basisModTorsion K) v₀

/-- Any nontrivial global-unit translate of `archFundamentalDomainOf b v₀` is disjoint from
`archFundamentalDomainOf b v₀`. -/
theorem disjoint_unit_mul_archFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {u : (𝓞 K)ˣ} (hu : u ≠ 1) :
    Disjoint ((unitToInfiniteNormOne K u * ·) '' archFundamentalDomainOf b v₀)
      (archFundamentalDomainOf b v₀) := by
  simpa only [map_one, one_mul, Set.image_id'] using
    pairwise_disjoint_unit_mul_archFundamentalDomainOf b v₀ hu

/-- Any nontrivial global-unit translate of `archFundamentalDomain K v₀` is disjoint from
`archFundamentalDomain K v₀`. -/
theorem disjoint_unit_mul_archFundamentalDomain (v₀ : InfinitePlace K) {u : (𝓞 K)ˣ}
    (hu : u ≠ 1) :
    Disjoint ((unitToInfiniteNormOne K u * ·) '' archFundamentalDomain K v₀)
      (archFundamentalDomain K v₀) := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact disjoint_unit_mul_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ hu

/-- `archFundamentalDomainOf b v₀` is Borel measurable in `infiniteNormOne K`. -/
theorem measurableSet_archFundamentalDomainOf [MeasurableSpace (infiniteNormOne K)]
    [OpensMeasurableSpace (infiniteNormOne K)]
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) :
    MeasurableSet (archFundamentalDomainOf b v₀) := by
  have hlog : MeasurableSet ((logMapNormOneFun K) ⁻¹' logParallelotopeOf b) :=
    (measurableSet_logParallelotopeOf b).preimage continuous_logMapNormOneFun.measurable
  have hcont : Continuous fun g : infiniteNormOne K ↦
      extensionEmbedding v₀ (infinitePlaceUnit v₀ g.1) :=
    (((isometry_extensionEmbedding v₀).continuous.comp Units.continuous_val).comp
      (continuous_infinitePlaceUnit v₀)).comp continuous_subtype_val
  have hsec : MeasurableSet {g : infiniteNormOne K | g.1 ∈ archSectorSet v₀} :=
    measurableSet_Ico.preimage (Complex.measurable_arg.comp hcont.measurable)
  exact hlog.inter hsec

/-- `archFundamentalDomain K v₀` is Borel measurable in `infiniteNormOne K`. -/
theorem measurableSet_archFundamentalDomain [MeasurableSpace (infiniteNormOne K)]
    [OpensMeasurableSpace (infiniteNormOne K)] (v₀ : InfinitePlace K) :
    MeasurableSet (archFundamentalDomain K v₀) := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact measurableSet_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀

/-- `archFundamentalDomainOf b v₀` is a fundamental domain for the left action of
`(unitToInfiniteNormOne K).range` on `infiniteNormOne K` with respect to any measure `μ`. -/
theorem isFundamentalDomain_archFundamentalDomainOf [MeasurableSpace (infiniteNormOne K)]
    [OpensMeasurableSpace (infiniteNormOne K)]
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) (μ : Measure (infiniteNormOne K)) :
    IsFundamentalDomain (unitToInfiniteNormOne K).range (archFundamentalDomainOf b v₀) μ := by
  refine IsFundamentalDomain.mk'
    (measurableSet_archFundamentalDomainOf b v₀).nullMeasurableSet fun g ↦ ?_
  obtain ⟨u, hu, huniq⟩ := existsUnique_unit_mul_mem_archFundamentalDomainOf b v₀ g
  refine ⟨⟨unitToInfiniteNormOne K u, ⟨u, rfl⟩⟩, hu, fun γ hγ ↦ ?_⟩
  rcases γ.2 with ⟨u', hu'⟩
  have hmem : unitToInfiniteNormOne K u' * g ∈ archFundamentalDomainOf b v₀ := by
    change (γ : infiniteNormOne K) * g ∈ archFundamentalDomainOf b v₀ at hγ
    rwa [← hu'] at hγ
  have heq : u' = u := huniq u' hmem
  exact Subtype.ext (hu'.symm.trans (congrArg (unitToInfiniteNormOne K) heq))

/-- `archFundamentalDomain K v₀` is a fundamental domain for the left action of
`(unitToInfiniteNormOne K).range` on `infiniteNormOne K` with respect to any measure `μ`. -/
theorem isFundamentalDomain_archFundamentalDomain [MeasurableSpace (infiniteNormOne K)]
    [OpensMeasurableSpace (infiniteNormOne K)]
    (v₀ : InfinitePlace K) (μ : Measure (infiniteNormOne K)) :
    IsFundamentalDomain (unitToInfiniteNormOne K).range (archFundamentalDomain K v₀) μ := by
  rw [archFundamentalDomain_eq_archFundamentalDomainOf]
  exact isFundamentalDomain_archFundamentalDomainOf (NumberField.Units.basisModTorsion K) v₀ μ

end ArchFundamentalDomain

end NumberField.AdelicAnalysis
