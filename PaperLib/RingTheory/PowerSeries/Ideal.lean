module
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.MvPowerSeries.Ideal
public import PaperLib.RingTheory.PowerSeries.ZeroDivisors

import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Extended Ideals, Faithful Flatness, Nilradicals, and Primary Decomposition in Power Series Rings

Over a commutative semiring `R` and any index type `σ`, extending an ideal `I : Ideal R` to
`MvPowerSeries σ R` splits into `I.map MvPowerSeries.C` and the coefficientwise ideal
`I.mvPowerSeriesCoeff σ` (`I⟦X_σ⟧`), with univariate form `I.powerSeriesCoeff` in `R⟦X⟧`. This
module develops: (1) carrier, `contentIdeal`, boundary, and quotient-kernel APIs; (2) contractions,
order embeddings, infimum and FG-colon commutation, FG/`IsEmpty` equality, explicit quotient
equivalences `MvPowerSeries.quotientCoeffIdealRingEquiv`, and infinite-variable separation
`I.map C < I.powerSeriesCoeff` in `(MvPolynomial ℕ ℚ)⟦X⟧`; (3) faithful flatness over Noetherian
commutative rings for `[Finite σ]`, nilradical formulas and characteristic-zero separation on
`Ring.SquareZeroSubsetAlg ℚ`, prime/`P`-primary extension via localization and Hausdorff local
regularity, minimal primary decomposition preservation, and `ℤ⟦X⟧` witnesses.

## Main declarations
* `Ideal.mvPowerSeriesCoeff`, `Ideal.powerSeriesCoeff`, `Ideal.mvPowerSeriesCoeffOrderEmbedding`,
  `Ideal.mapMvPowerSeriesCOrderEmbedding`, `Ideal.mvPowerSeriesCoeff_colon_of_fg`,
  `Ideal.map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg`.
* `MvPowerSeries.quotientCoeffIdealRingEquiv`, `MvPowerSeries.quotientMapCRingEquivOfFG`,
  `PowerSeries.quotientCoeffIdealRingEquiv`, `PowerSeries.infVarsIdeal`,
  `PowerSeries.diagVarSeries`, `PowerSeries.map_C_infVarsIdeal_lt_powerSeriesCoeff`.
* `PowerSeries.instFlatOfIsNoetherianRing`, `PowerSeries.instFaithfullyFlatOfIsNoetherianRing`,
  `Ideal.map_mvPowerSeries_C_inf_of_isNoetherianRing`,
  `Ideal.map_mvPowerSeries_C_colon_of_isNoetherianRing`.
* `MvPowerSeries.nilradical_le_mvPowerSeriesCoeff`,
  `MvPowerSeries.nilradical_eq_mvPowerSeriesCoeff`, `PowerSeries.nilradical_eq_map_C`,
  `Ring.coeff_fieldsGeneratingSeries_pow_sum`,
  `Ring.not_isNilpotent_fieldsGeneratingSeries_rat`,
  `Ring.nilradical_lt_powerSeriesCoeff_squareZeroSubsetAlg_rat`.
* `Ideal.isPrime_mvPowerSeriesCoeff_iff`, `Ideal.IsPPrimary.mvPowerSeriesCoeff_of_pow_le`,
  `Ideal.IsPPrimary.mvPowerSeriesCoeff_of_fg`, `Ideal.IsPPrimary.map_mvPowerSeries_C_of_fg`,
  `Ideal.isMinimalPrimaryDecomposition_map_mvPowerSeries_C`,
  `Ideal.isMinimalPrimaryDecomposition_span_twelve_powerSeries_int`.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries nonZeroDivisors

/-! ### 1. Coefficientwise Formal Power Series Ideals (`I⟦X_σ⟧` and `I⟦X⟧`) -/
namespace Ideal
/-- The coefficientwise formal power series ideal `I⟦X_σ⟧` in `MvPowerSeries σ R`. -/
def mvPowerSeriesCoeff (σ : Type*) {R : Type*} [CommSemiring R] (I : Ideal R) :
    Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ m : σ →₀ ℕ, MvPowerSeries.coeff m f ∈ I}
  add_mem' {f g} hf hg m := map_add (MvPowerSeries.coeff m) f g ▸ I.add_mem (hf m) (hg m)
  zero_mem' _ := by simp
  smul_mem' _ {_} hf m := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]; exact I.sum_mem fun uv _ ↦ I.mul_mem_left _ (hf uv.2)

/-- The univariate coefficientwise formal power series ideal `I⟦X⟧` in `R⟦X⟧`. -/
def powerSeriesCoeff {R : Type*} [CommSemiring R] (I : Ideal R) : Ideal R⟦X⟧ where
  carrier := {f | ∀ n : ℕ, PowerSeries.coeff n f ∈ I}
  add_mem' {f g} hf hg n := map_add (PowerSeries.coeff n) f g ▸ I.add_mem (hf n) (hg n)
  zero_mem' _ := by simp
  smul_mem' _ {_} hf n := by
    rw [smul_eq_mul, PowerSeries.coeff_mul]; exact I.sum_mem fun uv _ ↦ I.mul_mem_left _ (hf uv.2)
section CoeffIdealSemiring
variable {σ R : Type*} [CommSemiring R]
/-- Definitional carrier expansion of `Ideal.mvPowerSeriesCoeff`. -/
theorem mvPowerSeriesCoeff_def (σ : Type*) (I : Ideal R) :
    (I.mvPowerSeriesCoeff σ : Set (MvPowerSeries σ R)) =
      {f | ∀ m, MvPowerSeries.coeff m f ∈ I} := rfl

@[simp, grind =] theorem mem_mvPowerSeriesCoeff_iff {I : Ideal R} {f : MvPowerSeries σ R} :
    f ∈ I.mvPowerSeriesCoeff σ ↔ ∀ m : σ →₀ ℕ, MvPowerSeries.coeff m f ∈ I := Iff.rfl

/-- `f ∈ I.mvPowerSeriesCoeff σ` iff `f.contentIdeal ≤ I`. -/
theorem mem_mvPowerSeriesCoeff_iff_contentIdeal_le {I : Ideal R} {f : MvPowerSeries σ R} :
    f ∈ I.mvPowerSeriesCoeff σ ↔ f.contentIdeal ≤ I := MvPowerSeries.contentIdeal_le_iff.symm

@[simp, grind =] theorem mvPowerSeriesCoeff_bot (σ : Type*) :
    (⊥ : Ideal R).mvPowerSeriesCoeff σ = ⊥ := le_bot_iff.mp fun _ hf ↦ MvPowerSeries.ext hf

@[simp, grind =] theorem mvPowerSeriesCoeff_top (σ : Type*) :
    (⊤ : Ideal R).mvPowerSeriesCoeff σ = ⊤ := top_unique fun _ _ _ ↦ trivial

/-- Definitional carrier expansion of `Ideal.powerSeriesCoeff`. -/
theorem powerSeriesCoeff_def (I : Ideal R) :
    (I.powerSeriesCoeff : Set R⟦X⟧) = {f | ∀ n, PowerSeries.coeff n f ∈ I} := rfl

@[simp, grind =] theorem mem_powerSeriesCoeff_iff {I : Ideal R} {f : R⟦X⟧} :
    f ∈ I.powerSeriesCoeff ↔ ∀ n : ℕ, PowerSeries.coeff n f ∈ I := Iff.rfl

/-- Bridge identifying `I.powerSeriesCoeff` with `I.mvPowerSeriesCoeff Unit`. -/
theorem powerSeriesCoeff_eq_mvPowerSeries (I : Ideal R) :
    I.powerSeriesCoeff = I.mvPowerSeriesCoeff Unit :=
  Ideal.ext fun _ ↦ ⟨fun h m ↦ by simpa [← PowerSeries.coeff_def (n := m ()) rfl] using h (m ()),
    fun h n ↦ h (Finsupp.single () n)⟩

/-- `f ∈ I.powerSeriesCoeff` iff `f.contentIdeal ≤ I`. -/
theorem mem_powerSeriesCoeff_iff_contentIdeal_le {I : Ideal R} {f : R⟦X⟧} :
    f ∈ I.powerSeriesCoeff ↔ f.contentIdeal ≤ I := PowerSeries.contentIdeal_le_iff.symm

@[simp, grind =] theorem powerSeriesCoeff_bot : (⊥ : Ideal R).powerSeriesCoeff = ⊥ := by
  rw [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_bot]

@[simp, grind =] theorem powerSeriesCoeff_top : (⊤ : Ideal R).powerSeriesCoeff = ⊤ := by
  rw [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_top]
end CoeffIdealSemiring
section CoeffIdealRing
variable {σ R : Type*} [CommRing R]
/-- Over a commutative ring `R`, `I.mvPowerSeriesCoeff σ = ker (MvPowerSeries.map (mk I))`. -/
theorem mvPowerSeriesCoeff_eq_ker_map (σ : Type*) (I : Ideal R) :
    I.mvPowerSeriesCoeff σ = RingHom.ker (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk I)) := by
  ext f; simp [RingHom.mem_ker, MvPowerSeries.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- Over a commutative ring `R`, `I.powerSeriesCoeff = ker (PowerSeries.map (mk I))`. -/
theorem powerSeriesCoeff_eq_ker_map (I : Ideal R) :
    I.powerSeriesCoeff = RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I)) := by
  rw [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_eq_ker_map]; rfl
end CoeffIdealRing

/-! ### 2. Comparison with `I.map C`, Contractions, Order Embeddings, and Lattice Laws -/
section LatticeLawsSemiring
variable {σ R : Type*} [CommSemiring R]
/-- Inclusion `I.map MvPowerSeries.C ≤ I.mvPowerSeriesCoeff σ` for every `I : Ideal R`. -/
theorem map_mvPowerSeries_C_le_mvPowerSeriesCoeff (σ : Type*) (I : Ideal R) :
    I.map (MvPowerSeries.C (σ := σ)) ≤ I.mvPowerSeriesCoeff σ := by
  classical
  refine Ideal.map_le_iff_le_comap.mpr fun r hr m ↦ ?_
  rw [MvPowerSeries.coeff_C]; split_ifs; exacts [hr, I.zero_mem]

/-- Univariate inclusion `I.map PowerSeries.C ≤ I.powerSeriesCoeff`. -/
theorem map_powerSeries_C_le_powerSeriesCoeff (I : Ideal R) :
    I.map PowerSeries.C ≤ I.powerSeriesCoeff := by
  rw [powerSeriesCoeff_eq_mvPowerSeries]; exact map_mvPowerSeries_C_le_mvPowerSeriesCoeff Unit I

/-- Contracting `I.mvPowerSeriesCoeff σ` along `MvPowerSeries.C` recovers `I`. -/
@[simp] theorem comap_mvPowerSeries_C_mvPowerSeriesCoeff (σ : Type*) (I : Ideal R) :
    (I.mvPowerSeriesCoeff σ).comap (MvPowerSeries.C (σ := σ)) = I :=
  le_antisymm (fun r hr ↦ by simpa using hr 0)
    (Ideal.map_le_iff_le_comap.mp (map_mvPowerSeries_C_le_mvPowerSeriesCoeff σ I))

/-- Projecting `I.mvPowerSeriesCoeff σ` along `MvPowerSeries.constantCoeff` recovers `I`. -/
@[simp] theorem map_constantCoeff_mvPowerSeriesCoeff (σ : Type*) (I : Ideal R) :
    (I.mvPowerSeriesCoeff σ).map (MvPowerSeries.constantCoeff (σ := σ)) = I :=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr fun f hf ↦ by
      rw [Ideal.mem_comap, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf 0)
    fun r hr ↦ MvPowerSeries.constantCoeff_C (σ := σ) r ▸ Ideal.mem_map_of_mem _
      (map_mvPowerSeries_C_le_mvPowerSeriesCoeff σ I (Ideal.mem_map_of_mem _ hr))

/-- Projecting `I.map MvPowerSeries.C` along `MvPowerSeries.constantCoeff` recovers `I`. -/
@[simp] theorem map_constantCoeff_map_mvPowerSeries_C (σ : Type*) (I : Ideal R) :
    (I.map (MvPowerSeries.C (σ := σ))).map (MvPowerSeries.constantCoeff (σ := σ)) = I := by
  rw [Ideal.map_map, MvPowerSeries.constantCoeff_comp_C, Ideal.map_id]

/-- Contracting `I.powerSeriesCoeff` along `PowerSeries.C` recovers `I`. -/
@[simp] theorem comap_powerSeries_C_powerSeriesCoeff (I : Ideal R) :
    I.powerSeriesCoeff.comap PowerSeries.C = I := by
  rw [powerSeriesCoeff_eq_mvPowerSeries]; exact comap_mvPowerSeries_C_mvPowerSeriesCoeff Unit I

/-- Contracting `I.map PowerSeries.C` along `PowerSeries.C` recovers `I`. -/
@[simp] theorem comap_powerSeries_C_map_C (I : Ideal R) :
    (I.map PowerSeries.C).comap PowerSeries.C = I := MvPowerSeries.comap_C_map_C I

/-- Projecting `I.powerSeriesCoeff` along `PowerSeries.constantCoeff` recovers `I`. -/
@[simp] theorem map_constantCoeff_powerSeriesCoeff (I : Ideal R) :
    I.powerSeriesCoeff.map PowerSeries.constantCoeff = I := by
  rw [powerSeriesCoeff_eq_mvPowerSeries]; exact map_constantCoeff_mvPowerSeriesCoeff Unit I

/-- Projecting `I.map PowerSeries.C` along `PowerSeries.constantCoeff` recovers `I`. -/
@[simp] theorem map_constantCoeff_map_powerSeries_C (I : Ideal R) :
    (I.map PowerSeries.C).map PowerSeries.constantCoeff = I :=
  map_constantCoeff_map_mvPowerSeries_C Unit I

@[simp] theorem mvPowerSeriesCoeff_le_iff {I J : Ideal R} :
    I.mvPowerSeriesCoeff σ ≤ J.mvPowerSeriesCoeff σ ↔ I ≤ J :=
  ⟨fun h ↦ by simpa using comap_mono (f := MvPowerSeries.C (σ := σ)) h, fun h _ hf m ↦ h (hf m)⟩

@[simp] theorem map_mvPowerSeries_C_le_iff {I J : Ideal R} :
    I.map (MvPowerSeries.C (σ := σ)) ≤ J.map (MvPowerSeries.C (σ := σ)) ↔ I ≤ J :=
  ⟨fun h ↦ by simpa using comap_mono (f := MvPowerSeries.C (σ := σ)) h, Ideal.map_mono⟩

@[simp] theorem powerSeriesCoeff_le_iff {I J : Ideal R} :
    I.powerSeriesCoeff ≤ J.powerSeriesCoeff ↔ I ≤ J := by
  simp only [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_le_iff]

@[simp] theorem map_powerSeries_C_le_iff {I J : Ideal R} :
    I.map PowerSeries.C ≤ J.map PowerSeries.C ↔ I ≤ J := map_mvPowerSeries_C_le_iff (σ := Unit)
end LatticeLawsSemiring
/-- Order embedding `Ideal R ↪o Ideal (MvPowerSeries σ R)` sending `I ↦ I.mvPowerSeriesCoeff σ`. -/
def mvPowerSeriesCoeffOrderEmbedding (σ R : Type*) [CommSemiring R] :
    Ideal R ↪o Ideal (MvPowerSeries σ R) :=
  OrderEmbedding.ofMapLEIff (fun I ↦ I.mvPowerSeriesCoeff σ) fun _ _ ↦ mvPowerSeriesCoeff_le_iff

/-- Definitional unfolding of `Ideal.mvPowerSeriesCoeffOrderEmbedding`. -/
theorem mvPowerSeriesCoeffOrderEmbedding_def (σ R : Type*) [CommSemiring R] :
    mvPowerSeriesCoeffOrderEmbedding σ R =
      .ofMapLEIff (fun I ↦ I.mvPowerSeriesCoeff σ) (fun _ _ ↦ mvPowerSeriesCoeff_le_iff) := rfl

/-- Order embedding `Ideal R ↪o Ideal (MvPowerSeries σ R)` sending `I ↦ I.map MvPowerSeries.C`. -/
def mapMvPowerSeriesCOrderEmbedding (σ R : Type*) [CommSemiring R] :
    Ideal R ↪o Ideal (MvPowerSeries σ R) :=
  .ofMapLEIff (Ideal.map (MvPowerSeries.C (σ := σ))) fun _ _ ↦ map_mvPowerSeries_C_le_iff

/-- Definitional unfolding of `Ideal.mapMvPowerSeriesCOrderEmbedding`. -/
theorem mapMvPowerSeriesCOrderEmbedding_def (σ R : Type*) [CommSemiring R] :
    mapMvPowerSeriesCOrderEmbedding σ R =
      .ofMapLEIff (Ideal.map (MvPowerSeries.C (σ := σ))) fun _ _ ↦ map_mvPowerSeries_C_le_iff := rfl

/-- Order embedding `Ideal R ↪o Ideal R⟦X⟧` sending `I ↦ I.powerSeriesCoeff`. -/
def powerSeriesCoeffOrderEmbedding (R : Type*) [CommSemiring R] : Ideal R ↪o Ideal R⟦X⟧ :=
  OrderEmbedding.ofMapLEIff (fun I ↦ I.powerSeriesCoeff) fun _ _ ↦ powerSeriesCoeff_le_iff

/-- Definitional unfolding of `Ideal.powerSeriesCoeffOrderEmbedding`. -/
theorem powerSeriesCoeffOrderEmbedding_def (R : Type*) [CommSemiring R] :
    powerSeriesCoeffOrderEmbedding R =
      .ofMapLEIff (fun I ↦ I.powerSeriesCoeff) fun _ _ ↦ powerSeriesCoeff_le_iff := rfl

/-- Order embedding `Ideal R ↪o Ideal R⟦X⟧` sending `I ↦ I.map PowerSeries.C`. -/
def mapPowerSeriesCOrderEmbedding (R : Type*) [CommSemiring R] : Ideal R ↪o Ideal R⟦X⟧ :=
  OrderEmbedding.ofMapLEIff (Ideal.map PowerSeries.C) fun _ _ ↦ map_powerSeries_C_le_iff

/-- Definitional unfolding of `Ideal.mapPowerSeriesCOrderEmbedding`. -/
theorem mapPowerSeriesCOrderEmbedding_def (R : Type*) [CommSemiring R] :
    mapPowerSeriesCOrderEmbedding R =
      .ofMapLEIff (Ideal.map PowerSeries.C) fun _ _ ↦ map_powerSeries_C_le_iff := rfl
section InfColonFG
variable {σ R : Type*} [CommSemiring R]
@[simp, grind =] theorem mvPowerSeriesCoeffOrderEmbedding_apply (I : Ideal R) :
    mvPowerSeriesCoeffOrderEmbedding σ R I = I.mvPowerSeriesCoeff σ := rfl

@[simp, grind =] theorem mapMvPowerSeriesCOrderEmbedding_apply (I : Ideal R) :
    mapMvPowerSeriesCOrderEmbedding σ R I = I.map (MvPowerSeries.C (σ := σ)) := rfl

@[simp, grind =] theorem powerSeriesCoeffOrderEmbedding_apply (I : Ideal R) :
    powerSeriesCoeffOrderEmbedding R I = I.powerSeriesCoeff := rfl

@[simp, grind =] theorem mapPowerSeriesCOrderEmbedding_apply (I : Ideal R) :
    mapPowerSeriesCOrderEmbedding R I = I.map PowerSeries.C := rfl

/-- Coefficientwise power series ideals commute unconditionally with binary intersections. -/
@[simp] theorem mvPowerSeriesCoeff_inf (σ : Type*) (I J : Ideal R) :
    (I ⊓ J).mvPowerSeriesCoeff σ = I.mvPowerSeriesCoeff σ ⊓ J.mvPowerSeriesCoeff σ := by
  ext f; simp [forall_and]

/-- Coefficientwise power series ideals commute unconditionally with indexed infima. -/
@[simp] theorem mvPowerSeriesCoeff_iInf {ι : Sort*} (σ : Type*) (I : ι → Ideal R) :
    (⨅ i, I i).mvPowerSeriesCoeff σ = ⨅ i, (I i).mvPowerSeriesCoeff σ := by
  ext f; simp only [mem_mvPowerSeriesCoeff_iff, Submodule.mem_iInf]; exact forall_comm

/-- Coefficientwise power series ideals commute unconditionally with set infima. -/
@[simp] theorem mvPowerSeriesCoeff_sInf (σ : Type*) (S : Set (Ideal R)) :
    (sInf S).mvPowerSeriesCoeff σ = sInf ((fun I : Ideal R ↦ I.mvPowerSeriesCoeff σ) '' S) := by
  rw [sInf_eq_iInf, mvPowerSeriesCoeff_iInf, sInf_image]; simp only [mvPowerSeriesCoeff_iInf]

/-- Univariate coefficientwise ideals commute unconditionally with binary intersections. -/
@[simp] theorem powerSeriesCoeff_inf (I J : Ideal R) :
    (I ⊓ J).powerSeriesCoeff = I.powerSeriesCoeff ⊓ J.powerSeriesCoeff := by
  simp only [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_inf]

/-- Univariate coefficientwise ideals commute unconditionally with indexed infima. -/
@[simp] theorem powerSeriesCoeff_iInf {ι : Sort*} (I : ι → Ideal R) :
    (⨅ i, I i).powerSeriesCoeff = ⨅ i, (I i).powerSeriesCoeff := by
  simp only [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_iInf]

/-- Univariate coefficientwise ideals commute unconditionally with set infima. -/
@[simp] theorem powerSeriesCoeff_sInf (S : Set (Ideal R)) :
    (sInf S).powerSeriesCoeff = sInf (Ideal.powerSeriesCoeff '' S) := by
  rw [sInf_eq_iInf, powerSeriesCoeff_iInf, sInf_image]; simp only [powerSeriesCoeff_iInf]

/-- For `J.FG`, `(I : J).mvPowerSeriesCoeff σ = (I.mvPowerSeriesCoeff σ : J.map C)`. -/
theorem mvPowerSeriesCoeff_colon_of_fg (σ : Type*) (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.colon (J : Set R)).mvPowerSeriesCoeff σ =
      (I.mvPowerSeriesCoeff σ).colon
        (J.map (MvPowerSeries.C (σ := σ)) : Set (MvPowerSeries σ R)) := by
  obtain ⟨S, hS⟩ := hJ
  have hmap : J.map (MvPowerSeries.C (σ := σ)) =
      Ideal.span ((MvPowerSeries.C (σ := σ)) '' (S : Set R)) := by rw [← hS, Ideal.map_span]
  rw [hmap, Submodule.colon_span]; ext f
  simp only [mem_mvPowerSeriesCoeff_iff, Submodule.mem_colon, Set.forall_mem_image, smul_eq_mul]
  refine ⟨fun h b hb m ↦ ?_, fun h m j hj ↦ ?_⟩
  · rw [mul_comm, MvPowerSeries.coeff_C_mul, mul_comm]
    exact h m b (hS ▸ Ideal.subset_span hb)
  · rw [← hS] at hj
    refine Submodule.span_induction (fun b hb ↦ ?_) (by rw [mul_zero]; exact I.zero_mem)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact I.add_mem ha hb)
      (fun r a _ ha ↦ by
        rw [smul_eq_mul, ← mul_assoc, mul_comm (MvPowerSeries.coeff m f) r, mul_assoc]
        exact I.mul_mem_left r ha) hj
    have hbm := h hb m; rwa [mul_comm, MvPowerSeries.coeff_C_mul, mul_comm] at hbm

/-- Univariate finitely generated colon commutation for `Ideal.powerSeriesCoeff`. -/
theorem powerSeriesCoeff_colon_of_fg (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.colon (J : Set R)).powerSeriesCoeff =
      I.powerSeriesCoeff.colon (J.map PowerSeries.C : Set R⟦X⟧) := by
  simp only [powerSeriesCoeff_eq_mvPowerSeries, mvPowerSeriesCoeff_colon_of_fg Unit I hJ]; rfl

/-- If `I : Ideal R` is finitely generated, `I.map MvPowerSeries.C = I.mvPowerSeriesCoeff σ`. -/
theorem map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg (σ : Type*) {I : Ideal R} (hI : I.FG) :
    I.map (MvPowerSeries.C (σ := σ)) = I.mvPowerSeriesCoeff σ := by
  refine le_antisymm (map_mvPowerSeries_C_le_mvPowerSeriesCoeff σ I) fun f hf ↦ ?_
  obtain ⟨S, hS⟩ := hI
  have hmem_span (m : σ →₀ ℕ) : ∃ r : S → R,
      MvPowerSeries.coeff m f = ∑ a ∈ S.attach, r a * a.1 := by
    have hm : MvPowerSeries.coeff m f ∈ Submodule.span R (Set.range fun a : S ↦ a.1) := by
      have hrange : (Set.range fun a : S ↦ a.1) = (S : Set R) := by ext x; simp
      rw [hrange]; change MvPowerSeries.coeff m f ∈ Ideal.span (S : Set R)
      exact hS.symm ▸ hf m
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
    exact ⟨c, by simpa [Finsupp.sum_fintype, smul_eq_mul] using hc.symm⟩
  choose r hr using hmem_span
  let g : S → MvPowerSeries σ R := fun a m ↦ r m a
  have hsum : f = ∑ a ∈ S.attach, g a * MvPowerSeries.C a.1 := by
    ext m; simp only [map_sum, MvPowerSeries.coeff_mul_C]; exact hr m
  rw [← hS, hsum]
  exact Ideal.sum_mem _ fun a _ ↦
    Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span a.2))

/-- Univariate FG equality: `I.map PowerSeries.C = I.powerSeriesCoeff` when `I.FG`. -/
theorem map_powerSeries_C_eq_powerSeriesCoeff_of_fg {I : Ideal R} (hI : I.FG) :
    I.map PowerSeries.C = I.powerSeriesCoeff :=
  (powerSeriesCoeff_eq_mvPowerSeries I).symm ▸
    map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg Unit hI

/-- When `σ` is empty, `I.map MvPowerSeries.C = I.mvPowerSeriesCoeff σ` for every ideal `I`. -/
theorem map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isEmpty (σ : Type*) [IsEmpty σ]
    (I : Ideal R) : I.map (MvPowerSeries.C (σ := σ)) = I.mvPowerSeriesCoeff σ := by
  refine le_antisymm (map_mvPowerSeries_C_le_mvPowerSeriesCoeff σ I) fun f hf ↦ ?_
  have hfC : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
    ext m; rw [Subsingleton.elim m 0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C]
  rw [hfC, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Ideal.mem_map_of_mem _ (hf 0)
end InfColonFG
end Ideal

/-! ### 3. Quotient Ring Equivalences and Infinite-Generation Separation -/
namespace MvPowerSeries
section QuotientEquiv
variable {σ R : Type*} [CommRing R]
/-- Ring isomorphism `(MvPowerSeries σ R ⧸ I.mvPowerSeriesCoeff σ) ≃+* MvPowerSeries σ (R ⧸ I)`. -/
def quotientCoeffIdealRingEquiv (σ : Type*) (I : Ideal R) :
    (MvPowerSeries σ R ⧸ I.mvPowerSeriesCoeff σ) ≃+* MvPowerSeries σ (R ⧸ I) :=
  { Ideal.Quotient.lift (I.mvPowerSeriesCoeff σ)
      (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk I))
      (fun _ hf ↦ RingHom.mem_ker.mp ((I.mvPowerSeriesCoeff_eq_ker_map σ) ▸ hf)) with
    invFun := fun g ↦ Ideal.Quotient.mk (I.mvPowerSeriesCoeff σ)
      (fun m ↦ Function.surjInv (Ideal.Quotient.mk_surjective (I := I)) (coeff m g) :
        MvPowerSeries σ R)
    left_inv := fun x ↦ Submodule.Quotient.induction_on _ x fun f ↦
      Ideal.Quotient.eq.mpr <| Ideal.mem_mvPowerSeriesCoeff_iff.mpr fun m ↦
        Ideal.Quotient.eq_zero_iff_mem.mp <| by
          change Ideal.Quotient.mk I (Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
            (coeff m (MvPowerSeries.map (Ideal.Quotient.mk I) f)) - coeff m f) = 0
          rw [map_sub, sub_eq_zero, Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := I)),
            coeff_map]
    right_inv := fun g ↦ MvPowerSeries.ext fun m ↦
      Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := I)) (coeff m g) }

/-- `Ideal.Quotient.lift` formula for `MvPowerSeries.quotientCoeffIdealRingEquiv`. -/
theorem quotientCoeffIdealRingEquiv_def (σ : Type*) (I : Ideal R) :
    (quotientCoeffIdealRingEquiv σ I).toRingHom =
      Ideal.Quotient.lift (I.mvPowerSeriesCoeff σ)
        (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk I))
        (fun _ hf ↦ RingHom.mem_ker.mp ((I.mvPowerSeriesCoeff_eq_ker_map σ) ▸ hf)) := rfl

@[simp, grind =] theorem quotientCoeffIdealRingEquiv_mk (I : Ideal R) (f : MvPowerSeries σ R) :
    quotientCoeffIdealRingEquiv σ I (Ideal.Quotient.mk (I.mvPowerSeriesCoeff σ) f) =
      f.map (Ideal.Quotient.mk I) := rfl

@[simp, grind =] theorem quotientCoeffIdealRingEquiv_symm_map_mk (I : Ideal R)
    (f : MvPowerSeries σ R) :
    (quotientCoeffIdealRingEquiv σ I).symm (f.map (Ideal.Quotient.mk I)) =
      Ideal.Quotient.mk (I.mvPowerSeriesCoeff σ) f :=
  (quotientCoeffIdealRingEquiv σ I).symm_apply_eq.mpr rfl

/-- When `I.FG`, `(MvPowerSeries σ R ⧸ I.map C) ≃+* MvPowerSeries σ (R ⧸ I)`, forgetting the
`R`-algebra structure of `MvPowerSeries.quotientMapCAlgEquiv`. -/
def quotientMapCRingEquivOfFG (σ : Type*) {I : Ideal R} (hI : I.FG) :
    (MvPowerSeries σ R ⧸ I.map (C (σ := σ))) ≃+* MvPowerSeries σ (R ⧸ I) :=
  (quotientMapCAlgEquiv σ hI).toRingEquiv

/-- Definitional expansion of `MvPowerSeries.quotientMapCRingEquivOfFG`. -/
theorem quotientMapCRingEquivOfFG_def (σ : Type*) {I : Ideal R} (hI : I.FG) :
    quotientMapCRingEquivOfFG σ hI = (quotientMapCAlgEquiv σ hI).toRingEquiv := rfl

@[simp, grind =] theorem quotientMapCRingEquivOfFG_mk {I : Ideal R} (hI : I.FG)
    (f : MvPowerSeries σ R) :
    quotientMapCRingEquivOfFG σ hI (Ideal.Quotient.mk (I.map (C (σ := σ))) f) =
      f.map (Ideal.Quotient.mk I) := quotientMapCAlgEquiv_mk hI f
end QuotientEquiv
end MvPowerSeries
namespace PowerSeries
section QuotientEquiv
variable {R : Type*} [CommRing R]
/-- Canonical ring isomorphism `(R⟦X⟧ ⧸ I.powerSeriesCoeff) ≃+* (R ⧸ I)⟦X⟧` for `I : Ideal R`. -/
def quotientCoeffIdealRingEquiv (I : Ideal R) : (R⟦X⟧ ⧸ I.powerSeriesCoeff) ≃+* (R ⧸ I)⟦X⟧ :=
  (Ideal.quotEquivOfEq (Ideal.powerSeriesCoeff_eq_mvPowerSeries I)).trans
    (MvPowerSeries.quotientCoeffIdealRingEquiv Unit I)

/-- Definitional expansion of `PowerSeries.quotientCoeffIdealRingEquiv`. -/
theorem quotientCoeffIdealRingEquiv_def (I : Ideal R) :
    quotientCoeffIdealRingEquiv I = (Ideal.quotEquivOfEq
      (Ideal.powerSeriesCoeff_eq_mvPowerSeries I)).trans
      (MvPowerSeries.quotientCoeffIdealRingEquiv Unit I) := rfl

@[simp, grind =] theorem quotientCoeffIdealRingEquiv_mk (I : Ideal R) (f : R⟦X⟧) :
    quotientCoeffIdealRingEquiv I (Ideal.Quotient.mk I.powerSeriesCoeff f) =
      f.map (Ideal.Quotient.mk I) := rfl

@[simp, grind =] theorem quotientCoeffIdealRingEquiv_symm_map_mk (I : Ideal R) (f : R⟦X⟧) :
    (quotientCoeffIdealRingEquiv I).symm (f.map (Ideal.Quotient.mk I)) =
      Ideal.Quotient.mk I.powerSeriesCoeff f :=
  (quotientCoeffIdealRingEquiv I).symm_apply_eq.mpr rfl

/-- When `I : Ideal R` is finitely generated, `(R⟦X⟧ ⧸ I.map C) ≃+* (R ⧸ I)⟦X⟧`, specializing
`MvPowerSeries.quotientMapCAlgEquiv`. -/
def quotientMapCRingEquivOfFG {I : Ideal R} (hI : I.FG) : (R⟦X⟧ ⧸ I.map C) ≃+* (R ⧸ I)⟦X⟧ :=
  (MvPowerSeries.quotientMapCAlgEquiv Unit hI).toRingEquiv

/-- Definitional expansion of `PowerSeries.quotientMapCRingEquivOfFG`. -/
theorem quotientMapCRingEquivOfFG_def {I : Ideal R} (hI : I.FG) :
    quotientMapCRingEquivOfFG hI = (MvPowerSeries.quotientMapCAlgEquiv Unit hI).toRingEquiv := rfl

@[simp, grind =] theorem quotientMapCRingEquivOfFG_mk {I : Ideal R} (hI : I.FG) (f : R⟦X⟧) :
    quotientMapCRingEquivOfFG hI (Ideal.Quotient.mk (I.map C) f) =
      f.map (Ideal.Quotient.mk I) := MvPowerSeries.quotientMapCAlgEquiv_mk hI f
end QuotientEquiv
section InfiniteGenSeparation
/-- The infinitely generated ideal `(Y_0, Y_1, …)` of `MvPolynomial ℕ ℚ`. -/
def infVarsIdeal : Ideal (MvPolynomial ℕ ℚ) :=
  Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))

/-- Definitional expansion of `PowerSeries.infVarsIdeal`. -/
theorem infVarsIdeal_def :
    infVarsIdeal = Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) := rfl

/-- The formal power series `∑_{n ≥ 0} Y_n X^n` in `(MvPolynomial ℕ ℚ)⟦X⟧`. -/
def diagVarSeries : (MvPolynomial ℕ ℚ)⟦X⟧ := mk fun n ↦ MvPolynomial.X n

/-- Definitional expansion of `PowerSeries.diagVarSeries`. -/
theorem diagVarSeries_def :
    diagVarSeries = (mk fun n ↦ MvPolynomial.X n : (MvPolynomial ℕ ℚ)⟦X⟧) := rfl

@[simp, grind =] theorem coeff_diagVarSeries (n : ℕ) :
    coeff n diagVarSeries = (MvPolynomial.X n : MvPolynomial ℕ ℚ) := coeff_mk n _

/-- `diagVarSeries` belongs to `infVarsIdeal.powerSeriesCoeff`. -/
theorem diagVarSeries_mem_powerSeriesCoeff : diagVarSeries ∈ infVarsIdeal.powerSeriesCoeff :=
  Ideal.mem_powerSeriesCoeff_iff.mpr fun n ↦ coeff_diagVarSeries n ▸ Ideal.subset_span ⟨n, rfl⟩

/-- `diagVarSeries` does not belong to `infVarsIdeal.map PowerSeries.C`. -/
theorem diagVarSeries_notMem_map_C : diagVarSeries ∉ infVarsIdeal.map C := by
  intro hmem; rw [infVarsIdeal_def, Ideal.map_span, ← Set.range_comp] at hmem
  obtain ⟨s, hs_sub, hmem_s⟩ := Submodule.mem_span_finite_of_mem_span hmem
  have hs_idx : ∀ g ∈ s, ∃ i : ℕ, C (MvPolynomial.X i : MvPolynomial ℕ ℚ) = g :=
    fun g hg ↦ hs_sub hg
  choose idx hidx using hs_idx
  let N : ℕ := s.attach.sup (fun g ↦ idx g.1 g.2) + 1
  let evN : MvPolynomial ℕ ℚ →+* ℚ :=
    (MvPolynomial.aeval (fun i : ℕ ↦ if i = N then (1 : ℚ) else 0)).toRingHom
  have hle : Ideal.span (s : Set (MvPolynomial ℕ ℚ)⟦X⟧) ≤ (RingHom.ker evN).powerSeriesCoeff := by
    refine Ideal.span_le.mpr fun g hg ↦ ?_; rw [← hidx g hg]
    refine Ideal.map_powerSeries_C_le_powerSeriesCoeff _ (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    have hsup : idx g hg ≤ s.attach.sup (fun x ↦ idx x.1 x.2) :=
      Finset.le_sup (f := fun x : s ↦ idx x.1 x.2) (Finset.mem_attach s ⟨g, hg⟩)
    have hne : idx g hg ≠ N := by omega
    simp [evN, hne]
  have hN : coeff N diagVarSeries ∈ RingHom.ker evN := hle hmem_s N
  rw [RingHom.mem_ker, coeff_diagVarSeries] at hN; simp [evN] at hN

/-- Strict separation `infVarsIdeal.map C < infVarsIdeal.powerSeriesCoeff`. -/
theorem map_C_infVarsIdeal_lt_powerSeriesCoeff :
    infVarsIdeal.map C < infVarsIdeal.powerSeriesCoeff :=
  lt_of_le_of_ne (Ideal.map_powerSeries_C_le_powerSeriesCoeff infVarsIdeal) fun heq ↦
    diagVarSeries_notMem_map_C (heq ▸ diagVarSeries_mem_powerSeriesCoeff)
end InfiniteGenSeparation
end PowerSeries

/-! ### 4. Faithful Flatness over Noetherian Commutative Rings -/
namespace PowerSeries
section FaithfulFlatness
variable {R : Type*} [CommRing R] [IsNoetherianRing R]
/-- Over a Noetherian commutative ring `R`, `R⟦X⟧` is a flat `R`-module. -/
instance instFlatOfIsNoetherianRing : Module.Flat R R⟦X⟧ :=
  MvPowerSeries.flat_of_isNoetherianRing Unit R

/-- Over a Noetherian commutative ring `R`, `R⟦X⟧` is a faithfully flat `R`-algebra. -/
instance instFaithfullyFlatOfIsNoetherianRing : Module.FaithfullyFlat R R⟦X⟧ :=
  MvPowerSeries.faithfullyFlat_of_isNoetherianRing Unit R
end FaithfulFlatness
end PowerSeries
namespace Ideal
section NoetherianExtensionLaws
variable {σ R : Type*} [CommRing R] [IsNoetherianRing R]
/-- Over a Noetherian commutative ring `R`, `I.map MvPowerSeries.C = I.mvPowerSeriesCoeff σ`. -/
theorem map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isNoetherianRing (σ : Type*) (I : Ideal R) :
    I.map (MvPowerSeries.C (σ := σ)) = I.mvPowerSeriesCoeff σ :=
  map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg σ (IsNoetherian.noetherian I)

/-- Over a Noetherian ring `R`, `(I ⊓ J).map MvPowerSeries.C = I.map C ⊓ J.map C`. -/
theorem map_mvPowerSeries_C_inf_of_isNoetherianRing (σ : Type*) (I J : Ideal R) :
    (I ⊓ J).map (MvPowerSeries.C (σ := σ)) =
      I.map (MvPowerSeries.C (σ := σ)) ⊓ J.map (MvPowerSeries.C (σ := σ)) := by
  simp [map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isNoetherianRing]

/-- Over a Noetherian ring `R`, `(I : J).map MvPowerSeries.C = (I.map C : J.map C)`. -/
theorem map_mvPowerSeries_C_colon_of_isNoetherianRing (σ : Type*) (I J : Ideal R) :
    (I.colon (J : Set R)).map (MvPowerSeries.C (σ := σ)) = (I.map (MvPowerSeries.C (σ := σ))).colon
      (J.map (MvPowerSeries.C (σ := σ)) : Set (MvPowerSeries σ R)) := by
  simp only [map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isNoetherianRing σ I,
    map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isNoetherianRing σ (I.colon _),
    mvPowerSeriesCoeff_colon_of_fg σ I (IsNoetherian.noetherian J)]

/-- Univariate Noetherian intersection commutation: `(I ⊓ J).map C = I.map C ⊓ J.map C`. -/
theorem map_powerSeries_C_inf_of_isNoetherianRing (I J : Ideal R) :
    (I ⊓ J).map PowerSeries.C = I.map PowerSeries.C ⊓ J.map PowerSeries.C :=
  map_mvPowerSeries_C_inf_of_isNoetherianRing Unit I J

/-- Univariate Noetherian colon commutation: `(I : J).map C = (I.map C : J.map C)`. -/
theorem map_powerSeries_C_colon_of_isNoetherianRing (I J : Ideal R) :
    (I.colon (J : Set R)).map PowerSeries.C =
      (I.map PowerSeries.C).colon (J.map PowerSeries.C : Set R⟦X⟧) :=
  map_mvPowerSeries_C_colon_of_isNoetherianRing Unit I J
end NoetherianExtensionLaws

/-! ### 5. Nilpotent Ideals, Nilradicals, and Unbounded-Nilpotency Separation -/
section NilpotentIdealsSemiring
variable {σ R : Type*} [CommSemiring R]
/-- Powers satisfy `(I.mvPowerSeriesCoeff σ) ^ N ≤ (I ^ N).mvPowerSeriesCoeff σ`. -/
theorem mvPowerSeriesCoeff_pow_le (σ : Type*) (I : Ideal R) :
    ∀ N : ℕ, (I.mvPowerSeriesCoeff σ) ^ N ≤ (I ^ N).mvPowerSeriesCoeff σ
  | 0 => by simp
  | N + 1 => by
    rw [pow_succ, pow_succ, Ideal.mul_le]
    exact fun _ hf _ hg ↦
      MvPowerSeries.coeff_mul_mem_ideal_mul_ideal (mvPowerSeriesCoeff_pow_le σ I N hf) hg

/-- If `I ^ N = ⊥` in `R`, then `(I.mvPowerSeriesCoeff σ) ^ N = ⊥` in `MvPowerSeries σ R`. -/
theorem mvPowerSeriesCoeff_pow_eq_bot_of_pow_eq_bot (σ : Type*) {I : Ideal R} {N : ℕ}
    (hI : I ^ N = ⊥) : (I.mvPowerSeriesCoeff σ) ^ N = ⊥ :=
  le_bot_iff.mp ((mvPowerSeriesCoeff_pow_le σ I N).trans (by rw [hI, mvPowerSeriesCoeff_bot]))

/-- If `I : Ideal R` is nilpotent, then `I.mvPowerSeriesCoeff σ` is nilpotent. -/
theorem isNilpotent_mvPowerSeriesCoeff_of_isNilpotent (σ : Type*) {I : Ideal R}
    (hI : IsNilpotent I) : IsNilpotent (I.mvPowerSeriesCoeff σ) := by
  obtain ⟨N, hN⟩ := hI; rw [Ideal.zero_eq_bot] at hN
  exact ⟨N, by rw [Ideal.zero_eq_bot]; exact mvPowerSeriesCoeff_pow_eq_bot_of_pow_eq_bot σ hN⟩

/-- If `I.FG` and `I ≤ nilradical R`, then `I.map MvPowerSeries.C` is nilpotent. -/
theorem isNilpotent_map_mvPowerSeries_C_of_fg_of_le_nilradical (σ : Type*) {I : Ideal R}
    (hI : I.FG) (hle : I ≤ nilradical R) : IsNilpotent (I.map (MvPowerSeries.C (σ := σ))) := by
  rw [map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg σ hI]
  exact isNilpotent_mvPowerSeriesCoeff_of_isNilpotent σ (hI.isNilpotent_iff_le_nilradical.mpr hle)
end NilpotentIdealsSemiring
end Ideal
namespace MvPowerSeries
section Nilradical
/-- `nilradical (MvPowerSeries σ R) ≤ (nilradical R).mvPowerSeriesCoeff σ`. -/
theorem nilradical_le_mvPowerSeriesCoeff (σ R : Type*) [CommRing R] :
    nilradical (MvPowerSeries σ R) ≤ (nilradical R).mvPowerSeriesCoeff σ :=
  fun _ hf m ↦ mem_nilradical.mpr (coeff_isNilpotent_of_isNilpotent (mem_nilradical.mp hf) m)

/-- Under `IsNilpotent (nilradical R)`, `nilradical` commutes with `mvPowerSeriesCoeff σ`. -/
theorem nilradical_eq_mvPowerSeriesCoeff_of_isNilpotent (σ : Type*) {R : Type*} [CommRing R]
    (h : IsNilpotent (nilradical R)) :
    nilradical (MvPowerSeries σ R) = (nilradical R).mvPowerSeriesCoeff σ := by
  refine le_antisymm (nilradical_le_mvPowerSeriesCoeff σ R) ?_
  obtain ⟨N, hN⟩ := Ideal.isNilpotent_mvPowerSeriesCoeff_of_isNilpotent σ h
  rw [Ideal.zero_eq_bot] at hN
  exact fun f hf ↦ mem_nilradical.mpr ⟨N, Ideal.mem_bot.mp (hN ▸ Ideal.pow_mem_pow hf N)⟩

/-- When `(nilradical R).FG`, `nilradical (MvPowerSeries σ R) = (nilradical R).map C`. -/
theorem nilradical_eq_map_C_of_fg (σ : Type*) {R : Type*} [CommRing R] (h : (nilradical R).FG) :
    nilradical (MvPowerSeries σ R) = (nilradical R).map (C (σ := σ)) := by
  rw [Ideal.map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg σ h]
  exact nilradical_eq_mvPowerSeriesCoeff_of_isNilpotent σ
    (h.isNilpotent_iff_le_nilradical.mpr le_rfl)

/-- Over a Noetherian ring `R`, `nilradical` commutes with `Ideal.mvPowerSeriesCoeff σ`. -/
theorem nilradical_eq_mvPowerSeriesCoeff (σ R : Type*) [CommRing R] [IsNoetherianRing R] :
    nilradical (MvPowerSeries σ R) = (nilradical R).mvPowerSeriesCoeff σ :=
  Ideal.ext fun _ ↦ mem_nilradical_iff_forall_coeff
end Nilradical
end MvPowerSeries
namespace PowerSeries
section Nilradical
/-- Univariate nilradical inclusion: `nilradical R⟦X⟧ ≤ (nilradical R).powerSeriesCoeff`. -/
theorem nilradical_le_powerSeriesCoeff (R : Type*) [CommRing R] :
    nilradical R⟦X⟧ ≤ (nilradical R).powerSeriesCoeff := by
  rw [Ideal.powerSeriesCoeff_eq_mvPowerSeries]
  exact MvPowerSeries.nilradical_le_mvPowerSeriesCoeff Unit R

/-- Over a Noetherian commutative ring `R`, `nilradical R⟦X⟧ = (nilradical R).powerSeriesCoeff`. -/
theorem nilradical_eq_powerSeriesCoeff (R : Type*) [CommRing R] [IsNoetherianRing R] :
    nilradical R⟦X⟧ = (nilradical R).powerSeriesCoeff := by
  rw [Ideal.powerSeriesCoeff_eq_mvPowerSeries]
  exact MvPowerSeries.nilradical_eq_mvPowerSeriesCoeff Unit R

/-- Over a Noetherian commutative ring `R`, `nilradical R⟦X⟧ = (nilradical R).map PowerSeries.C`. -/
theorem nilradical_eq_map_C (R : Type*) [CommRing R] [IsNoetherianRing R] :
    nilradical R⟦X⟧ = (nilradical R).map C := MvPowerSeries.nilradical_eq_map_C
end Nilradical
end PowerSeries
namespace Ring
section UnboundedNilpotencySeparation
open SquareZeroSubsetAlg
private lemma coeff_mul_basisElem_singleton_of_notMem {R : Type*} [CommRing R]
    (x : SquareZeroSubsetAlg R) (n : ℕ) (S : Finset ℕ) (hn : n ∉ S) :
    coeff S (x * basisElem {n}) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmul_eq : Ideal.Quotient.mk (squareZeroVarsIdeal R) p * basisElem {n} =
      mkAlgHom (p * MvPolynomial.X n) := by rw [basisElem_def, Finset.prod_singleton, map_mul]; rfl
  rw [hmul_eq, coeff_mkAlgHom, MvPolynomial.coeff_mul]
  have hn0 : subsetExp S n = 0 := by simp [hn]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have hsum := congr_arg (fun d : ℕ →₀ ℕ ↦ d n) (Finset.mem_antidiagonal.mp huv)
  rw [Finsupp.add_apply, hn0] at hsum; have huv2 : uv.2 n = 0 := by omega
  have hx0 : (MvPolynomial.X n : MvPolynomial ℕ R).coeff uv.2 = 0 := by
    rw [MvPolynomial.coeff_X]; exact ite_eq_right fun h ↦ by simp [← h] at huv2
  rw [hx0, mul_zero]

private lemma support_coeff_fieldsGeneratingSeries_pow {R : Type*} [CommRing R] :
    ∀ (k m : ℕ) (S : Finset ℕ),
      coeff S (PowerSeries.coeff m (fieldsGeneratingSeries R ^ k)) ≠ 0 →
        S.card = k ∧ ∑ x ∈ S, x = m
  | 0, m, S, h => by
    rw [pow_zero, PowerSeries.coeff_one] at h; split_ifs at h with hm0
    · subst hm0; rw [← basisElem_empty, coeff_basisElem] at h
      split_ifs at h with hS; · subst hS; simp
      · exact absurd rfl h
    · rw [map_zero] at h; exact absurd rfl h
  | k + 1, m, S, h => by
    rw [pow_succ, PowerSeries.coeff_mul, map_sum] at h
    obtain ⟨uv, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [coeff_fieldsGeneratingSeries] at hterm; by_cases hnS : uv.2 ∈ S
    · rw [← Finset.insert_erase hnS,
        coeff_insert_mul_basisElem_singleton _ uv.2 _ (Finset.notMem_erase _ _)] at hterm
      obtain ⟨hcard, hsum⟩ := support_coeff_fieldsGeneratingSeries_pow k uv.1 (S.erase uv.2) hterm
      have huv_sum : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
      have hS_sum := Finset.add_sum_erase S (fun x ↦ x) hnS
      exact ⟨by rw [← Finset.card_erase_add_one hnS, hcard], by omega⟩
    · exact absurd (coeff_mul_basisElem_singleton_of_notMem _ uv.2 S hnS) hterm

/-- `fieldsGeneratingSeries R ∈ (nilradical (SquareZeroSubsetAlg R)).powerSeriesCoeff`. -/
theorem fieldsGeneratingSeries_mem_powerSeriesCoeff_nilradical (R : Type*) [CommRing R] :
    fieldsGeneratingSeries R ∈ (nilradical (SquareZeroSubsetAlg R)).powerSeriesCoeff := by
  rw [Ideal.mem_powerSeriesCoeff_iff]; intro n; rw [coeff_fieldsGeneratingSeries]
  exact mem_nilradical.mpr ⟨2, basisElem_sq_of_nonempty (Finset.singleton_nonempty n)⟩

/-- For `S.card = k`, `coeff S (coeff (∑ x ∈ S, x) (fieldsGeneratingSeries R ^ k)) = k!`. -/
theorem coeff_fieldsGeneratingSeries_pow_sum {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
      coeff S (PowerSeries.coeff (∑ x ∈ S, x) (fieldsGeneratingSeries R ^ k)) = k.factorial
  | 0, S, hS => by obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS; simp
  | k + 1, S, hS => by
    let M := ∑ x ∈ S, x
    change coeff S (PowerSeries.coeff M (fieldsGeneratingSeries R ^ (k + 1))) = (k + 1).factorial
    rw [pow_succ, PowerSeries.coeff_mul, map_sum]
    let g : ℕ → ℕ × ℕ := fun n ↦ (∑ x ∈ S.erase n, x, n)
    have hg_mem : ∀ n ∈ S, g n ∈ Finset.antidiagonal M := fun n hn ↦ by
      rw [Finset.mem_antidiagonal]
      have hsum := Finset.add_sum_erase S (fun x ↦ x) hn; dsimp [g, M]; omega
    have hg_inj : Set.InjOn g S := fun _ _ _ _ hab ↦ congr_arg Prod.snd hab
    have hzero_outside : ∀ uv ∈ Finset.antidiagonal M, uv ∉ S.image g →
        coeff S (PowerSeries.coeff uv.1 (fieldsGeneratingSeries R ^ k) *
          PowerSeries.coeff uv.2 (fieldsGeneratingSeries R)) = 0 := fun uv _ hnot ↦ by
      rw [coeff_fieldsGeneratingSeries]; by_cases hnS : uv.2 ∈ S
      · rw [← Finset.insert_erase hnS,
          coeff_insert_mul_basisElem_singleton _ uv.2 _ (Finset.notMem_erase _ _)]
        by_contra hne
        obtain ⟨_, hsum⟩ := support_coeff_fieldsGeneratingSeries_pow k uv.1 (S.erase uv.2) hne
        exact hnot (Finset.mem_image.mpr ⟨uv.2, hnS, Prod.ext hsum rfl⟩)
      · exact coeff_mul_basisElem_singleton_of_notMem _ uv.2 S hnS
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hg_mem) hzero_outside,
      Finset.sum_image hg_inj]
    have hterm_eq : ∀ n ∈ S,
        coeff S (PowerSeries.coeff (g n).1 (fieldsGeneratingSeries R ^ k) *
          PowerSeries.coeff (g n).2 (fieldsGeneratingSeries R)) = (k.factorial : R) := fun n hn ↦ by
      dsimp only [g]; rw [coeff_fieldsGeneratingSeries]
      have hins : insert n (S.erase n) = S := Finset.insert_erase hn; nth_rw 1 [← hins]
      rw [coeff_insert_mul_basisElem_singleton _ n (S.erase n) (Finset.notMem_erase _ _)]
      exact coeff_fieldsGeneratingSeries_pow_sum k (S.erase n)
        (by rw [Finset.card_erase_of_mem hn, hS, Nat.add_sub_cancel])
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, hS]; simp [Nat.factorial_succ, mul_comm]

/-- Over any characteristic-zero commutative ring `R`, `(fieldsGeneratingSeries R) ^ k ≠ 0`. -/
theorem fieldsGeneratingSeries_pow_ne_zero_of_charZero {R : Type*} [CommRing R] [CharZero R]
    (k : ℕ) : fieldsGeneratingSeries R ^ k ≠ 0 := fun hk ↦
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) <| by
    have hval := coeff_fieldsGeneratingSeries_pow_sum (R := R) k (.range k) (Finset.card_range k)
    rwa [hk, map_zero, map_zero, eq_comm] at hval

/-- Over a characteristic-zero commutative ring `R`, `¬ IsNilpotent (fieldsGeneratingSeries R)`. -/
theorem not_isNilpotent_fieldsGeneratingSeries_of_charZero {R : Type*} [CommRing R] [CharZero R] :
    ¬ IsNilpotent (fieldsGeneratingSeries R) :=
  fun ⟨k, hk⟩ ↦ fieldsGeneratingSeries_pow_ne_zero_of_charZero k hk

/-- Over `ℚ`, `fieldsGeneratingSeries ℚ` is not nilpotent in `(SquareZeroSubsetAlg ℚ)⟦X⟧`. -/
theorem not_isNilpotent_fieldsGeneratingSeries_rat : ¬ IsNilpotent (fieldsGeneratingSeries ℚ) :=
  not_isNilpotent_fieldsGeneratingSeries_of_charZero

/-- Over `SquareZeroSubsetAlg ℚ`, `nilradical R⟦X⟧ < (nilradical R).powerSeriesCoeff`. -/
theorem nilradical_lt_powerSeriesCoeff_squareZeroSubsetAlg_rat :
    nilradical (SquareZeroSubsetAlg ℚ)⟦X⟧ < (nilradical (SquareZeroSubsetAlg ℚ)).powerSeriesCoeff :=
  lt_of_le_of_ne (PowerSeries.nilradical_le_powerSeriesCoeff _) fun heq ↦
    not_isNilpotent_fieldsGeneratingSeries_rat
      (mem_nilradical.mp (heq.symm ▸ fieldsGeneratingSeries_mem_powerSeriesCoeff_nilradical ℚ))
end UnboundedNilpotencySeparation
end Ring

/-! ### 6. Prime Ideals, `P`-Primary Ideals, and Minimal Primary Decomposition -/
namespace Ideal
section PrimeAndPrimary
variable {σ R : Type*} [CommRing R]
/-- `(P.mvPowerSeriesCoeff σ).IsPrime ↔ P.IsPrime`. -/
@[simp] theorem isPrime_mvPowerSeriesCoeff_iff {P : Ideal R} :
    (P.mvPowerSeriesCoeff σ).IsPrime ↔ P.IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime, ← Ideal.Quotient.isDomain_iff_prime]
  refine ⟨fun h ↦ ?_, fun h ↦ (MvPowerSeries.quotientCoeffIdealRingEquiv σ P).toMulEquiv.isDomain _⟩
  have hdom : IsDomain (MvPowerSeries σ (R ⧸ P)) :=
    (MvPowerSeries.quotientCoeffIdealRingEquiv σ P).toMulEquiv.symm.isDomain _
  exact MvPowerSeries.isDomain_of_isDomain σ

/-- Univariate prime characterization: `P.powerSeriesCoeff.IsPrime ↔ P.IsPrime`. -/
@[simp] theorem isPrime_powerSeriesCoeff_iff {P : Ideal R} :
    P.powerSeriesCoeff.IsPrime ↔ P.IsPrime := by
  rw [powerSeriesCoeff_eq_mvPowerSeries, isPrime_mvPowerSeriesCoeff_iff]

/-- When `P : Ideal R` is finitely generated, `(P.map MvPowerSeries.C).IsPrime ↔ P.IsPrime`. -/
theorem isPrime_map_mvPowerSeries_C_iff_of_fg (σ : Type*) {P : Ideal R} (hP : P.FG) :
    (P.map (MvPowerSeries.C (σ := σ))).IsPrime ↔ P.IsPrime := by
  rw [map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg σ hP, isPrime_mvPowerSeriesCoeff_iff]

/-- Univariate FG prime characterization: `(P.map PowerSeries.C).IsPrime ↔ P.IsPrime`. -/
theorem isPrime_map_powerSeries_C_iff_of_fg {P : Ideal R} (hP : P.FG) :
    (P.map PowerSeries.C).IsPrime ↔ P.IsPrime := isPrime_map_mvPowerSeries_C_iff_of_fg Unit hP

/-- Under `P ^ N ≤ Q`, `Q.IsPPrimary P` lifts to `Q.mvPowerSeriesCoeff σ`. -/
theorem IsPPrimary.mvPowerSeriesCoeff_of_pow_le (σ : Type*) {Q P : Ideal R} (hQ : Q.IsPPrimary P)
    {N : ℕ} (hN : P ^ N ≤ Q) :
    (Q.mvPowerSeriesCoeff σ).IsPPrimary (P.mvPowerSeriesCoeff σ) := by
  have hPprime : P.IsPrime := hQ.isPrime
  have hPσ_prime : (P.mvPowerSeriesCoeff σ).IsPrime := isPrime_mvPowerSeriesCoeff_iff.mpr hPprime
  have hrad : (Q.mvPowerSeriesCoeff σ).radical = P.mvPowerSeriesCoeff σ :=
    le_antisymm (hPσ_prime.radical_le_iff.mpr fun _ hf m ↦ hQ.le (hf m)) fun h hh ↦
      Ideal.mem_radical_iff.mpr ⟨N, fun m ↦ hN (mvPowerSeriesCoeff_pow_le σ P N
        (Ideal.pow_mem_pow hh N) m)⟩
  refine isPPrimary_iff.mpr ⟨isPrimary_iff.mpr ⟨fun htop ↦ hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr
    (by simpa using (htop ▸ trivial : (1 : MvPowerSeries σ R) ∈ Q.mvPowerSeriesCoeff σ) 0)),
    fun {f g} hfg ↦ ?_⟩, hrad⟩
  rw [hrad, or_iff_not_imp_right]; intro hg m
  rw [mem_mvPowerSeriesCoeff_iff] at hg; push Not at hg; obtain ⟨m₀, hm₀⟩ := hg
  let A := R ⧸ Q; let π : R →+* A := Ideal.Quotient.mk Q; let p : Ideal A := P.map π
  have hp_prime : p.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hQ.le)
  have hp_pow : p ^ N = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact hN
  have hreg : p.primeCompl ≤ A⁰ := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrP : r ∉ P := fun hr ↦ hx (Ideal.mem_map_of_mem π hr)
    refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hrsQ : s * r ∈ Q := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hQ.mem_or_mem hrsQ).resolve_right hrP)
  let B := Localization.AtPrime p; let j : A →+* B := algebraMap A B
  have hj_inj : Function.Injective j := IsLocalization.injective B hreg
  have hmB_pow : (IsLocalRing.maximalIdeal B) ^ N = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, hp_pow, Ideal.map_bot]
  have hHaus : IsHausdorff (IsLocalRing.maximalIdeal B) B := ⟨fun x hx ↦ by
    have hxN := hx N; rwa [SModEq.zero, hmB_pow, Submodule.bot_smul, Submodule.mem_bot] at hxN⟩
  let φ : R →+* B := j.comp π
  have hg_top : (g.map φ).contentIdeal = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (MvPowerSeries.coeff_mem_contentIdeal (g.map φ) m₀) ?_
    rw [MvPowerSeries.coeff_map]
    have hnotp : π (MvPowerSeries.coeff m₀ g) ∈ p.primeCompl := fun hmem ↦ by
      change π (MvPowerSeries.coeff m₀ g) ∈ Ideal.map π P at hmem
      obtain ⟨r, hrP, hr_eq⟩ :=
        (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hmem
      have hsub : MvPowerSeries.coeff m₀ g - r ∈ Q :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hr_eq, sub_self])
      exact hm₀ (by simpa using P.add_mem hrP (hQ.le hsub))
    exact IsLocalization.map_units B ⟨π (MvPowerSeries.coeff m₀ g), hnotp⟩
  have hg_nzd := MvPowerSeries.mem_nonZeroDivisors_of_contentIdeal_eq_top_of_isHausdorff hg_top
  have hfgB : f.map φ * g.map φ = 0 := by
    rw [← map_mul]; ext d
    rw [MvPowerSeries.coeff_map, map_zero, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hfg d), map_zero]
  have hfB : f.map φ = 0 := (mem_nonZeroDivisors_iff_right.mp hg_nzd) (f.map φ) hfgB
  exact Ideal.Quotient.eq_zero_iff_mem.mp <|
    hj_inj (by simpa [φ, MvPowerSeries.coeff_map] using congr_arg (MvPowerSeries.coeff m) hfB)

/-- When `P.FG`, `Q.IsPPrimary P` lifts to `(Q.mvPowerSeriesCoeff σ).IsPPrimary`. -/
theorem IsPPrimary.mvPowerSeriesCoeff_of_fg (σ : Type*) {Q P : Ideal R} (hQ : Q.IsPPrimary P)
    (hP : P.FG) : (Q.mvPowerSeriesCoeff σ).IsPPrimary (P.mvPowerSeriesCoeff σ) := by
  obtain ⟨N, hN⟩ := exists_pow_le_of_le_radical_of_fg hQ.radical_eq.ge hP
  exact hQ.mvPowerSeriesCoeff_of_pow_le σ hN

/-- If `Q` is `P`-primary and `Q, P` are FG, `Q.map C` is `(P.map C)`-primary. -/
theorem IsPPrimary.map_mvPowerSeries_C_of_fg (σ : Type*) {Q P : Ideal R} (hQ : Q.IsPPrimary P)
    (hQfg : Q.FG) (hPfg : P.FG) :
    (Q.map (MvPowerSeries.C (σ := σ))).IsPPrimary (P.map (MvPowerSeries.C (σ := σ))) := by
  rw [map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg σ hQfg,
    map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_fg σ hPfg]
  exact hQ.mvPowerSeriesCoeff_of_fg σ hPfg

/-- Univariate primary extension under `P ^ N ≤ Q`. -/
theorem IsPPrimary.powerSeriesCoeff_of_pow_le {Q P : Ideal R} (hQ : Q.IsPPrimary P) {N : ℕ}
    (hN : P ^ N ≤ Q) : Q.powerSeriesCoeff.IsPPrimary P.powerSeriesCoeff := by
  simpa only [powerSeriesCoeff_eq_mvPowerSeries] using hQ.mvPowerSeriesCoeff_of_pow_le Unit hN

/-- Univariate primary extension when `P` is finitely generated. -/
theorem IsPPrimary.powerSeriesCoeff_of_fg {Q P : Ideal R} (hQ : Q.IsPPrimary P) (hP : P.FG) :
    Q.powerSeriesCoeff.IsPPrimary P.powerSeriesCoeff := by
  simpa only [powerSeriesCoeff_eq_mvPowerSeries] using hQ.mvPowerSeriesCoeff_of_fg Unit hP

/-- Univariate extended-ideal primary preservation when `Q` and `P` are finitely generated. -/
theorem IsPPrimary.map_powerSeries_C_of_fg {Q P : Ideal R} (hQ : Q.IsPPrimary P) (hQfg : Q.FG)
    (hPfg : P.FG) : (Q.map PowerSeries.C).IsPPrimary (P.map PowerSeries.C) :=
  hQ.map_mvPowerSeries_C_of_fg Unit hQfg hPfg
end PrimeAndPrimary
section NoetherianPrimaryDecomposition
variable {σ R : Type*} [CommRing R] [IsNoetherianRing R]
/-- Over a Noetherian ring `R`, `Q.IsPPrimary P` lifts to `Q.mvPowerSeriesCoeff σ`. -/
theorem IsPPrimary.mvPowerSeriesCoeff (σ : Type*) {Q P : Ideal R} (hQ : Q.IsPPrimary P) :
    (Q.mvPowerSeriesCoeff σ).IsPPrimary (P.mvPowerSeriesCoeff σ) :=
  hQ.mvPowerSeriesCoeff_of_fg σ (IsNoetherian.noetherian P)

/-- Over a Noetherian ring `R`, `Q.IsPPrimary P → (Q.map C).IsPPrimary (P.map C)`. -/
theorem IsPPrimary.map_mvPowerSeries_C (σ : Type*) {Q P : Ideal R} (hQ : Q.IsPPrimary P) :
    (Q.map (MvPowerSeries.C (σ := σ))).IsPPrimary (P.map (MvPowerSeries.C (σ := σ))) :=
  hQ.map_mvPowerSeries_C_of_fg σ (IsNoetherian.noetherian Q) (IsNoetherian.noetherian P)

/-- Univariate Noetherian `P`-primary preservation for `Ideal.powerSeriesCoeff`. -/
theorem IsPPrimary.powerSeriesCoeff {Q P : Ideal R} (hQ : Q.IsPPrimary P) :
    Q.powerSeriesCoeff.IsPPrimary P.powerSeriesCoeff :=
  hQ.powerSeriesCoeff_of_fg (IsNoetherian.noetherian P)

/-- Univariate Noetherian `P`-primary preservation for `Ideal.map PowerSeries.C`. -/
theorem IsPPrimary.map_powerSeries_C {Q P : Ideal R} (hQ : Q.IsPPrimary P) :
    (Q.map PowerSeries.C).IsPPrimary (P.map PowerSeries.C) := hQ.map_mvPowerSeries_C Unit

private lemma map_mvPowerSeries_C_finsetInf (σ : Type*) (u : Finset (Ideal R)) :
    (u.image (Ideal.map (MvPowerSeries.C (σ := σ)))).inf id =
      (u.inf id).map (MvPowerSeries.C (σ := σ)) := by
  classical
  refine Finset.induction_on u (by simp [Ideal.map_top]) fun _ _ _ ih ↦ by
    rw [Finset.image_insert, Finset.inf_insert, Finset.inf_insert, id_eq, id_eq, ih,
      map_mvPowerSeries_C_inf_of_isNoetherianRing]

/-- Over a Noetherian commutative ring `R`, `(I.map MvPowerSeries.C).radical = I.radical.map C`. -/
@[simp] theorem radical_map_mvPowerSeries_C_of_isNoetherianRing (σ : Type*) (I : Ideal R) :
    (I.map (MvPowerSeries.C (σ := σ))).radical = I.radical.map (MvPowerSeries.C (σ := σ)) := by
  rw [map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isNoetherianRing,
    map_mvPowerSeries_C_eq_mvPowerSeriesCoeff_of_isNoetherianRing]; ext f
  have hmem : f ∈ (I.mvPowerSeriesCoeff σ).radical ↔
      f.map (Ideal.Quotient.mk I) ∈ nilradical (MvPowerSeries σ (R ⧸ I)) := by
    rw [Ideal.mem_radical_iff, mem_nilradical, IsNilpotent]
    exact exists_congr fun k ↦ by rw [mvPowerSeriesCoeff_eq_ker_map, RingHom.mem_ker, map_pow]
  rw [hmem, MvPowerSeries.nilradical_eq_mvPowerSeriesCoeff σ (R ⧸ I), mem_mvPowerSeriesCoeff_iff,
    mem_mvPowerSeriesCoeff_iff]
  refine forall_congr' fun m ↦ ?_
  rw [MvPowerSeries.coeff_map, mem_nilradical, Ideal.mem_radical_iff]
  exact exists_congr fun k ↦ by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]

/-- Univariate Noetherian radical commutation: `(I.map PowerSeries.C).radical = I.radical.map C`. -/
@[simp] theorem radical_map_powerSeries_C_of_isNoetherianRing (I : Ideal R) :
    (I.map PowerSeries.C).radical = I.radical.map PowerSeries.C :=
  radical_map_mvPowerSeries_C_of_isNoetherianRing Unit I

/-- Minimal primary decompositions extend along `MvPowerSeries.C` over Noetherian rings. -/
theorem isMinimalPrimaryDecomposition_map_mvPowerSeries_C (σ : Type*) {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    (I.map (MvPowerSeries.C (σ := σ))).IsMinimalPrimaryDecomposition
      (t.image (Ideal.map (MvPowerSeries.C (σ := σ)))) := by
  classical
  obtain ⟨hinf, hprim, hdist, hmin⟩ := isMinimalPrimaryDecomposition_iff_ideal.mp ht
  have hinj : Function.Injective (Ideal.map (MvPowerSeries.C (σ := σ)) : Ideal R → _) :=
    (mapMvPowerSeriesCOrderEmbedding σ R).injective
  refine isMinimalPrimaryDecomposition_iff_ideal.mpr
    ⟨by rw [map_mvPowerSeries_C_finsetInf, hinf], ?_, ?_, ?_⟩
  · intro Q' hQ'; obtain ⟨Q, hQt, rfl⟩ := Finset.mem_image.mp hQ'
    exact (IsPPrimary.map_mvPowerSeries_C σ (P := Q.radical) ⟨hprim hQt, rfl⟩).isPrimary
  · intro Q₁' hQ₁' Q₂' hQ₂' hne hrad
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁')
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂')
    rw [radical_map_mvPowerSeries_C_of_isNoetherianRing,
      radical_map_mvPowerSeries_C_of_isNoetherianRing] at hrad
    exact hdist hQ₁ hQ₂ (fun h ↦ hne (congr_arg _ h)) (hinj hrad)
  · intro Q' hQ' hle; obtain ⟨Q, hQt, rfl⟩ := Finset.mem_image.mp hQ'
    rw [← Finset.image_erase hinj, map_mvPowerSeries_C_finsetInf, map_mvPowerSeries_C_le_iff] at hle
    exact hmin hQt hle

/-- Univariate minimal primary decomposition extension in `R⟦X⟧` over a Noetherian ring `R`. -/
theorem isMinimalPrimaryDecomposition_map_powerSeries_C {I : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) :
    (I.map PowerSeries.C).IsMinimalPrimaryDecomposition (t.image (Ideal.map PowerSeries.C)) :=
  isMinimalPrimaryDecomposition_map_mvPowerSeries_C Unit ht
end NoetherianPrimaryDecomposition
section IntPowerSeriesWitness
private lemma isPPrimary_span_three_int : (span {(3 : ℤ)}).IsPPrimary (span {(3 : ℤ)}) :=
  ((span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr Int.prime_three).isPPrimary_self

private lemma span_twelve_eq_inf_int :
    (span {(12 : ℤ)} : Ideal ℤ) = span {(4 : ℤ)} ⊓ span {(3 : ℤ)} := by
  rw [← mul_eq_inf_of_isCoprime ((isCoprime_span_singleton_iff (4 : ℤ) 3).mpr ⟨1, -1, by norm_num⟩),
    span_singleton_mul_span_singleton]
  norm_num

/-- Concrete minimal primary decomposition witness on `ℤ`: `(12) = (4) ⊓ (3)`. -/
theorem isMinimalPrimaryDecomposition_span_twelve_int :
    (span {(12 : ℤ)} : Ideal ℤ).IsMinimalPrimaryDecomposition {span {(4 : ℤ)}, span {(3 : ℤ)}} := by
  have h4 := isPPrimary_span_four_span_two_int; have h3 := isPPrimary_span_three_int
  have hne : (span {(4 : ℤ)} : Ideal ℤ) ≠ span {(3 : ℤ)} := fun h ↦ by
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (4 : ℤ)); omega
  have hrad : (span {(4 : ℤ)} : Ideal ℤ).radical ≠ (span {(3 : ℤ)}).radical := by
    rw [h4.radical_eq, h3.radical_eq]; intro h
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (2 : ℤ)); omega
  refine isMinimalPrimaryDecomposition_iff_ideal.mpr
    ⟨by rw [Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq, span_twelve_eq_inf_int],
      fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hQne ↦ ?_, fun Q hQ hle ↦ ?_⟩
  · rcases Finset.mem_insert.mp hQ with rfl | hQ3
    exacts [h4.isPrimary, Finset.mem_singleton.mp hQ3 ▸ h3.isPrimary]
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hQ₁) with rfl | h₁ <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hQ₂) with rfl | h₂
    · exact absurd rfl hQne
    · exact Finset.mem_singleton.mp h₂ ▸ hrad
    · exact Finset.mem_singleton.mp h₁ ▸ hrad.symm
    · exact absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hQne
  · rcases Finset.mem_insert.mp hQ with rfl | hQ3
    · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne), Finset.inf_singleton, id_eq] at hle
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (hle (mem_span_singleton_self 3)); omega
    · obtain rfl := Finset.mem_singleton.mp hQ3
      rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hne.symm),
        Finset.inf_singleton, id_eq] at hle
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (hle (mem_span_singleton_self 4)); omega

/-- Concrete witness on `ℤ⟦X⟧`: `(12)ℤ⟦X⟧ = (4)ℤ⟦X⟧ ⊓ (3)ℤ⟦X⟧` is minimal primary. -/
theorem isMinimalPrimaryDecomposition_span_twelve_powerSeries_int :
    ((span {(12 : ℤ)} : Ideal ℤ).map PowerSeries.C).IsMinimalPrimaryDecomposition
      {(span {(4 : ℤ)}).map PowerSeries.C, (span {(3 : ℤ)}).map PowerSeries.C} := by
  simpa using isMinimalPrimaryDecomposition_map_powerSeries_C
    isMinimalPrimaryDecomposition_span_twelve_int
end IntPowerSeriesWitness
end Ideal
end
