module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Ring
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Map
public import TauCeti.RingTheory.PowerSeries.TateAlgebra

import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Restricted Power Series and Bilateral Restricted Laurent Intersection

This module develops the Buzzard–Calegari restricted Laurent intersection theorem on `TauCeti`'s
canonical univariate Tate algebras `PowerSeries.IsRestricted.subring (R := A) 1` and two-sided
restricted Laurent algebras `TauCeti.Huber.twoSidedRestrictedSubmodule A A`, together with the
punctured-disc bounded analytic extension lemma and a connected reduced affinoid sharpness
counterexample showing that injectivity of the base restriction morphism cannot be omitted.

## Main declarations

- `PaperLib.AlgebraicGeometry.ofRestrictedPowerSeries`,
  `PaperLib.AlgebraicGeometry.ofRestrictedPowerSeriesAlgHom`: canonical embedding
  $A\langle T\rangle \hookrightarrow A\langle T, T^{-1}\rangle$ extending by zero in negative
  degrees, with characterization of its range (`mem_range_ofRestrictedPowerSeries_iff`).
- `PaperLib.AlgebraicGeometry.mapTwoSidedRestricted`,
  `PaperLib.AlgebraicGeometry.mapTwoSidedRestrictedRingHom`,
  `PaperLib.AlgebraicGeometry.mapRestrictedPowerSeries`: coefficientwise functoriality along
  continuous (in particular bounded) ring homomorphisms, compatible with
  `TauCeti.MvPowerSeries.restrictedMap`.
- `PaperLib.AlgebraicGeometry.existsUnique_of_restricted_laurent_intersection`,
  `PaperLib.AlgebraicGeometry.existsUnique_of_restricted_laurent_intersection_of_bounded`:
  Buzzard–Calegari intersection theorem for an injective continuous (or bounded) ring homomorphism
  $\varphi \colon A \hookrightarrow B$, showing
  $B\langle T\rangle \cap A\langle T, T^{-1}\rangle = A\langle T\rangle$ inside
  $B\langle T, T^{-1}\rangle$.
- `PaperLib.AlgebraicGeometry.coeff_eq_zero_of_neg_of_norm_mul_zpow_le`,
  `PaperLib.AlgebraicGeometry.norm_coeff_le_of_norm_mul_zpow_le`,
  `PaperLib.AlgebraicGeometry.isRestricted_of_punctured_disc_bounded`,
  `PaperLib.AlgebraicGeometry.existsUnique_extension_of_punctured_disc_bounded`: punctured-disc
  bounded analytic extension for bilateral Laurent series with uniform annulus Gauss bounds.
- `PaperLib.AlgebraicGeometry.crossAffinoidSubring`,
  `PaperLib.AlgebraicGeometry.isReduced_crossAffinoidSubring`,
  `PaperLib.AlgebraicGeometry.eq_zero_or_eq_one_of_isIdempotentElem_crossAffinoid`,
  `PaperLib.AlgebraicGeometry.crossAffinoidFst`,
  `PaperLib.AlgebraicGeometry.crossAffinoid_laurent_intersection_counterexample`: connected reduced
  fiber-product algebra $K\langle X\rangle \times_K K\langle Y\rangle$ witnessing failure of
  Laurent intersection without injectivity.
-/

public section

namespace PaperLib.AlgebraicGeometry

open Filter Topology
open scoped DiscreteConvolution

section Embeddings

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- Canonical `A`-linear embedding $A\langle T\rangle \hookrightarrow A\langle T, T^{-1}\rangle$
extending a unit-radius restricted power series by zero in negative degrees. -/
noncomputable def ofRestrictedPowerSeries :
    PowerSeries.IsRestricted.subring (R := A) 1 →ₗ[A]
      TauCeti.Huber.twoSidedRestrictedSubmodule A A where
  toFun f := ⟨fun n : ℤ ↦ if 0 ≤ n then (f : PowerSeries A).coeff n.toNat else 0, by
    rw [TauCeti.Huber.mem_twoSidedRestrictedSubmodule, Filter.ZeroAtFilter]
    have hf : Tendsto (fun n : ℕ ↦ (f : PowerSeries A).coeff n) atTop (𝓝 0) := by
      have h := (PowerSeries.isRestricted_iff' 1 (f : PowerSeries A)).mp f.2
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [one_pow, mul_one] using h)
    rw [Metric.tendsto_nhds] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf ε hε)
    have hfin : (Set.Ico (0 : ℤ) N).Finite := Set.finite_Ico 0 (N : ℤ)
    filter_upwards [hfin.compl_mem_cofinite] with n hn
    by_cases h0 : 0 ≤ n
    · simp only [h0, ↓reduceIte]
      simp only [Set.mem_compl_iff, Set.mem_Ico, h0, true_and, not_lt] at hn
      exact hN n.toNat (by omega)
    · simp only [h0, ↓reduceIte, dist_self]
      exact hε⟩
  map_add' f g := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h0 : 0 ≤ n <;> simp [h0]
  map_smul' c f := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h0 : 0 ≤ n <;> simp [h0]

/-- Coefficient formula for `ofRestrictedPowerSeries`. -/
theorem ofRestrictedPowerSeries_def (f : PowerSeries.IsRestricted.subring (R := A) 1) (n : ℤ) :
    (ofRestrictedPowerSeries f : ℤ → A) n =
      if 0 ≤ n then (f : PowerSeries A).coeff n.toNat else 0 := by rfl

@[simp, grind =]
theorem coe_ofRestrictedPowerSeries_ofNat (f : PowerSeries.IsRestricted.subring (R := A) 1)
    (n : ℕ) : (ofRestrictedPowerSeries f : ℤ → A) n = (f : PowerSeries A).coeff n := by
  simp [ofRestrictedPowerSeries_def]

@[simp, grind =]
theorem coe_ofRestrictedPowerSeries_neg (f : PowerSeries.IsRestricted.subring (R := A) 1)
    {n : ℤ} (hn : n < 0) : (ofRestrictedPowerSeries f : ℤ → A) n = 0 := by
  simp [ofRestrictedPowerSeries_def, not_le.mpr hn]

/-- `ofRestrictedPowerSeries` is injective. -/
theorem ofRestrictedPowerSeries_injective :
    Function.Injective (ofRestrictedPowerSeries (A := A)) := by
  intro f g h
  apply Subtype.ext
  ext n
  have hn := congr_fun (congrArg Subtype.val h) (n : ℤ)
  simpa only [coe_ofRestrictedPowerSeries_ofNat] using hn

/-- A bilateral restricted Laurent series lies in the image of `ofRestrictedPowerSeries` if and
only if all of its negative-degree coefficients vanish. -/
theorem mem_range_ofRestrictedPowerSeries_iff
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule A A) :
    g ∈ Set.range (ofRestrictedPowerSeries (A := A)) ↔
      ∀ n : ℤ, n < 0 → (g : ℤ → A) n = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ n hn
    exact coe_ofRestrictedPowerSeries_neg f hn
  · intro hneg
    have hres : (PowerSeries.mk fun n : ℕ ↦ (g : ℤ → A) n).IsRestricted 1 := by
      rw [PowerSeries.isRestricted_iff']
      simp only [PowerSeries.coeff_mk, one_pow, mul_one]
      have hg : Tendsto (g : ℤ → A) cofinite (𝓝 0) :=
        TauCeti.Huber.mem_twoSidedRestrictedSubmodule.mp g.2
      have hcast : Tendsto (Nat.cast : ℕ → ℤ) atTop cofinite :=
        Nat.cast_injective.tendsto_cofinite.comp Nat.cofinite_eq_atTop.symm.le
      exact tendsto_zero_iff_norm_tendsto_zero.mp (hg.comp hcast)
    refine ⟨⟨PowerSeries.mk fun n : ℕ ↦ (g : ℤ → A) n, hres⟩, ?_⟩
    apply TauCeti.Huber.twoSidedRestrictedSubmodule_ext
    intro n
    by_cases h0 : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      simp
    · rw [coe_ofRestrictedPowerSeries_neg _ (not_le.mp h0), hneg n (not_le.mp h0)]

section CompleteAlgHom

variable [CompleteSpace A]

/-- Over a complete ultrametric normed commutative ring, `ofRestrictedPowerSeries` upgrades to an
injective `A`-algebra homomorphism $A\langle T\rangle \hookrightarrow A\langle T, T^{-1}\rangle$. -/
noncomputable def ofRestrictedPowerSeriesAlgHom :
    PowerSeries.IsRestricted.subring (R := A) 1 →ₐ[A]
      TauCeti.Huber.twoSidedRestrictedSubmodule A A where
  toFun := ofRestrictedPowerSeries
  map_one' := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h0 : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      cases k with
      | zero =>
        change (ofRestrictedPowerSeries (1 : PowerSeries.IsRestricted.subring (R := A) 1) :
          ℤ → A) (0 : ℕ) = _
        rw [coe_ofRestrictedPowerSeries_ofNat]
        simp
      | succ k =>
        rw [coe_ofRestrictedPowerSeries_ofNat, TauCeti.Huber.coe_one_twoSidedRestrictedSubmodule,
          Pi.single_eq_of_ne (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0)]
        simp
    · rw [coe_ofRestrictedPowerSeries_neg _ (not_le.mp h0),
        TauCeti.Huber.coe_one_twoSidedRestrictedSubmodule,
        Pi.single_eq_of_ne (by omega : n ≠ 0)]
  map_mul' f g := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    rw [TauCeti.Huber.coe_mul_twoSidedRestrictedSubmodule,
      DiscreteConvolution.addRingConvolution_eq_tsum_neg_add]
    by_cases h0 : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      rw [coe_ofRestrictedPowerSeries_ofNat, Subring.coe_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [tsum_eq_sum (s := (Finset.range (m + 1)).map ⟨Nat.cast, Nat.cast_injective⟩)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hidx : -(i : ℤ) + (m : ℤ) = ((m - i : ℕ) : ℤ) := by omega
        simp [hidx]
      · intro i hi
        by_cases hi0 : i < 0
        · rw [coe_ofRestrictedPowerSeries_neg _ hi0, zero_mul]
        · have him : -i + (m : ℤ) < 0 := by
            by_contra h
            push Not at h
            refine hi (Finset.mem_map.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega), ?_⟩)
            simp only [Function.Embedding.coeFn_mk]
            omega
          rw [coe_ofRestrictedPowerSeries_neg _ him, mul_zero]
    · rw [coe_ofRestrictedPowerSeries_neg _ (not_le.mp h0)]
      have hzero : ∀ i : ℤ,
          (ofRestrictedPowerSeries f : ℤ → A) i *
            (ofRestrictedPowerSeries g : ℤ → A) (-i + n) = 0 := fun i ↦ by
        by_cases hi : i < 0
        · rw [coe_ofRestrictedPowerSeries_neg _ hi, zero_mul]
        · have hsub : -i + n < 0 := by omega
          rw [coe_ofRestrictedPowerSeries_neg _ hsub, mul_zero]
      simp [hzero]
  map_zero' := map_zero ofRestrictedPowerSeries
  map_add' := map_add ofRestrictedPowerSeries
  commutes' c := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h0 : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      cases k with
      | zero =>
        change (ofRestrictedPowerSeries (algebraMap A (PowerSeries.IsRestricted.subring (R := A) 1)
          c) : ℤ → A) (0 : ℕ) = _
        rw [coe_ofRestrictedPowerSeries_ofNat]
        simp
      | succ k =>
        rw [coe_ofRestrictedPowerSeries_ofNat,
          TauCeti.Huber.coe_algebraMap_twoSidedRestrictedSubmodule,
          Pi.single_eq_of_ne (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0)]
        simp
    · rw [coe_ofRestrictedPowerSeries_neg _ (not_le.mp h0),
        TauCeti.Huber.coe_algebraMap_twoSidedRestrictedSubmodule,
        Pi.single_eq_of_ne (by omega : n ≠ 0)]

@[simp, grind =]
theorem ofRestrictedPowerSeriesAlgHom_apply (f : PowerSeries.IsRestricted.subring (R := A) 1) :
    ofRestrictedPowerSeriesAlgHom f = ofRestrictedPowerSeries f := by rfl

theorem ofRestrictedPowerSeriesAlgHom_injective :
    Function.Injective (ofRestrictedPowerSeriesAlgHom (A := A)) :=
  ofRestrictedPowerSeries_injective

end CompleteAlgHom

end Embeddings

section Functoriality

variable {A B : Type*} [NormedCommRing A] [IsUltrametricDist A]
  [NormedCommRing B] [IsUltrametricDist B]

/-- Coefficientwise action of a continuous ring homomorphism $\varphi \colon A \to B$ on
two-sided restricted Laurent series $A\langle T, T^{-1}\rangle \to B\langle T, T^{-1}\rangle$. -/
noncomputable def mapTwoSidedRestricted (φ : A →+* B) (hφ : Continuous φ) :
    TauCeti.Huber.twoSidedRestrictedSubmodule A A →+
      TauCeti.Huber.twoSidedRestrictedSubmodule B B where
  toFun g := ⟨fun n ↦ φ ((g : ℤ → A) n), by
    rw [TauCeti.Huber.mem_twoSidedRestrictedSubmodule, Filter.ZeroAtFilter]
    have h0 : Tendsto φ (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using hφ.continuousAt (x := 0) |>.tendsto
    exact h0.comp (TauCeti.Huber.mem_twoSidedRestrictedSubmodule.mp g.2)⟩
  map_zero' := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun _ ↦ map_zero φ
  map_add' _ _ := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun _ ↦ map_add φ _ _

/-- Coefficient formula for `mapTwoSidedRestricted`. -/
theorem mapTwoSidedRestricted_def (φ : A →+* B) (hφ : Continuous φ)
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule A A) :
    (mapTwoSidedRestricted φ hφ g : ℤ → B) = fun n ↦ φ ((g : ℤ → A) n) := by rfl

@[simp, grind =]
theorem coe_mapTwoSidedRestricted (φ : A →+* B) (hφ : Continuous φ)
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule A A) (n : ℤ) :
    (mapTwoSidedRestricted φ hφ g : ℤ → B) n = φ ((g : ℤ → A) n) := by rfl

@[simp]
theorem mapTwoSidedRestricted_twoSidedMonomial (φ : A →+* B) (hφ : Continuous φ) (k : ℤ) (a : A) :
    mapTwoSidedRestricted φ hφ (TauCeti.Huber.twoSidedMonomial k a) =
      TauCeti.Huber.twoSidedMonomial k (φ a) :=
  TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h : n = k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

/-- An injective continuous ring homomorphism induces an injective map on two-sided restricted
Laurent series. -/
theorem mapTwoSidedRestricted_injective (φ : A →+* B) (hφ : Continuous φ)
    (hinj : Function.Injective φ) :
    Function.Injective (mapTwoSidedRestricted φ hφ) := fun _ _ h ↦
  TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦
    hinj (by simpa only [coe_mapTwoSidedRestricted] using congr_fun (congrArg Subtype.val h) n)

section CompleteRingHom

variable [CompleteSpace A] [CompleteSpace B]

/-- Over complete ultrametric normed commutative rings, a continuous ring homomorphism induces a
ring homomorphism $A\langle T, T^{-1}\rangle \to B\langle T, T^{-1}\rangle$. -/
noncomputable def mapTwoSidedRestrictedRingHom (φ : A →+* B) (hφ : Continuous φ) :
    TauCeti.Huber.twoSidedRestrictedSubmodule A A →+*
      TauCeti.Huber.twoSidedRestrictedSubmodule B B where
  toFun := mapTwoSidedRestricted φ hφ
  map_zero' := map_zero (mapTwoSidedRestricted φ hφ)
  map_add' := map_add (mapTwoSidedRestricted φ hφ)
  map_one' := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h : n = 0
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_mul' f g := TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    change φ (((f * g : TauCeti.Huber.twoSidedRestrictedSubmodule A A) : ℤ → A) n) = _
    rw [TauCeti.Huber.coe_mul_twoSidedRestrictedSubmodule,
      TauCeti.Huber.coe_mul_twoSidedRestrictedSubmodule,
      DiscreteConvolution.addRingConvolution_apply, DiscreteConvolution.addRingConvolution_apply]
    have hsum := TauCeti.Huber.addConvolutionExists_of_mem_twoSidedRestrictedSubmodule f.2 g.2 n
    have hmap := HasSum.map hsum.hasSum φ.toAddMonoidHom hφ
    simpa only [Function.comp_def, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      LinearMap.mul_apply', map_mul, coe_mapTwoSidedRestricted] using hmap.tsum_eq.symm

@[simp, grind =]
theorem coe_mapTwoSidedRestrictedRingHom (φ : A →+* B) (hφ : Continuous φ)
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule A A) (n : ℤ) :
    (mapTwoSidedRestrictedRingHom φ hφ g : ℤ → B) n = φ ((g : ℤ → A) n) := by rfl

end CompleteRingHom

/-- Coefficientwise ring homomorphism $A\langle T\rangle \to B\langle T\rangle$ induced by any
continuous ring homomorphism $\varphi \colon A \to B$. -/
noncomputable def mapRestrictedPowerSeries (φ : A →+* B) (hφ : Continuous φ) :
    PowerSeries.IsRestricted.subring (R := A) 1 →+*
      PowerSeries.IsRestricted.subring (R := B) 1 :=
  ((PowerSeries.map φ).comp (PowerSeries.IsRestricted.subring (R := A) 1).subtype).codRestrict _
    fun f ↦ by
      change (PowerSeries.map φ (f : PowerSeries A)).IsRestricted 1
      rw [PowerSeries.isRestricted_iff']
      simp only [PowerSeries.coeff_map, one_pow, mul_one]
      have hf : Tendsto (fun n : ℕ ↦ (f : PowerSeries A).coeff n) atTop (𝓝 0) := by
        have h := (PowerSeries.isRestricted_iff' 1 (f : PowerSeries A)).mp f.2
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [one_pow, mul_one] using h)
      have h0 : Tendsto φ (𝓝 0) (𝓝 0) := by
        simpa only [map_zero] using hφ.continuousAt (x := 0) |>.tendsto
      exact tendsto_zero_iff_norm_tendsto_zero.mp (h0.comp hf)

/-- Underlying formal series of `mapRestrictedPowerSeries`. -/
theorem mapRestrictedPowerSeries_def (φ : A →+* B) (hφ : Continuous φ)
    (f : PowerSeries.IsRestricted.subring (R := A) 1) :
    (mapRestrictedPowerSeries φ hφ f : PowerSeries B) = PowerSeries.map φ f := by rfl

@[simp, grind =]
theorem coe_mapRestrictedPowerSeries (φ : A →+* B) (hφ : Continuous φ)
    (f : PowerSeries.IsRestricted.subring (R := A) 1) :
    (mapRestrictedPowerSeries φ hφ f : PowerSeries B) = PowerSeries.map φ f := by rfl

@[grind =]
theorem coeff_mapRestrictedPowerSeries (φ : A →+* B) (hφ : Continuous φ)
    (f : PowerSeries.IsRestricted.subring (R := A) 1) (n : ℕ) :
    (mapRestrictedPowerSeries φ hφ f : PowerSeries B).coeff n =
      φ ((f : PowerSeries A).coeff n) := by
  simp [coe_mapRestrictedPowerSeries]

/-- When $\varphi$ is norm-bounded, `mapRestrictedPowerSeries` agrees with
`TauCeti.MvPowerSeries.restrictedMap`. -/
theorem mapRestrictedPowerSeries_eq_restrictedMap (φ : A →+* B) {C : ℝ}
    (hφ : ∀ a, ‖φ a‖ ≤ C * ‖a‖) :
    mapRestrictedPowerSeries φ (AddMonoidHomClass.continuous_of_bound φ C hφ) =
      TauCeti.MvPowerSeries.restrictedMap (c := fun _ : Unit ↦ (1 : ℝ)) φ hφ := by
  ext f : 1
  apply Subtype.ext
  exact (TauCeti.PowerSeries.coe_restrictedMap_powerSeries φ hφ f).symm

/-- Compatibility of `ofRestrictedPowerSeries` with coefficientwise base change. -/
theorem ofRestrictedPowerSeries_mapRestrictedPowerSeries (φ : A →+* B) (hφ : Continuous φ)
    (f : PowerSeries.IsRestricted.subring (R := A) 1) :
    ofRestrictedPowerSeries (mapRestrictedPowerSeries φ hφ f) =
      mapTwoSidedRestricted φ hφ (ofRestrictedPowerSeries f) :=
  TauCeti.Huber.twoSidedRestrictedSubmodule_ext fun n ↦ by
    by_cases h0 : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      simp
    · rw [coe_ofRestrictedPowerSeries_neg _ (not_le.mp h0), coe_mapTwoSidedRestricted,
        coe_ofRestrictedPowerSeries_neg _ (not_le.mp h0), map_zero]

end Functoriality

section BuzzardCalegari

variable {A B : Type*} [NormedCommRing A] [IsUltrametricDist A]
  [NormedCommRing B] [IsUltrametricDist B]

/-- **Buzzard–Calegari restricted Laurent intersection theorem.**
If $\varphi \colon A \hookrightarrow B$ is an injective continuous ring homomorphism between
ultrametric normed commutative rings, $f \in B\langle T\rangle$, and
$g \in A\langle T, T^{-1}\rangle$ have the same image in $B\langle T, T^{-1}\rangle$, then there
exists a unique $h \in A\langle T\rangle$ mapping to $f$ under $\varphi$ and to $g$ under
`ofRestrictedPowerSeries`. -/
theorem existsUnique_of_restricted_laurent_intersection (φ : A →+* B) (hφ : Continuous φ)
    (hinj : Function.Injective φ)
    (f : PowerSeries.IsRestricted.subring (R := B) 1)
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule A A)
    (hfg : ofRestrictedPowerSeries f = mapTwoSidedRestricted φ hφ g) :
    ∃! h : PowerSeries.IsRestricted.subring (R := A) 1,
      mapRestrictedPowerSeries φ hφ h = f ∧ ofRestrictedPowerSeries h = g := by
  have hneg : ∀ n : ℤ, n < 0 → (g : ℤ → A) n = 0 := by
    intro n hn
    have hEq := congr_fun (congrArg Subtype.val hfg) n
    rw [coe_ofRestrictedPowerSeries_neg f hn, coe_mapTwoSidedRestricted] at hEq
    exact hinj (hEq.symm.trans (map_zero φ).symm)
  obtain ⟨h, hh⟩ := (mem_range_ofRestrictedPowerSeries_iff g).mpr hneg
  refine ⟨h, ⟨?_, hh⟩, fun h' ⟨_, hh'⟩ ↦ ofRestrictedPowerSeries_injective (hh'.trans hh.symm)⟩
  apply Subtype.ext
  ext n
  have hEq := congr_fun (congrArg Subtype.val hfg) (n : ℤ)
  have hh_n := congr_fun (congrArg Subtype.val hh) (n : ℤ)
  rw [coe_ofRestrictedPowerSeries_ofNat] at hEq hh_n
  rw [coeff_mapRestrictedPowerSeries, hh_n, ← coe_mapTwoSidedRestricted φ hφ g n, ← hEq]

/-- Coefficient and constant-term identities for the unique series produced by
`existsUnique_of_restricted_laurent_intersection`. -/
theorem coeff_and_const_of_restricted_laurent_intersection (φ : A →+* B) (hφ : Continuous φ)
    {f : PowerSeries.IsRestricted.subring (R := B) 1}
    {g : TauCeti.Huber.twoSidedRestrictedSubmodule A A}
    {h : PowerSeries.IsRestricted.subring (R := A) 1}
    (hf : mapRestrictedPowerSeries φ hφ h = f)
    (hg : ofRestrictedPowerSeries h = g) :
    (∀ n : ℕ, φ ((h : PowerSeries A).coeff n) = (f : PowerSeries B).coeff n ∧
      (h : PowerSeries A).coeff n = (g : ℤ → A) n) ∧
    (h : PowerSeries A).coeff 0 = (g : ℤ → A) 0 ∧
    φ ((h : PowerSeries A).coeff 0) = (f : PowerSeries B).coeff 0 := by
  have hcoeff : ∀ n : ℕ, φ ((h : PowerSeries A).coeff n) = (f : PowerSeries B).coeff n ∧
      (h : PowerSeries A).coeff n = (g : ℤ → A) n := fun n ↦
    ⟨by rw [← coeff_mapRestrictedPowerSeries φ hφ h n, hf],
      by rw [← coe_ofRestrictedPowerSeries_ofNat h n, hg]⟩
  exact ⟨hcoeff, (hcoeff 0).2, (hcoeff 0).1⟩

/-- Bounded-homomorphism form of `existsUnique_of_restricted_laurent_intersection`, expressed
directly via `TauCeti.MvPowerSeries.restrictedMap`. -/
theorem existsUnique_of_restricted_laurent_intersection_of_bounded (φ : A →+* B) {C : ℝ}
    (hφ : ∀ a, ‖φ a‖ ≤ C * ‖a‖) (hinj : Function.Injective φ)
    (f : PowerSeries.IsRestricted.subring (R := B) 1)
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule A A)
    (hfg : ofRestrictedPowerSeries f =
      mapTwoSidedRestricted φ (AddMonoidHomClass.continuous_of_bound φ C hφ) g) :
    ∃! h : PowerSeries.IsRestricted.subring (R := A) 1,
      TauCeti.MvPowerSeries.restrictedMap (c := fun _ : Unit ↦ (1 : ℝ)) φ hφ h = f ∧
        ofRestrictedPowerSeries h = g := by
  have hmap := mapRestrictedPowerSeries_eq_restrictedMap φ hφ
  have hmain := existsUnique_of_restricted_laurent_intersection φ
    (AddMonoidHomClass.continuous_of_bound φ C hφ) hinj f g hfg
  exact hmap ▸ hmain

end BuzzardCalegari

section PuncturedDiscExtension

/-- If a bilateral sequence $a \colon \mathbb{Z} \to R$ satisfies the uniform annulus bound
$\|a_n\| r^n \le M$ for all $0 < r < 1$ and all $n \in \mathbb{Z}$, then $a_n = 0$ for every
$n < 0$. -/
theorem coeff_eq_zero_of_neg_of_norm_mul_zpow_le {R : Type*} [NormedAddCommGroup R]
    {a : ℤ → R} {M : ℝ} (hM : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℤ, ‖a n‖ * r ^ n ≤ M)
    {n : ℤ} (hn : n < 0) : a n = 0 := by
  set k : ℕ := (-n).toNat
  have hk : 1 ≤ k := by omega
  have hnk : n = -(k : ℤ) := by omega
  have hle : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖a n‖ ≤ M * r ^ k := by
    intro r hr
    have hstep : ‖a n‖ * r ^ (-(k : ℤ)) ≤ M := hnk ▸ hM r hr n
    rw [zpow_neg, zpow_natCast] at hstep
    have hrk : 0 < r ^ k := pow_pos hr.1 k
    have hmul := mul_le_mul_of_nonneg_right hstep hrk.le
    rwa [mul_assoc, inv_mul_cancel₀ hrk.ne', mul_one] at hmul
  have hnorm0 : ‖a n‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hMpos : 0 < M := by
      have hhalf := hle (1 / 2) ⟨by norm_num, by norm_num⟩
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      by_contra hMle
      push Not at hMle
      linarith [mul_nonpos_of_nonpos_of_nonneg hMle hpow.le]
    set r : ℝ := min (1 / 2) (‖a n‖ / (2 * M))
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hpow_le : r ^ k ≤ r := by
      calc r ^ k ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hk
        _ = r := pow_one r
    have hbound := hle r ⟨hr0, hr1⟩
    have hle_half : M * r ^ k ≤ ‖a n‖ / 2 := by
      calc M * r ^ k ≤ M * r := mul_le_mul_of_nonneg_left hpow_le hMpos.le
        _ ≤ M * (‖a n‖ / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hMpos.le
        _ = ‖a n‖ / 2 := by field_simp
    linarith
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

/-- Under the uniform annulus bound $\|a_n\| r^n \le M$ for all $0 < r < 1$ and $n \in \mathbb{Z}$,
every nonnegative-degree coefficient satisfies $\|a_n\| \le M$. -/
theorem norm_coeff_le_of_norm_mul_zpow_le {R : Type*} [NormedAddCommGroup R]
    {a : ℤ → R} {M : ℝ} (hM : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℤ, ‖a n‖ * r ^ n ≤ M)
    (n : ℕ) : ‖a n‖ ≤ M := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have hcomp :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun m ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have htend : Tendsto (fun m : ℕ ↦ ‖a n‖ * ((1 : ℝ) - 1 / ((m : ℝ) + 2)) ^ n) atTop (𝓝 ‖a n‖) := by
    simpa only [one_pow, mul_one] using tendsto_const_nhds.mul (h1.pow n)
  refine le_of_tendsto htend (.of_forall fun m ↦ ?_)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr0 : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
    have : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
    linarith
  have hr1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  simpa only [zpow_natCast] using hM _ ⟨hr0, hr1⟩ (n : ℤ)

private lemma summable_and_evalAt_eq_tsum_zpow_of_neg_eq_zero {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {a : ℤ → K} {r : ℝ}
    (hres : (PowerSeries.mk fun n : ℕ ↦ a n).IsRestricted r)
    (hneg : ∀ n : ℤ, n < 0 → a n = 0) {z : K} (hz : ‖z‖ ≤ r) :
    Summable (fun n : ℤ ↦ a n * z ^ n) ∧
      (PowerSeries.mk fun n : ℕ ↦ a n).evalAt z = ∑' n : ℤ, a n * z ^ n := by
  have hsum_nat : HasSum (fun n : ℕ ↦ a n * z ^ (n : ℤ))
      ((PowerSeries.mk fun n : ℕ ↦ a n).evalAt z) := by
    convert hres.hasSum_evalAt hz using 1
    ext n
    simp [zpow_natCast]
  have hsum_int : HasSum (fun n : ℤ ↦ a n * z ^ n)
      ((PowerSeries.mk fun n : ℕ ↦ a n).evalAt z) := by
    refine (Nat.cast_injective.hasSum_iff ?_).mp hsum_nat
    intro n hn
    cases n with
    | ofNat k => exact absurd ⟨k, rfl⟩ hn
    | negSucc k => simp [hneg _ (Int.negSucc_lt_zero k)]
  exact ⟨hsum_int.summable, hsum_int.tsum_eq.symm⟩

/-- **Punctured-disc bounded analytic extension (open unit disc).**
If a bilateral Laurent series $g = \sum_{n \in \mathbb{Z}} a_n T^n$ over a complete ultrametric
normed field $K$ satisfies $\|a_n\| r^n \le M$ for all $0 < r < 1$ and $n \in \mathbb{Z}$, then
the nonnegative power series $h = \sum_{n \ge 0} a_n T^n$ is restricted at every radius
$0 \le r < 1$, satisfies $h(0) = a_0$, and for every $z \in K^\times$ with $\|z\| \le r$ the
bilateral series $\sum_{n \in \mathbb{Z}} a_n z^n$ is summable with sum $h(z)$. -/
theorem isRestricted_of_punctured_disc_bounded {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {a : ℤ → K} {M : ℝ}
    (hM : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℤ, ‖a n‖ * r ^ n ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (PowerSeries.mk fun n : ℕ ↦ a n).IsRestricted r ∧
      (PowerSeries.mk fun n : ℕ ↦ a n).evalAt (0 : K) = a 0 ∧
      ∀ z : K, z ≠ 0 → ‖z‖ ≤ r →
        Summable (fun n : ℤ ↦ a n * z ^ n) ∧
          (PowerSeries.mk fun n : ℕ ↦ a n).evalAt z = ∑' n : ℤ, a n * z ^ n := by
  have hneg : ∀ n : ℤ, n < 0 → a n = 0 := fun _ hn ↦ coeff_eq_zero_of_neg_of_norm_mul_zpow_le hM hn
  have hpos : ∀ n : ℕ, ‖a n‖ ≤ M := norm_coeff_le_of_norm_mul_zpow_le hM
  have hres : (PowerSeries.mk fun n : ℕ ↦ a n).IsRestricted r := by
    rw [PowerSeries.isRestricted_iff']
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul M)
    rw [PowerSeries.coeff_mk]
    exact mul_le_mul_of_nonneg_right (hpos n) (pow_nonneg hr0 n)
  exact ⟨hres, by simp,
    fun z _ hz ↦ summable_and_evalAt_eq_tsum_zpow_of_neg_eq_zero hres hneg hz⟩

/-- **Punctured-disc bounded analytic extension (closed unit disc).**
If a bilateral restricted Laurent series $g \in K\langle T, T^{-1}\rangle$ over a complete
ultrametric normed field $K$ satisfies the uniform annulus Gauss bound $\|g_n\| r^n \le M$ for all
$0 < r < 1$ and $n \in \mathbb{Z}$, then $g$ extends uniquely to a restricted power series
$h \in K\langle T\rangle$ with Gauss norm $\|h\| \le M$, constant value $h(0) = g_0$, and for
every $z \in K^\times$ with $\|z\| \le 1$ the bilateral series $\sum_{n \in \mathbb{Z}} g_n z^n$
is summable with sum $h(z)$. -/
theorem existsUnique_extension_of_punctured_disc_bounded {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (g : TauCeti.Huber.twoSidedRestrictedSubmodule K K) {M : ℝ}
    (hM : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℤ, ‖(g : ℤ → K) n‖ * r ^ n ≤ M) :
    ∃! h : PowerSeries.IsRestricted.subring (R := K) 1,
      ofRestrictedPowerSeries h = g ∧ ‖h‖ ≤ M ∧
        (h : PowerSeries K).evalAt (0 : K) = (g : ℤ → K) 0 ∧
        ∀ z : K, z ≠ 0 → ‖z‖ ≤ 1 →
          Summable (fun n : ℤ ↦ (g : ℤ → K) n * z ^ n) ∧
            (h : PowerSeries K).evalAt z = ∑' n : ℤ, (g : ℤ → K) n * z ^ n := by
  have hneg : ∀ n : ℤ, n < 0 → (g : ℤ → K) n = 0 :=
    fun _ hn ↦ coeff_eq_zero_of_neg_of_norm_mul_zpow_le hM hn
  have hpos : ∀ n : ℕ, ‖(g : ℤ → K) n‖ ≤ M := norm_coeff_le_of_norm_mul_zpow_le hM
  obtain ⟨h, hh⟩ := (mem_range_ofRestrictedPowerSeries_iff g).mpr hneg
  have hcoeff : ∀ n : ℕ, (h : PowerSeries K).coeff n = (g : ℤ → K) n := fun n ↦ by
    rw [← coe_ofRestrictedPowerSeries_ofNat h n, hh]
  have hmk : (h : PowerSeries K) = PowerSeries.mk fun n : ℕ ↦ (g : ℤ → K) n := by
    ext n; simp [hcoeff n]
  refine ⟨h, ⟨hh, ?_, ?_, ?_⟩, fun h' ⟨hh', _, _, _⟩ ↦
    ofRestrictedPowerSeries_injective (hh'.trans hh.symm)⟩
  · exact TauCeti.PowerSeries.norm_le_iff.mpr fun n ↦ by
      simpa only [one_pow, mul_one, hcoeff n] using hpos n
  · simp [hmk]
  · intro z _ hz
    have hres : (PowerSeries.mk fun n : ℕ ↦ (g : ℤ → K) n).IsRestricted 1 := hmk ▸ h.2
    rw [hmk]
    exact summable_and_evalAt_eq_tsum_zpow_of_neg_eq_zero hres hneg hz

end PuncturedDiscExtension

section SharpnessCounterexample

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- The fiber-product affinoid algebra
$K\langle X\rangle \times_K K\langle Y\rangle = \{(p, q) \in T_1 \times T_1 \mid p(0) = q(0)\}$,
modelling the coordinate cross $K\langle X, Y\rangle / (XY)$ with the product sup-norm. -/
noncomputable def crossAffinoidSubring :
    Subring (PowerSeries.IsRestricted.subring (R := K) 1 ×
      PowerSeries.IsRestricted.subring (R := K) 1) where
  carrier := {p | (p.1 : PowerSeries K).coeff 0 = (p.2 : PowerSeries K).coeff 0}
  mul_mem' {a b} ha hb := by
    change ((a.1 * b.1 : PowerSeries.IsRestricted.subring (R := K) 1) : PowerSeries K).coeff 0 =
      ((a.2 * b.2 : PowerSeries.IsRestricted.subring (R := K) 1) : PowerSeries K).coeff 0
    have ha0 : (a.1 : PowerSeries K).coeff 0 = (a.2 : PowerSeries K).coeff 0 := ha
    have hb0 : (b.1 : PowerSeries K).coeff 0 = (b.2 : PowerSeries K).coeff 0 := hb
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at ha0 hb0
    simp only [Subring.coe_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ha0, hb0]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change ((a.1 + b.1 : PowerSeries.IsRestricted.subring (R := K) 1) : PowerSeries K).coeff 0 =
      ((a.2 + b.2 : PowerSeries.IsRestricted.subring (R := K) 1) : PowerSeries K).coeff 0
    have ha' : (a.1 : PowerSeries K).coeff 0 = (a.2 : PowerSeries K).coeff 0 := ha
    have hb' : (b.1 : PowerSeries K).coeff 0 = (b.2 : PowerSeries K).coeff 0 := hb
    simp only [Subring.coe_add, map_add, ha', hb']
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change ((-a.1 : PowerSeries.IsRestricted.subring (R := K) 1) : PowerSeries K).coeff 0 =
      ((-a.2 : PowerSeries.IsRestricted.subring (R := K) 1) : PowerSeries K).coeff 0
    have ha' : (a.1 : PowerSeries K).coeff 0 = (a.2 : PowerSeries K).coeff 0 := ha
    simp only [Subring.coe_neg, map_neg, ha']

/-- The product sup-norm on `crossAffinoidSubring K` is ultrametric. -/
instance instIsUltrametricDistCrossAffinoidSubring :
    IsUltrametricDist (crossAffinoidSubring K) where
  dist_triangle_max x y z := by
    change max (dist x.1.1 z.1.1) (dist x.1.2 z.1.2) ≤
      max (max (dist x.1.1 y.1.1) (dist x.1.2 y.1.2))
        (max (dist y.1.1 z.1.1) (dist y.1.2 z.1.2))
    refine max_le ?_ ?_
    · exact (IsUltrametricDist.dist_triangle_max x.1.1 y.1.1 z.1.1).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _))
    · exact (IsUltrametricDist.dist_triangle_max x.1.2 y.1.2 z.1.2).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _))

/-- Underlying set description of `crossAffinoidSubring`. -/
theorem crossAffinoidSubring_def :
    (crossAffinoidSubring K : Set _) =
      {p : PowerSeries.IsRestricted.subring (R := K) 1 ×
          PowerSeries.IsRestricted.subring (R := K) 1 |
        (p.1 : PowerSeries K).coeff 0 = (p.2 : PowerSeries K).coeff 0} := by rfl

variable {K} in
@[simp, grind =]
theorem mem_crossAffinoidSubring_iff
    {p : PowerSeries.IsRestricted.subring (R := K) 1 ×
      PowerSeries.IsRestricted.subring (R := K) 1} :
    p ∈ crossAffinoidSubring K ↔
      (p.1 : PowerSeries K).coeff 0 = (p.2 : PowerSeries K).coeff 0 := Iff.rfl

/-- `crossAffinoidSubring K` is a reduced ring. -/
theorem isReduced_crossAffinoidSubring : IsReduced (crossAffinoidSubring K) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hx
  have h1 : (x.1.1 : PowerSeries K) ^ n = 0 := by
    have := congrArg (fun y : crossAffinoidSubring K ↦ (y.1.1 : PowerSeries K)) hn
    simpa using this
  have h2 : (x.1.2 : PowerSeries K) ^ n = 0 := by
    have := congrArg (fun y : crossAffinoidSubring K ↦ (y.1.2 : PowerSeries K)) hn
    simpa using this
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (eq_zero_of_pow_eq_zero h1))
    (Subtype.ext (eq_zero_of_pow_eq_zero h2))

/-- `crossAffinoidSubring K` is connected: its only idempotents are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem_crossAffinoid (e : crossAffinoidSubring K)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h1 : (e.1.1 : PowerSeries K) = 0 ∨ (e.1.1 : PowerSeries K) = 1 := by
    have hmul : (e.1.1 : PowerSeries K) * ((e.1.1 : PowerSeries K) - 1) = 0 := by
      have := congrArg (fun y : crossAffinoidSubring K ↦ (y.1.1 : PowerSeries K)) he.eq
      simp only [Subring.coe_mul, Prod.fst_mul] at this
      rw [mul_sub, mul_one, this, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h2 : (e.1.2 : PowerSeries K) = 0 ∨ (e.1.2 : PowerSeries K) = 1 := by
    have hmul : (e.1.2 : PowerSeries K) * ((e.1.2 : PowerSeries K) - 1) = 0 := by
      have := congrArg (fun y : crossAffinoidSubring K ↦ (y.1.2 : PowerSeries K)) he.eq
      simp only [Subring.coe_mul, Prod.snd_mul] at this
      rw [mul_sub, mul_one, this, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
  · left; exact Subtype.ext (Prod.ext (Subtype.ext h10) (Subtype.ext h20))
  · exfalso
    have h0 := e.2
    rw [mem_crossAffinoidSubring_iff, h10, h21] at h0
    simp at h0
  · exfalso
    have h0 := e.2
    rw [mem_crossAffinoidSubring_iff, h11, h20] at h0
    simp at h0
  · right; exact Subtype.ext (Prod.ext (Subtype.ext h11) (Subtype.ext h21))

/-- First projection $\varphi \colon K\langle X\rangle \times_K K\langle Y\rangle \to
K\langle X\rangle$, corresponding to restricting to one irreducible branch. -/
noncomputable def crossAffinoidFst :
    crossAffinoidSubring K →+* PowerSeries.IsRestricted.subring (R := K) 1 :=
  (RingHom.fst _ _).comp (crossAffinoidSubring K).subtype

@[simp, grind =]
theorem crossAffinoidFst_apply (p : crossAffinoidSubring K) : crossAffinoidFst K p = p.1.1 := by rfl

/-- The first projection is $1$-contractive for the product sup-norm. -/
theorem norm_crossAffinoidFst_le (p : crossAffinoidSubring K) :
    ‖crossAffinoidFst K p‖ ≤ 1 * ‖p‖ := by
  rw [one_mul, crossAffinoidFst_apply]
  exact le_max_left _ _

/-- The first projection is continuous. -/
theorem continuous_crossAffinoidFst : Continuous (crossAffinoidFst K) :=
  AddMonoidHomClass.continuous_of_bound (crossAffinoidFst K) 1 (norm_crossAffinoidFst_le K)

/-- The element $(0, Y) \in K\langle X\rangle \times_K K\langle Y\rangle$ vanishing on the first
branch. -/
noncomputable def crossAffinoidBranchY : crossAffinoidSubring K :=
  ⟨(0, ⟨PowerSeries.X, by
      rw [PowerSeries.X_eq]
      exact PowerSeries.isRestricted_monomial 1 1 (1 : K)⟩),
    by simp⟩

/-- `crossAffinoidBranchY K` is nonzero. -/
theorem crossAffinoidBranchY_ne_zero : crossAffinoidBranchY K ≠ 0 := by
  intro h
  have h1 := congrArg (fun y : crossAffinoidSubring K ↦ (y.1.2 : PowerSeries K).coeff 1) h
  simp [crossAffinoidBranchY] at h1

theorem crossAffinoidFst_branchY : crossAffinoidFst K (crossAffinoidBranchY K) = 0 := by rfl

/-- The branch projection `crossAffinoidFst K` is not injective. -/
theorem not_injective_crossAffinoidFst : ¬ Function.Injective (crossAffinoidFst K) := fun hinj ↦
  crossAffinoidBranchY_ne_zero K (hinj (by rw [crossAffinoidFst_branchY, map_zero]))

/-- **Sharpness of injectivity in Buzzard–Calegari Laurent intersection.**
On the connected reduced algebra $A = K\langle X\rangle \times_K K\langle Y\rangle$ with the
non-injective continuous projection $\varphi = \mathrm{pr}_1 \colon A \to K\langle X\rangle$,
the zero power series $f = 0 \in K\langle X\rangle\langle T\rangle$ and the negative-degree
Laurent monomial $g = (0, Y) T^{-1} \in A\langle T, T^{-1}\rangle$ have equal image in
$K\langle X\rangle\langle T, T^{-1}\rangle$, yet $g$ does not lie in $A\langle T\rangle$. -/
theorem crossAffinoid_laurent_intersection_counterexample :
    let f : PowerSeries.IsRestricted.subring
      (R := PowerSeries.IsRestricted.subring (R := K) 1) 1 := 0
    let g : TauCeti.Huber.twoSidedRestrictedSubmodule
      (crossAffinoidSubring K) (crossAffinoidSubring K) :=
      TauCeti.Huber.twoSidedMonomial (-1) (crossAffinoidBranchY K)
    ofRestrictedPowerSeries f =
      mapTwoSidedRestricted (crossAffinoidFst K) (continuous_crossAffinoidFst K) g ∧
    ¬ ∃ h : PowerSeries.IsRestricted.subring (R := crossAffinoidSubring K) 1,
      ofRestrictedPowerSeries h = g := by
  refine ⟨?_, ?_⟩
  · rw [map_zero, mapTwoSidedRestricted_twoSidedMonomial, crossAffinoidFst_branchY,
      TauCeti.Huber.twoSidedMonomial_zero_right]
  · rintro ⟨h, hh⟩
    have h1 := congr_fun (congrArg Subtype.val hh) (-1 : ℤ)
    rw [coe_ofRestrictedPowerSeries_neg h (by omega), TauCeti.Huber.coe_twoSidedMonomial,
      Pi.single_eq_same] at h1
    exact crossAffinoidBranchY_ne_zero K h1.symm

end SharpnessCounterexample

end PaperLib.AlgebraicGeometry
