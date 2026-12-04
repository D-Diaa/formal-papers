module

public import PaperLib.Combinatorics.Additive.BehrendSphere.ConvexSphere
public import PaperLib.Combinatorics.Additive.BehrendSphere.PlaceRadix
public import PaperLib.Combinatorics.Additive.BehrendSphere.SharpExponent
public import PaperLib.Combinatorics.Additive.BehrendSphere.WeightedRoth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend Sphere Sets, Mixed-Radix Freiman Encoding, and Quantitative 3-AP Bounds

This headline textbook synthesis module unifies the integer-interval theory of Behrend's 1946
high-dimensional sphere construction (F. A. Behrend 1946, *Proc. Nat. Acad. Sci. U.S.A.* **32**,
331–332, I. Z. Ruzsa 1993, *Studia Sci. Math. Hungar.* **28**, 139–157, T. Tao & V. H. Vu 2006,
*Additive Combinatorics*, Cambridge University Press, §10.2) across its four foundational pillars:

1. `Additive.ConvexSphere`: strictly convex weighted quadratic spheres, Fermat even-power spheres,
   and Ajtai–Szemerédi two-dimensional skew corner-free lifts,
2. `Additive.PlaceRadix`: anisotropic mixed-radix place weights, signed carry-free digit
   uniqueness, and exact order-`s` Freiman isomorphisms onto integer intervals,
3. `Additive.SharpExponent`: Tao–Vu Theorem 10.6 with Behrend's sharp exponent
   `behrendExponent = 2 * √(2 * log 2)`, centered sphere `4×` mod-`4`/`8` pigeonhole concentration,
   and exact small Roth numbers `r_3(1)..r_3(9)`,
4. `Additive.WeightedRoth`: `(p, q)`-weighted three-variable equations
   `p • x + q • z = (p + q) • y`, barycentric sphere convexity, and Ruzsa's linear-vs-sublinear
   density dichotomy.

## Main declarations

* `Additive.BehrendSphereSet.mixedBehrendSet`: anisotropic `[1, ∏ b_i]` subset obtained by pushing
  a positive-definite weighted box sphere `ConvexSphere.weightedBoxSphere d w R` forward under
  `1 + PlaceRadix.mixedRadixEval b`, together with `threeAPFree_mixedBehrendSet` and
  `exists_anisotropic_behrend_subset_Icc`.
* `Additive.BehrendSphereSet.centeredBehrendSet`: `[1, (2d - 1)^n]` realization of
  `SharpExponent.centeredSphere n d R`, establishing the `4×` centered pigeonhole lower bound inside
  `Finset.Icc 1 N` (`exists_large_centeredBehrendSet_Icc`) and the exact `N = 9` witness
  `centeredBehrendSet_two_two_two` beating every uncentered sphere at `(n, d) = (2, 2)`.
* `Additive.BehrendSphereSet.fermatBoxSphere`, `Additive.BehrendSphereSet.fermatBehrendSet`:
  higher-degree Fermat `2m`-power spheres in `Behrend.box n d` and their carry-free `[1, N]`
  images (`threeAPFree_fermatBehrendSet`, `exists_large_fermatBehrendSet`).
* `Additive.BehrendSphereSet.rothDensity`: maximal 3-AP-free density `rothNumberNat N / N`,
  satisfying `eventually_behrend_rothDensity_lower_bound`, `eventually_rpow_neg_le_rothDensity`,
  and `behrend_master_asymptotic`, plus `eventually_sharp_cornerFree2D_range` upgrading the
  Ajtai–Szemerédi corner-free exponent to Behrend's sharp `2 * √(2 * log 2) + ε`.
* `Additive.BehrendSphereSet.ruzsa_three_variable_dichotomy` and
  `Additive.BehrendSphereSet.behrend_hypotheses_sharpness`: unified Ruzsa three-variable dichotomy
  and six-way necessity of every hypothesis in Behrend's theorem.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators Additive.PlaceRadix Additive.SharpExponent Additive.WeightedRoth

namespace Additive.BehrendSphereSet

/-! ### 1. Anisotropic Mixed-Radix Weighted Convex Spheres in `[1, N]` -/

/-- The anisotropic Behrend subset of `[1, ∏ i, b i]` obtained by mapping the weighted quadratic
sphere `ConvexSphere.weightedBoxSphere d w R` via `x ↦ 1 + PlaceRadix.mixedRadixEval b x`. -/
def mixedBehrendSet {n : ℕ} (d w b : Fin n → ℕ) (R : ℕ) : Finset ℕ :=
  (ConvexSphere.weightedBoxSphere d w R).image (fun x ↦ 1 + PlaceRadix.mixedRadixEval b x)

/-- Definitional unfolding of `mixedBehrendSet`. -/
theorem mixedBehrendSet_def {n : ℕ} (d w b : Fin n → ℕ) (R : ℕ) :
    mixedBehrendSet d w b R =
      (ConvexSphere.weightedBoxSphere d w R).image
        (fun x ↦ 1 + PlaceRadix.mixedRadixEval b x) := rfl

/-- Membership characterization for `mixedBehrendSet`. -/
theorem mem_mixedBehrendSet {n : ℕ} {d w b : Fin n → ℕ} {R m : ℕ} :
    m ∈ mixedBehrendSet d w b R ↔
      ∃ x ∈ ConvexSphere.weightedBoxSphere d w R, 1 + PlaceRadix.mixedRadixEval b x = m :=
  mem_image

/-- Every element of `mixedBehrendSet` is strictly positive, so `0` never belongs to it. -/
@[simp]
theorem zero_notMem_mixedBehrendSet {n : ℕ} (d w b : Fin n → ℕ) (R : ℕ) :
    0 ∉ mixedBehrendSet d w b R := by
  intro hmem
  obtain ⟨x, _, hx⟩ := mem_mixedBehrendSet.mp hmem
  omega

/-- Specializing `mixedBehrendSet` to constant box `d`, unit weights `1`, and constant base
`2 * d - 1` recovers `PlaceRadix.shiftedBehrendSet n d R`. -/
@[simp]
theorem mixedBehrendSet_const_eq_shiftedBehrendSet (n d R : ℕ) :
    mixedBehrendSet (fun _ : Fin n ↦ d) (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 2 * d - 1) R =
      PlaceRadix.shiftedBehrendSet n d R := by
  rw [mixedBehrendSet_def, ConvexSphere.weightedBoxSphere_const_one,
    PlaceRadix.shiftedBehrendSet_eq_image_mixedRadixEval]

/-- When `d i ≤ b i` coordinatewise, `mixedBehrendSet d w b R` lies inside
`Finset.Icc 1 (∏ i, b i)`. -/
theorem mixedBehrendSet_subset_Icc {n : ℕ} {d w b : Fin n → ℕ} (hdb : ∀ i, d i ≤ b i) (R : ℕ) :
    mixedBehrendSet d w b R ⊆ Finset.Icc 1 (∏ i : Fin n, b i) := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := mem_mixedBehrendSet.mp hm
  have hx_box : x ∈ PlaceRadix.mixedBox d := by
    rw [PlaceRadix.mixedBox_def]
    exact ConvexSphere.weightedBoxSphere_subset_piFinset d w R hx
  have hlt : PlaceRadix.mixedRadixEval b x < ∏ i : Fin n, b i :=
    PlaceRadix.mixedRadixEval_lt_prod_of_mem_mixedBox hdb hx_box
  exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- When `d i ≤ b i` coordinatewise, `x ↦ 1 + mixedRadixEval b x` is injective on the digit box,
so `#(mixedBehrendSet d w b R)` equals `#(ConvexSphere.weightedBoxSphere d w R)`. -/
theorem card_mixedBehrendSet {n : ℕ} {d w b : Fin n → ℕ} (hdb : ∀ i, d i ≤ b i) (R : ℕ) :
    #(mixedBehrendSet d w b R) = #(ConvexSphere.weightedBoxSphere d w R) := by
  rw [mixedBehrendSet_def]
  refine card_image_of_injOn ?_
  intro x hx y hy hxy
  have hx_box : x ∈ (PlaceRadix.mixedBox d : Set (Fin n → ℕ)) := by
    change x ∈ PlaceRadix.mixedBox d
    rw [PlaceRadix.mixedBox_def]
    exact ConvexSphere.weightedBoxSphere_subset_piFinset d w R hx
  have hy_box : y ∈ (PlaceRadix.mixedBox d : Set (Fin n → ℕ)) := by
    change y ∈ PlaceRadix.mixedBox d
    rw [PlaceRadix.mixedBox_def]
    exact ConvexSphere.weightedBoxSphere_subset_piFinset d w R hy
  have heval : PlaceRadix.mixedRadixEval b x = PlaceRadix.mixedRadixEval b y :=
    Nat.add_left_cancel hxy
  exact PlaceRadix.injOn_mixedRadixEval hdb hx_box hy_box heval

/-- Carry-free Freiman `2`-isomorphism combined with positive-definite quadratic strict convexity
makes `mixedBehrendSet d w b R` three-AP-free whenever `0 < w i`, `1 ≤ d i`, and
`2 * d i - 1 ≤ b i`. -/
theorem threeAPFree_mixedBehrendSet {n : ℕ} {d w b : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i) (R : ℕ) :
    ThreeAPFree (mixedBehrendSet d w b R : Set ℕ) := by
  have hsub : ConvexSphere.weightedBoxSphere d w R ⊆ PlaceRadix.mixedBox d := by
    rw [PlaceRadix.mixedBox_def]
    exact ConvexSphere.weightedBoxSphere_subset_piFinset d w R
  have hsph : ThreeAPFree (ConvexSphere.weightedBoxSphere d w R : Set (Fin n → ℕ)) :=
    ConvexSphere.threeAPFree_weightedBoxSphere d hw R
  have himg :
      ThreeAPFree
        (((ConvexSphere.weightedBoxSphere d w R).image (PlaceRadix.mixedRadixEval b) :
            Finset ℕ) : Set ℕ) :=
    (PlaceRadix.threeAPFree_finset_image_mixedRadixEval_iff hd hb hsub).mpr hsph
  intro u hu v hv z hz huvz
  rw [mem_coe, mem_mixedBehrendSet] at hu hv hz
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨t, ht, rfl⟩ := hz
  have hx' : PlaceRadix.mixedRadixEval b x ∈
      (((ConvexSphere.weightedBoxSphere d w R).image (PlaceRadix.mixedRadixEval b) :
          Finset ℕ) : Set ℕ) := mem_coe.mpr (mem_image_of_mem _ hx)
  have hy' : PlaceRadix.mixedRadixEval b y ∈
      (((ConvexSphere.weightedBoxSphere d w R).image (PlaceRadix.mixedRadixEval b) :
          Finset ℕ) : Set ℕ) := mem_coe.mpr (mem_image_of_mem _ hy)
  have ht' : PlaceRadix.mixedRadixEval b t ∈
      (((ConvexSphere.weightedBoxSphere d w R).image (PlaceRadix.mixedRadixEval b) :
          Finset ℕ) : Set ℕ) := mem_coe.mpr (mem_image_of_mem _ ht)
  have heq :
      PlaceRadix.mixedRadixEval b x + PlaceRadix.mixedRadixEval b t =
        PlaceRadix.mixedRadixEval b y + PlaceRadix.mixedRadixEval b y := by omega
  exact congrArg (1 + ·) (himg hx' hy' ht' heq)

/-- Every carry-free positive-weight `mixedBehrendSet d w b R` with `∏ i, b i ≤ N` bounds
`rothNumberNat N` from below. -/
theorem card_mixedBehrendSet_le_rothNumberNat {n : ℕ} {d w b : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, 2 * d i - 1 ≤ b i)
    {N : ℕ} (hN : ∏ i : Fin n, b i ≤ N) (R : ℕ) :
    #(mixedBehrendSet d w b R) ≤ rothNumberNat N := by
  have hdb : ∀ i, d i ≤ b i := fun i ↦ by
    have hdi := hd i
    have hbi := hb i
    omega
  have hsub : mixedBehrendSet d w b R ⊆ Finset.Icc 1 N :=
    (mixedBehrendSet_subset_Icc hdb R).trans (Icc_subset_Icc_right hN)
  have hfree : ThreeAPFree (mixedBehrendSet d w b R : Set ℕ) :=
    threeAPFree_mixedBehrendSet hw hd hb R
  rw [← PlaceRadix.addRothNumber_Icc_one]
  exact hfree.le_addRothNumber hsub

/-- **Anisotropic Mixed-Radix Behrend Sphere Theorem**: for any positive digit profile `d` and
positive coordinate weights `w`, choosing the minimal carry-free bases `b i = 2 * d i - 1` produces
a 3-AP-free subset `mixedBehrendSet d w b R ⊆ Icc 1 (∏ i, (2 * d i - 1))` of cardinality at least
`(∏ i, d i) / (∑ i, w i * (d i - 1)^2 + 1)`. -/
theorem exists_anisotropic_behrend_subset_Icc {n : ℕ} (d w : Fin n → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hw : ∀ i, 0 < w i) :
    ∃ R ≤ ∑ i, w i * (d i - 1) ^ 2,
      mixedBehrendSet d w (fun i ↦ 2 * d i - 1) R ⊆
        Finset.Icc 1 (∏ i : Fin n, (2 * d i - 1)) ∧
      ThreeAPFree (mixedBehrendSet d w (fun i ↦ 2 * d i - 1) R : Set ℕ) ∧
      (∏ i, (d i : ℝ)) / (((∑ i, w i * (d i - 1) ^ 2 : ℕ) : ℝ) + 1) ≤
        (#(mixedBehrendSet d w (fun i ↦ 2 * d i - 1) R) : ℝ) ∧
      #(mixedBehrendSet d w (fun i ↦ 2 * d i - 1) R) ≤
        rothNumberNat (∏ i : Fin n, (2 * d i - 1)) := by
  have hd0 : ∀ i, 0 < d i := fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (hd i)
  obtain ⟨R, hR_le, hR_card⟩ := ConvexSphere.exists_large_weightedBoxSphere d w hd0
  have hb : ∀ i, 2 * d i - 1 ≤ 2 * d i - 1 := fun _ ↦ le_rfl
  have hdb : ∀ i, d i ≤ 2 * d i - 1 := fun i ↦ by
    have hdi := hd i
    omega
  refine ⟨R, hR_le, mixedBehrendSet_subset_Icc hdb R,
    threeAPFree_mixedBehrendSet hw hd hb R, ?_,
    card_mixedBehrendSet_le_rothNumberNat hw hd hb le_rfl R⟩
  rwa [card_mixedBehrendSet hdb R]

/-- Concrete anisotropic witness: for `d = ![4, 4]`, `w = ![1, 2]`, `b = ![7, 7]`, and `R = 9`,
`mixedBehrendSet ![4, 4] ![1, 2] ![7, 7] 9 = {4, 16}` lies in `Icc 1 49` and is 3-AP-free. -/
theorem mixedBehrendSet_four_one_two_witness :
    mixedBehrendSet ![4, 4] ![1, 2] ![7, 7] 9 = {4, 16} ∧
    mixedBehrendSet ![4, 4] ![1, 2] ![7, 7] 9 ⊆ Finset.Icc 1 49 ∧
    ThreeAPFree (mixedBehrendSet ![4, 4] ![1, 2] ![7, 7] 9 : Set ℕ) := by
  have hset : mixedBehrendSet ![4, 4] ![1, 2] ![7, 7] 9 = {4, 16} := by
    rw [mixedBehrendSet_def, ConvexSphere.weightedBoxSphere_four_one_two_nine]
    decide
  refine ⟨hset, ?_, ?_⟩
  · have hsub := mixedBehrendSet_subset_Icc (d := ![4, 4]) (w := ![1, 2]) (b := ![7, 7])
      (fun (i : Fin 2) ↦ match i with | ⟨0, _⟩ => by norm_num | ⟨1, _⟩ => by norm_num) 9
    have hprod : (∏ i : Fin 2, (![7, 7] : Fin 2 → ℕ) i) = 49 := by decide
    rwa [hprod] at hsub
  · refine threeAPFree_mixedBehrendSet
      (fun (i : Fin 2) ↦ match i with | ⟨0, _⟩ => by norm_num | ⟨1, _⟩ => by norm_num)
      (fun (i : Fin 2) ↦ match i with | ⟨0, _⟩ => by norm_num | ⟨1, _⟩ => by norm_num)
      (fun (i : Fin 2) ↦ match i with | ⟨0, _⟩ => by norm_num | ⟨1, _⟩ => by norm_num) 9

/-! ### 2. Centered Spheres in `[1, N]` and the `4×` Mod-`4` Pigeonhole Improvement -/

/-- The `[1, (2d - 1)^n]` subset obtained by shifting the base-`(2d - 1)` encoding of
`SharpExponent.centeredSphere n d R` by `+ 1`. -/
def centeredBehrendSet (n d R : ℕ) : Finset ℕ :=
  (SharpExponent.centeredSphere n d R).image (fun x ↦ 1 + Behrend.map (2 * d - 1) x)

/-- Definitional unfolding of `centeredBehrendSet`. -/
theorem centeredBehrendSet_def (n d R : ℕ) :
    centeredBehrendSet n d R =
      (SharpExponent.centeredSphere n d R).image (fun x ↦ 1 + Behrend.map (2 * d - 1) x) := rfl

/-- `0` never belongs to `centeredBehrendSet n d R`. -/
@[simp]
theorem zero_notMem_centeredBehrendSet (n d R : ℕ) : 0 ∉ centeredBehrendSet n d R := by
  intro hmem
  obtain ⟨x, _, hx⟩ := mem_image.mp hmem
  omega

/-- At `d = 0` in positive dimension, `centeredBehrendSet (n + 1) 0 R` is empty. -/
@[simp]
theorem centeredBehrendSet_zero_right (n R : ℕ) : centeredBehrendSet (n + 1) 0 R = ∅ := by
  simp [centeredBehrendSet_def]

/-- `centeredBehrendSet n d R` lies in `Finset.Icc 1 ((2 * d - 1) ^ n)`. -/
theorem centeredBehrendSet_subset_Icc (n d R : ℕ) :
    centeredBehrendSet n d R ⊆ Finset.Icc 1 ((2 * d - 1) ^ n) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases n with
    | zero =>
      intro m hm
      obtain ⟨x, _, rfl⟩ := mem_image.mp hm
      have h0 : Behrend.map 0 x = 0 := by simp [Behrend.map]
      simp [h0]
    | succ m =>
      simp
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    have hx_box : x ∈ PlaceRadix.mixedBox (fun _ : Fin n ↦ d) := by
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact SharpExponent.centeredSphere_subset_box n d R hx
    have hdb : ∀ _ : Fin n, d ≤ 2 * d - 1 := fun _ ↦ by omega
    have hlt := PlaceRadix.mixedRadixEval_lt_prod_of_mem_mixedBox hdb hx_box
    rw [PlaceRadix.mixedRadixEval_const_eq_behrendMap, Finset.prod_const, Finset.card_fin] at hlt
    exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- The cardinality of `centeredBehrendSet n d R` equals `#(SharpExponent.centeredSphere n d R)`. -/
@[simp]
theorem card_centeredBehrendSet (n d R : ℕ) :
    #(centeredBehrendSet n d R) = #(SharpExponent.centeredSphere n d R) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases n with
    | zero =>
      rw [centeredBehrendSet_def]
      refine card_image_of_injOn ?_
      intro x _ y _ _
      exact Subsingleton.elim x y
    | succ m =>
      simp
  · rw [centeredBehrendSet_def]
    refine card_image_of_injOn ?_
    intro x hx y hy hxy
    have hx_box : x ∈ (PlaceRadix.mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) := by
      change x ∈ PlaceRadix.mixedBox (fun _ : Fin n ↦ d)
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact SharpExponent.centeredSphere_subset_box n d R hx
    have hy_box : y ∈ (PlaceRadix.mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) := by
      change y ∈ PlaceRadix.mixedBox (fun _ : Fin n ↦ d)
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact SharpExponent.centeredSphere_subset_box n d R hy
    have hdb : ∀ _ : Fin n, d ≤ 2 * d - 1 := fun _ ↦ by omega
    have heval :
        PlaceRadix.mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) x =
          PlaceRadix.mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) y := by
      rw [PlaceRadix.mixedRadixEval_const_eq_behrendMap]
      exact Nat.add_left_cancel hxy
    exact PlaceRadix.injOn_mixedRadixEval hdb hx_box hy_box heval

/-- `centeredBehrendSet n d R` is three-AP-free for all `n`, `d`, `R`. -/
theorem threeAPFree_centeredBehrendSet (n d R : ℕ) :
    ThreeAPFree (centeredBehrendSet n d R : Set ℕ) := by
  have himg := SharpExponent.threeAPFree_image_centeredSphere n d R
  intro u hu v hv w hw huvw
  rw [mem_coe, centeredBehrendSet_def, mem_image] at hu hv hw
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨z, hz, rfl⟩ := hw
  have hx' : Behrend.map (2 * d - 1) x ∈
      ((SharpExponent.centeredSphere n d R).image (Behrend.map (2 * d - 1)) : Set ℕ) :=
    mem_coe.mpr (mem_image_of_mem _ hx)
  have hy' : Behrend.map (2 * d - 1) y ∈
      ((SharpExponent.centeredSphere n d R).image (Behrend.map (2 * d - 1)) : Set ℕ) :=
    mem_coe.mpr (mem_image_of_mem _ hy)
  have hz' : Behrend.map (2 * d - 1) z ∈
      ((SharpExponent.centeredSphere n d R).image (Behrend.map (2 * d - 1)) : Set ℕ) :=
    mem_coe.mpr (mem_image_of_mem _ hz)
  have heq :
      Behrend.map (2 * d - 1) x + Behrend.map (2 * d - 1) z =
        Behrend.map (2 * d - 1) y + Behrend.map (2 * d - 1) y := by omega
  exact congrArg (1 + ·) (himg hx' hy' hz' heq)

/-- Whenever `(2 * d - 1) ^ n ≤ N`, `#(centeredBehrendSet n d R) ≤ addRothNumber (Icc 1 N)`. -/
theorem card_centeredBehrendSet_le_addRothNumber_Icc {n d R N : ℕ}
    (hN : (2 * d - 1) ^ n ≤ N) :
    #(centeredBehrendSet n d R) ≤ addRothNumber (Finset.Icc 1 N) :=
  (threeAPFree_centeredBehrendSet n d R).le_addRothNumber
    ((centeredBehrendSet_subset_Icc n d R).trans (Icc_subset_Icc_right hN))

/-- **Centered `[1, N]` Sphere Bound (`4×` Mod-`4` Pigeonhole Factor)**: for every `n` and `1 ≤ d`,
there exists a squared radius `R` whose `[1, (2 * d - 1) ^ n]` realization `centeredBehrendSet`
has size at least `d ^ n / (n * (d - 1) ^ 2 / 4 + 1)`. -/
theorem exists_large_centeredBehrendSet_Icc {n d : ℕ} (hd : 1 ≤ d) :
    ∃ R : ℕ,
      centeredBehrendSet n d R ⊆ Finset.Icc 1 ((2 * d - 1) ^ n) ∧
      ThreeAPFree (centeredBehrendSet n d R : Set ℕ) ∧
      ((d ^ n : ℝ) / ((n * (d - 1) ^ 2 / 4 : ℕ) + 1 : ℝ)) ≤
        (#(centeredBehrendSet n d R) : ℝ) ∧
      #(centeredBehrendSet n d R) ≤ addRothNumber (Finset.Icc 1 ((2 * d - 1) ^ n)) := by
  obtain ⟨R, hcard, _⟩ := SharpExponent.exists_large_centeredSphere (n := n) hd
  refine ⟨R, centeredBehrendSet_subset_Icc n d R, threeAPFree_centeredBehrendSet n d R, ?_,
    card_centeredBehrendSet_le_addRothNumber_Icc le_rfl⟩
  rwa [card_centeredBehrendSet]

/-- At `(n, d, R) = (2, 2, 2)`, `centeredBehrendSet 2 2 2 = {1, 2, 4, 5}` achieves cardinality `4`
inside `Icc 1 9` (`= rothNumberNat 8`), strictly exceeding `#(shiftedBehrendSet 2 2 k) ≤ 2` for
every uncentered radius `k`. -/
theorem centeredBehrendSet_two_two_two :
    centeredBehrendSet 2 2 2 = {1, 2, 4, 5} ∧
    #(centeredBehrendSet 2 2 2) = 4 ∧
    (∀ k : ℕ, #(PlaceRadix.shiftedBehrendSet 2 2 k) ≤ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have himg := SharpExponent.image_map_centeredSphere_two_two_two
    have hmap :
        centeredBehrendSet 2 2 2 =
          ((SharpExponent.centeredSphere 2 2 2).image (Behrend.map 3)).image (1 + ·) := by
      rw [centeredBehrendSet_def, Finset.image_image]
      rfl
    rw [hmap, himg]
    decide
  · rw [card_centeredBehrendSet, SharpExponent.card_centeredSphere_two_two_two]
  · intro k
    rw [PlaceRadix.card_shiftedBehrendSet]
    exact SharpExponent.card_uncentered_sphere_two_two_le k

/-! ### 3. Higher Even-Power Fermat Spheres Embedded in `[1, N]` -/

/-- The Fermat `2m`-power box sphere `{x ∈ Behrend.box n d | ∑ i, x i ^ (2 * m) = R}`. -/
def fermatBoxSphere (m n d R : ℕ) : Finset (Fin n → ℕ) :=
  (Behrend.box n d).filter (fun x ↦ ConvexSphere.natEvenPowerSum m x = R)

/-- Membership in `fermatBoxSphere m n d R`. -/
@[simp]
theorem mem_fermatBoxSphere {m n d R : ℕ} {x : Fin n → ℕ} :
    x ∈ fermatBoxSphere m n d R ↔ x ∈ Behrend.box n d ∧ ConvexSphere.natEvenPowerSum m x = R :=
  mem_filter

/-- At `m = 1`, `fermatBoxSphere 1 n d R` coincides with `Behrend.sphere n d R`. -/
@[simp]
theorem fermatBoxSphere_one_eq_behrendSphere (n d R : ℕ) :
    fermatBoxSphere 1 n d R = Behrend.sphere n d R := by
  ext x
  simp only [mem_fermatBoxSphere, Behrend.sphere, mem_filter,
    ConvexSphere.natEvenPowerSum_def, mul_one]

/-- Every `fermatBoxSphere m n d R` with `1 ≤ m` is three-AP-free. -/
theorem threeAPFree_fermatBoxSphere {m : ℕ} (hm : 1 ≤ m) (n d R : ℕ) :
    ThreeAPFree (fermatBoxSphere m n d R : Set (Fin n → ℕ)) := by
  refine (ConvexSphere.threeAPFree_setOf_natEvenPowerSum_eq (n := n) hm R).mono ?_
  intro x hx
  exact (mem_fermatBoxSphere.mp hx).2

/-- The `[1, (2 * d - 1) ^ n]` integer subset obtained by encoding `fermatBoxSphere m n d R` in
carry-free base `2 * d - 1` and shifting by `+ 1`. -/
def fermatBehrendSet (m n d R : ℕ) : Finset ℕ :=
  (fermatBoxSphere m n d R).image (fun x ↦ 1 + Behrend.map (2 * d - 1) x)

/-- At `m = 1`, `fermatBehrendSet 1 n d R` coincides with `PlaceRadix.shiftedBehrendSet n d R`. -/
@[simp]
theorem fermatBehrendSet_one_eq_shiftedBehrendSet (n d R : ℕ) :
    fermatBehrendSet 1 n d R = PlaceRadix.shiftedBehrendSet n d R := by
  rw [fermatBehrendSet, fermatBoxSphere_one_eq_behrendSphere, PlaceRadix.shiftedBehrendSet_def]

/-- `fermatBehrendSet m n d R` lies in `Finset.Icc 1 ((2 * d - 1) ^ n)`. -/
theorem fermatBehrendSet_subset_Icc (m n d R : ℕ) :
    fermatBehrendSet m n d R ⊆ Finset.Icc 1 ((2 * d - 1) ^ n) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases n with
    | zero =>
      intro u hu
      obtain ⟨x, _, rfl⟩ := mem_image.mp hu
      have h0 : Behrend.map 0 x = 0 := by simp [Behrend.map]
      simp [h0]
    | succ k =>
      intro u hu
      obtain ⟨x, hx, _⟩ := mem_image.mp hu
      have hbox := (mem_fermatBoxSphere.mp hx).1
      simp [Behrend.box] at hbox
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have hx_box : x ∈ PlaceRadix.mixedBox (fun _ : Fin n ↦ d) := by
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact (mem_fermatBoxSphere.mp hx).1
    have hdb : ∀ _ : Fin n, d ≤ 2 * d - 1 := fun _ ↦ by omega
    have hlt := PlaceRadix.mixedRadixEval_lt_prod_of_mem_mixedBox hdb hx_box
    rw [PlaceRadix.mixedRadixEval_const_eq_behrendMap, Finset.prod_const, Finset.card_fin] at hlt
    exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- The cardinality of `fermatBehrendSet m n d R` equals `#(fermatBoxSphere m n d R)`. -/
@[simp]
theorem card_fermatBehrendSet (m n d R : ℕ) :
    #(fermatBehrendSet m n d R) = #(fermatBoxSphere m n d R) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases n with
    | zero =>
      rw [fermatBehrendSet]
      exact card_image_of_injOn (fun x _ y _ _ ↦ Subsingleton.elim x y)
    | succ k =>
      have hemp : fermatBoxSphere m (k + 1) 0 R = ∅ := by
        ext x
        simp [fermatBoxSphere, Behrend.box]
      simp [fermatBehrendSet, hemp]
  · rw [fermatBehrendSet]
    refine card_image_of_injOn ?_
    intro x hx y hy hxy
    have hx_box : x ∈ (PlaceRadix.mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) := by
      change x ∈ PlaceRadix.mixedBox (fun _ : Fin n ↦ d)
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact (mem_fermatBoxSphere.mp hx).1
    have hy_box : y ∈ (PlaceRadix.mixedBox (fun _ : Fin n ↦ d) : Set (Fin n → ℕ)) := by
      change y ∈ PlaceRadix.mixedBox (fun _ : Fin n ↦ d)
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact (mem_fermatBoxSphere.mp hy).1
    have hdb : ∀ _ : Fin n, d ≤ 2 * d - 1 := fun _ ↦ by omega
    have heval :
        PlaceRadix.mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) x =
          PlaceRadix.mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1) y := by
      rw [PlaceRadix.mixedRadixEval_const_eq_behrendMap]
      exact Nat.add_left_cancel hxy
    exact PlaceRadix.injOn_mixedRadixEval hdb hx_box hy_box heval

/-- Every `fermatBehrendSet m n d R` with `1 ≤ m` is three-AP-free. -/
theorem threeAPFree_fermatBehrendSet {m : ℕ} (hm : 1 ≤ m) (n d R : ℕ) :
    ThreeAPFree (fermatBehrendSet m n d R : Set ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases n with
    | zero =>
      have hsub : (fermatBehrendSet m 0 0 R : Set ℕ).Subsingleton := by
        intro u hu v hv
        rw [mem_coe, fermatBehrendSet, mem_image] at hu hv
        obtain ⟨x, _, rfl⟩ := hu
        obtain ⟨y, _, rfl⟩ := hv
        rw [Subsingleton.elim x y]
      exact hsub.threeAPFree
    | succ k =>
      have hemp : fermatBehrendSet m (k + 1) 0 R = ∅ := by
        ext u
        simp [fermatBehrendSet, fermatBoxSphere, Behrend.box]
      rw [hemp, coe_empty]
      exact threeAPFree_empty
  · have hsub : fermatBoxSphere m n d R ⊆ PlaceRadix.mixedBox (fun _ : Fin n ↦ d) := by
      rw [PlaceRadix.mixedBox_const_eq_behrendBox]
      exact filter_subset _ _
    have hd1 : ∀ _ : Fin n, 1 ≤ d := fun _ ↦ hd
    have hb : ∀ _ : Fin n, 2 * d - 1 ≤ 2 * d - 1 := fun _ ↦ le_rfl
    have himg :
        ThreeAPFree
          (((fermatBoxSphere m n d R).image
              (PlaceRadix.mixedRadixEval (fun _ : Fin n ↦ 2 * d - 1)) : Finset ℕ) : Set ℕ) :=
      (PlaceRadix.threeAPFree_finset_image_mixedRadixEval_iff hd1 hb hsub).mpr
        (threeAPFree_fermatBoxSphere hm n d R)
    rw [PlaceRadix.mixedRadixEval_const_eq_behrendMap] at himg
    intro u hu v hv w hw huvw
    rw [mem_coe, fermatBehrendSet, mem_image] at hu hv hw
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨z, hz, rfl⟩ := hw
    have hx' : Behrend.map (2 * d - 1) x ∈
        (((fermatBoxSphere m n d R).image (Behrend.map (2 * d - 1)) : Finset ℕ) : Set ℕ) :=
      mem_coe.mpr (mem_image_of_mem _ hx)
    have hy' : Behrend.map (2 * d - 1) y ∈
        (((fermatBoxSphere m n d R).image (Behrend.map (2 * d - 1)) : Finset ℕ) : Set ℕ) :=
      mem_coe.mpr (mem_image_of_mem _ hy)
    have hz' : Behrend.map (2 * d - 1) z ∈
        (((fermatBoxSphere m n d R).image (Behrend.map (2 * d - 1)) : Finset ℕ) : Set ℕ) :=
      mem_coe.mpr (mem_image_of_mem _ hz)
    have heq :
        Behrend.map (2 * d - 1) x + Behrend.map (2 * d - 1) z =
          Behrend.map (2 * d - 1) y + Behrend.map (2 * d - 1) y := by omega
    exact congrArg (1 + ·) (himg hx' hy' hz' heq)

/-- **Fermat Even-Power Sphere Pigeonhole Bound**: for every `1 ≤ m`, `n`, and `1 ≤ d`, there exists
a `2m`-power radius `R ≤ n * (d - 1) ^ (2 * m)` such that `fermatBehrendSet m n d R` is a 3-AP-free
subset of `Icc 1 ((2 * d - 1) ^ n)` of size at least `d ^ n / (n * (d - 1) ^ (2 * m) + 1)`. -/
theorem exists_large_fermatBehrendSet {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ R ≤ n * (d - 1) ^ (2 * m),
      fermatBehrendSet m n d R ⊆ Finset.Icc 1 ((2 * d - 1) ^ n) ∧
      ThreeAPFree (fermatBehrendSet m n d R : Set ℕ) ∧
      ((d ^ n : ℝ) / ((n * (d - 1) ^ (2 * m) : ℕ) + 1 : ℝ)) ≤
        (#(fermatBehrendSet m n d R) : ℝ) := by
  let M := n * (d - 1) ^ (2 * m)
  have hmaps : ∀ x ∈ Behrend.box n d,
      ConvexSphere.natEvenPowerSum m x ∈ Finset.range (M + 1) := by
    intro x hx
    rw [mem_range, Nat.lt_succ_iff, ConvexSphere.natEvenPowerSum_def]
    have hcoord : ∀ i : Fin n, x i ^ (2 * m) ≤ (d - 1) ^ (2 * m) := by
      intro i
      have hxi : x i ≤ d - 1 := by
        have hlt := Behrend.mem_box.mp hx i
        omega
      exact Nat.pow_le_pow_left hxi (2 * m)
    calc ∑ i : Fin n, x i ^ (2 * m) ≤ ∑ _ : Fin n, (d - 1) ^ (2 * m) :=
          Finset.sum_le_sum (fun i _ ↦ hcoord i)
      _ = n * (d - 1) ^ (2 * m) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hsum :
      ∑ R ∈ Finset.range (M + 1), #(fermatBoxSphere m n d R) = #(Behrend.box n d) := by
    simpa [fermatBoxSphere] using
      (Finset.card_eq_sum_card_fiberwise (f := ConvexSphere.natEvenPowerSum m)
        (s := Behrend.box n d) (t := Finset.range (M + 1)) hmaps).symm
  have hnonempty : (Finset.range (M + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ M)⟩
  obtain ⟨R, hR_mem, hR_max⟩ :=
    exists_max_image (Finset.range (M + 1)) (fun R ↦ #(fermatBoxSphere m n d R)) hnonempty
  have hR_le : R ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hR_mem)
  refine ⟨R, hR_le, fermatBehrendSet_subset_Icc m n d R, threeAPFree_fermatBehrendSet hm n d R, ?_⟩
  rw [card_fermatBehrendSet]
  have hmul : d ^ n ≤ (M + 1) * #(fermatBoxSphere m n d R) := by
    calc d ^ n = #(Behrend.box n d) := Behrend.card_box.symm
      _ = ∑ r ∈ Finset.range (M + 1), #(fermatBoxSphere m n d r) := hsum.symm
      _ ≤ ∑ _ ∈ Finset.range (M + 1), #(fermatBoxSphere m n d R) :=
          Finset.sum_le_sum (fun r hr ↦ hR_max r hr)
      _ = (M + 1) * #(fermatBoxSphere m n d R) := by
          rw [Finset.sum_const, card_range, smul_eq_mul]
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hcast : ((d ^ n : ℕ) : ℝ) ≤ (((M + 1) * #(fermatBoxSphere m n d R) : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hcast
  linarith

/-- Concrete quartic (`2m = 4`) Fermat witness: `fermatBehrendSet 2 2 3 17 = {8, 12}` in `Icc 1 25`
encodes the quartic sphere `{![1, 2], ![2, 1]}` (`1^4 + 2^4 = 17`) in base `5`. -/
theorem fermatBehrendSet_quartic_witness :
    fermatBehrendSet 2 2 3 17 = {8, 12} ∧
    fermatBehrendSet 2 2 3 17 ⊆ Finset.Icc 1 25 ∧
    ThreeAPFree (fermatBehrendSet 2 2 3 17 : Set ℕ) := by
  refine ⟨by decide, ?_, threeAPFree_fermatBehrendSet (by norm_num) 2 3 17⟩
  simpa using fermatBehrendSet_subset_Icc 2 2 3 17

/-! ### 4. Maximal 3-AP-Free Density, Behrend Master Asymptotics, and Sharp 2D Corner-Free Lift -/

/-- The maximal 3-AP-free density `rothNumberNat N / N` on `{0, …, N - 1}` (equivalently on
`Finset.Icc 1 N`). -/
noncomputable def rothDensity (N : ℕ) : ℝ :=
  (rothNumberNat N : ℝ) / (N : ℝ)

/-- Definitional unfolding of `rothDensity`. -/
theorem rothDensity_def (N : ℕ) : rothDensity N = (rothNumberNat N : ℝ) / (N : ℝ) := rfl

/-- At `N = 0`, `rothDensity 0 = 0`. -/
@[simp]
theorem rothDensity_zero : rothDensity 0 = 0 := by
  simp [rothDensity]

/-- At `N = 1`, `rothDensity 1 = 1`. -/
@[simp]
theorem rothDensity_one : rothDensity 1 = 1 := by
  rw [rothDensity, SharpExponent.rothNumberNat_one]
  norm_num

/-- Exact small values of `rothDensity` at `N = 2, 3, 8, 9`. -/
theorem rothDensity_small_values :
    rothDensity 2 = 1 ∧ rothDensity 3 = 2 / 3 ∧
      rothDensity 8 = 1 / 2 ∧ rothDensity 9 = 5 / 9 := by
  rw [rothDensity_def, rothDensity_def, rothDensity_def, rothDensity_def,
    SharpExponent.rothNumberNat_two, SharpExponent.rothNumberNat_three,
    SharpExponent.rothNumberNat_eight, SharpExponent.rothNumberNat_nine]
  norm_num

/-- `rothDensity N` lies in `[0, 1]` for every `N : ℕ`. -/
theorem rothDensity_bounds (N : ℕ) : 0 ≤ rothDensity N ∧ rothDensity N ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [rothDensity]
    positivity
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [rothDensity, div_le_one (by positivity)]
      exact_mod_cast rothNumberNat_le N

/-- **Sharp Asymptotic Lower Bound for `rothDensity`**: for every `ε > 0`, eventually
`exp (-(behrendExponent + ε) * √(log N)) ≤ rothDensity N`. -/
theorem eventually_behrend_rothDensity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log N)) ≤ rothDensity N := by
  obtain ⟨N₁, hN₁⟩ := SharpExponent.eventually_behrend_sharp_lower_bound hε
  refine ⟨max N₁ 1, le_max_right N₁ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
    positivity
  have hbound := (hN₁ N ((le_max_left N₁ 1).trans hN)).1
  rw [rothDensity, le_div_iff₀ hN_pos, mul_comm]
  exact hbound

/-- For every `η > 0`, `rothDensity N` eventually dominates `(N : ℝ) ^ (-η)` (ruling out every
polynomial saving `N ^ (-η)` in Roth's theorem). -/
theorem eventually_rpow_neg_le_rothDensity {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, (N : ℝ) ^ (-η) ≤ rothDensity N := by
  obtain ⟨N₁, hN₁⟩ := SharpExponent.eventually_rpow_le_rothNumberNat hη
  refine ⟨max N₁ 1, le_max_right N₁ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrpow := hN₁ N ((le_max_left N₁ 1).trans hN)
  rw [rothDensity, le_div_iff₀ hN_pos]
  have hmul : (N : ℝ) ^ (-η) * (N : ℝ) = (N : ℝ) ^ (1 - η) := by
    calc (N : ℝ) ^ (-η) * (N : ℝ)
        = (N : ℝ) ^ (-η) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (-η + 1) := (Real.rpow_add hN_pos (-η) 1).symm
      _ = (N : ℝ) ^ (1 - η) := by ring_nf
  linarith

/-- **Master Behrend–Tao–Vu Quantitative Theorem**: packages `[1, N]` Roth-number equivalence,
sharp `2 * √(2 * log 2) + ε` sphere realization, `rothDensity` bound, and `N ^ (1 - η)` divergence
into a single textbook capstone statement. -/
theorem behrend_master_asymptotic {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    SharpExponent.behrendExponent = 2 * Real.sqrt (2 * Real.log 2) ∧
    (∀ N : ℕ, addRothNumber (Finset.Icc 1 N) = rothNumberNat N) ∧
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log N)) ≤ rothDensity N ∧
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ ThreeAPFree (S : Set ℕ) ∧
        (N : ℝ) * Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log N)) ≤
          (#S : ℝ)) ∧
    Tendsto (fun N : ℕ ↦ (rothNumberNat N : ℝ) / (N : ℝ) ^ (1 - η)) atTop atTop := by
  obtain ⟨N₁, hN₁⟩ := SharpExponent.eventually_behrend_sharp_lower_bound hε
  refine ⟨SharpExponent.behrendExponent_def, PlaceRadix.addRothNumber_Icc_one,
    ⟨max N₁ 1, le_max_right N₁ 1, fun N hN ↦ ?_⟩,
    SharpExponent.tendsto_rothNumberNat_div_rpow_atTop hη⟩
  have hN_ge1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨hroth, S, hS_sub, hS_free, hS_card⟩ := hN₁ N ((le_max_left N₁ 1).trans hN)
  refine ⟨?_, S, hS_sub, hS_free, hS_card⟩
  rw [rothDensity, le_div_iff₀ hN_pos, mul_comm]
  exact hroth

/-- **Sharp-Constant Ajtai–Szemerédi 2D Corner-Free Theorem**: lifting Tao–Vu Theorem 10.6 via
`ConvexSphere.exists_cornerFree2D_subset_range_of_threeAPFree` produces corner-free subsets of
`{0, …, M - 1}^2` of size at least `M^2 * exp (-(behrendExponent + ε) * √(log M))`, upgrading the
coarse exponent `4` in `ConvexSphere` to Behrend's sharp constant `2 * √(2 * log 2) + ε`. -/
theorem eventually_sharp_cornerFree2D_range {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀,
      ∃ S ⊆ Finset.range M ×ˢ Finset.range M,
        ConvexSphere.IsCornerFree2D
          ((Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) '' (S : Set (ℕ × ℕ))) ∧
        (M : ℝ) ^ 2 *
            Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log M)) ≤
          (#S : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := SharpExponent.eventually_behrend_sharp_subset_Icc (half_pos hε)
  let K : ℕ := ⌈Real.exp ((2 * Real.log 16 / ε) ^ 2)⌉₊
  let M₀ : ℕ := max (max (3 * (N₁ + 2)) 18) K
  refine ⟨M₀, le_trans (by norm_num) (le_trans (le_max_right _ 18) (le_max_left _ K)), ?_⟩
  intro M hM
  have hM_18 : 18 ≤ M := le_trans (le_max_right _ 18) (le_trans (le_max_left _ K) hM)
  have hM_N₁ : 3 * (N₁ + 2) ≤ M :=
    le_trans (le_max_left _ 18) (le_trans (le_max_left _ K) hM)
  have hM_K : K ≤ M := le_trans (le_max_right _ K) hM
  let N : ℕ := M / 3 - 1
  have hN_ge_N₁ : N₁ ≤ N := by omega
  have hN_ge5 : 5 ≤ N := by omega
  obtain ⟨A, hA_sub, hA_free, hA_card⟩ := hN₁ N hN_ge_N₁
  have hA_range : A ⊆ Finset.range (N + 1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hA_sub ha)).2)
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ :=
    ConvexSphere.exists_cornerFree2D_subset_range_of_threeAPFree
      (N := N + 1) (by omega) hA_range hA_free
  have h3N_le : 3 * (N + 1) ≤ M := by omega
  have hS_subM : S ⊆ Finset.range M ×ˢ Finset.range M :=
    hS_sub.trans (Finset.product_subset_product (Finset.range_mono h3N_le)
      (Finset.range_mono h3N_le))
  refine ⟨S, hS_subM, hS_free, ?_⟩
  have hS_real : ((#A : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ (#S : ℝ) := by exact_mod_cast hS_card
  have hM_le_4N : (M : ℝ) ≤ 4 * (N : ℝ) := by
    have hnat : M ≤ 4 * N := by omega
    exact_mod_cast hnat
  have hM_le_4N1 : (M : ℝ) ≤ 4 * ((N + 1 : ℕ) : ℝ) := by
    have hnat : M ≤ 4 * (N + 1) := by omega
    exact_mod_cast hnat
  have hN_prod : (M : ℝ) ^ 2 / 16 ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) := by nlinarith
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    have hNM : N ≤ M := by omega
    exact_mod_cast hNM
  have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (M : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hexp_N_ge :
      Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ))) ≤
        Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (N : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hpos_c : 0 ≤ SharpExponent.behrendExponent + ε / 2 :=
      le_of_lt (add_pos SharpExponent.behrendExponent_pos (half_pos hε))
    nlinarith
  have hlogM_ge : (2 * Real.log 16 / ε) ^ 2 ≤ Real.log (M : ℝ) := by
    have hK_real : Real.exp ((2 * Real.log 16 / ε) ^ 2) ≤ (M : ℝ) := by
      calc Real.exp ((2 * Real.log 16 / ε) ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
        _ ≤ (M : ℝ) := by exact_mod_cast hM_K
    have hlog_exp := Real.log_le_log (Real.exp_pos _) hK_real
    rwa [Real.log_exp] at hlog_exp
  have hsqrt_ge : 2 * Real.log 16 / ε ≤ Real.sqrt (Real.log (M : ℝ)) := by
    have hnonneg : 0 ≤ 2 * Real.log 16 / ε := by
      have hlog16 : 0 ≤ Real.log (16 : ℝ) := Real.log_nonneg (by norm_num)
      positivity
    calc 2 * Real.log 16 / ε = Real.sqrt ((2 * Real.log 16 / ε) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_le_sqrt hlogM_ge
  have heps_sqrt : Real.log 16 ≤ (ε / 2) * Real.sqrt (Real.log (M : ℝ)) := by
    have hmul := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  have h16_le : (16 : ℝ) ≤ Real.exp ((ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    calc (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((ε / 2) * Real.sqrt (Real.log (M : ℝ))) := Real.exp_le_exp.mpr heps_sqrt
  have hexp_absorb :
      Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ))) ≤
        (1 / 16 : ℝ) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    have hsplit :
        -(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ)) =
          -(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ)) +
            (ε / 2) * Real.sqrt (Real.log (M : ℝ)) := by ring
    rw [hsplit, Real.exp_add]
    have hexp_pos :
        0 < Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ))) :=
      Real.exp_pos _
    nlinarith
  calc (M : ℝ) ^ 2 *
        Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ)))
      ≤ (M : ℝ) ^ 2 * ((1 / 16 : ℝ) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_absorb (sq_nonneg _)
    _ = ((M : ℝ) ^ 2 / 16) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
        ring
    _ ≤ ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (N : ℝ))) :=
        mul_le_mul hN_prod hexp_N_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = ((N : ℝ) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (N : ℝ)))) *
          ((N + 1 : ℕ) : ℝ) := by ring
    _ ≤ (#A : ℝ) * ((N + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hA_card (by positivity)
    _ ≤ (#S : ℝ) := hS_real

/-! ### 5. Unified Ruzsa Three-Variable Dichotomy, Small Benchmarks, and Sharpness Synthesis -/

/-- At `(p, q) = (1, 1)`, `WeightedRoth.weightedRothNumber 1 1 (Finset.Icc 1 N)` coincides with
`rothNumberNat N`. -/
theorem weightedRothNumber_one_one_Icc_eq_rothNumberNat (N : ℕ) :
    WeightedRoth.weightedRothNumber 1 1 (Finset.Icc 1 N) = rothNumberNat N := by
  rw [WeightedRoth.weightedRothNumber_one_one_eq_addRothNumber, PlaceRadix.addRothNumber_Icc_one]

/-- **Ruzsa's Three-Variable Equation Dichotomy**:
1. (*Translation-invariant case `r = p + q`*): avoiding all solutions forces `S = ∅`, whereas
   avoiding nontrivial solutions (`WeightedThreeFree p q`) admits Behrend subsets of size at least
   `N * exp (-weightedBehrendConst p q * √(log N))` inside `Icc 1 N`.
2. (*Non-translation-invariant case `r ≠ p + q`*): `ruzsaResidueProg (p + q + r) N ⊆ Icc 1 N`
   avoids *every* solution `p * x + q * z = r * y` (including `x = y = z`) with positive linear
   density `≥ N / (p + q + r)`. -/
theorem ruzsa_three_variable_dichotomy {p q r N : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hN : 1 ≤ N) :
    (∀ S : Set ℕ, (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, p * x + q * z ≠ (p + q) * y) ↔ S = ∅) ∧
    (N : ℝ) * Real.exp
        (-WeightedRoth.weightedBehrendConst p q * Real.sqrt (Real.log N)) ≤
      (WeightedRoth.weightedRothNumber p q (Finset.Icc 1 N) : ℝ) ∧
    (p + q ≠ r →
      WeightedRoth.ruzsaResidueProg (p + q + r) N ⊆ Finset.Icc 1 N ∧
      (∀ x ∈ WeightedRoth.ruzsaResidueProg (p + q + r) N,
        ∀ y ∈ WeightedRoth.ruzsaResidueProg (p + q + r) N,
        ∀ z ∈ WeightedRoth.ruzsaResidueProg (p + q + r) N, p * x + q * z ≠ r * y) ∧
      N / (p + q + r) ≤ #(WeightedRoth.ruzsaResidueProg (p + q + r) N)) := by
  refine ⟨fun S ↦ ?_, WeightedRoth.weightedRothNumber_Icc_lower_bound hp hq hN, fun hne ↦ ?_⟩
  · simpa [smul_eq_mul] using
      (WeightedRoth.solution_free_iff_empty_of_add_eq (M := ℕ) (p := p) (q := q)
        (r := p + q) rfl S)
  · refine ⟨WeightedRoth.ruzsaResidueProg_subset_Icc (p + q + r) N,
      WeightedRoth.ruzsaResidueProg_solution_free_of_add_ne hp hq hr hne N, ?_⟩
    exact WeightedRoth.card_ruzsaResidueProg_ge_div (by omega) N

/-- Exact values of `rothNumberNat N` for `1 ≤ N ≤ 5`. -/
theorem rothNumberNat_benchmarks_one_to_five :
    rothNumberNat 1 = 1 ∧ rothNumberNat 2 = 2 ∧ rothNumberNat 3 = 2 ∧
      rothNumberNat 4 = 3 ∧ rothNumberNat 5 = 4 :=
  ⟨SharpExponent.rothNumberNat_one, SharpExponent.rothNumberNat_two,
    SharpExponent.rothNumberNat_three, SharpExponent.rothNumberNat_four,
    SharpExponent.rothNumberNat_five⟩

/-- Exact values of `rothNumberNat N` for `6 ≤ N ≤ 9` (`r_3(6) = r_3(7) = r_3(8) = 4`,
`r_3(9) = 5` witnessed by `{0, 1, 3, 7, 8} ⊆ range 9`). -/
theorem rothNumberNat_benchmarks_six_to_nine :
    rothNumberNat 6 = 4 ∧ rothNumberNat 7 = 4 ∧ rothNumberNat 8 = 4 ∧ rothNumberNat 9 = 5 :=
  ⟨SharpExponent.rothNumberNat_six, SharpExponent.rothNumberNat_seven,
    SharpExponent.rothNumberNat_eight, SharpExponent.rothNumberNat_nine⟩

/-- **Unified Six-Way Sharpness of Behrend's Construction**:
1. Non-strictly-convex `ℓ^1` spheres contain nontrivial 3-APs,
2. Non-strictly-convex `ℓ^∞` spheres contain nontrivial 3-APs,
3. Semidefinite zero-weight quadratic spheres (`w = ![1, 0]`) contain nontrivial 3-APs,
4. Odd-degree Fermat cubic loci (`x_0^3 + x_1^3 = 0`) contain nontrivial 3-APs,
5. Sub-critical radix `2 * 3 - 2 = 4` is injective on `Behrend.box 4 3` yet fails
   `IsAddFreimanIso 2` and creates a carry-induced 3-AP inside `Behrend.sphere 4 3 5`,
6. Sub-critical weighted radix `3 * d - 3` fails `WeightedThreeFree 2 1` for every `2 ≤ d`. -/
theorem behrend_hypotheses_sharpness :
    ¬ ThreeAPFree (({x ∈ Behrend.box 2 3 | x 0 + x 1 = 2} : Finset (Fin 2 → ℕ)) :
        Set (Fin 2 → ℕ)) ∧
    ¬ ThreeAPFree (({x ∈ Behrend.box 2 3 | max (x 0) (x 1) = 2} : Finset (Fin 2 → ℕ)) :
        Set (Fin 2 → ℕ)) ∧
    ¬ ThreeAPFree (ConvexSphere.weightedBoxSphere ![3, 3] ![1, 0] 1 : Set (Fin 2 → ℕ)) ∧
    ¬ ThreeAPFree {x : Fin 2 → ℤ | x 0 ^ 3 + x 1 ^ 3 = 0} ∧
    (Set.InjOn (Behrend.map (2 * 3 - 2)) (Behrend.box 4 3 : Set (Fin 4 → ℕ)) ∧
      ¬ ThreeAPFree (((Behrend.sphere 4 3 5).image (Behrend.map (2 * 3 - 2)) : Finset ℕ) :
          Set ℕ)) ∧
    (∀ d : ℕ, 2 ≤ d →
      ¬ WeightedRoth.WeightedThreeFree 2 1
          (((Behrend.sphere 4 d ((d - 1) ^ 2 + 1)).image
              (fun x ↦ 1 + Behrend.map (3 * d - 3) x)) : Set ℕ)) :=
  ⟨ConvexSphere.not_threeAPFree_l1BoxSphere,
    ConvexSphere.not_threeAPFree_linfBoxSphere,
    ConvexSphere.not_threeAPFree_weightedBoxSphere_deg,
    ConvexSphere.not_threeAPFree_setOf_int_cube_zero,
    ⟨PlaceRadix.injOn_behrendMap_four_box, PlaceRadix.not_threeAPFree_image_behrendSphere_four⟩,
    fun _ hd ↦ (WeightedRoth.not_weightedThreeFree_subcritical_base_two_one hd).2⟩

end Additive.BehrendSphereSet
