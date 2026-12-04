module

public import PaperLib.Analysis.DirectionalMaximal.Defs
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

import Mathlib.Basic.ENNReal.Operations

/-!
# Perron Factors and Perron Capacity

This module develops the Perron factor of a finite set of real slopes, the asymptotic Perron
capacity of an arbitrary set of slopes `Ω ⊆ ℝ`, its affine invariance, the arithmetic-progression
characterization of minimal Perron factor `2`, quantitative stability under small perturbations of
homogeneous sets, and concrete benchmark computations on `ℕ⁺` and the geometric sequence
`{2⁻ⁿ : n ∈ ℕ}`.

## Main declarations

- `MeasureTheory.perronFactor`: the Perron factor of a finite set `U : Finset ℝ`, taking values
  in `[2, ∞)` in `ℝ≥0∞`, together with `perronFactor_def`, `two_le_perronFactor`,
  `perronFactor_lt_top`, `perronFactor_eq_iSup`, `ofReal_ratio_le_perronFactor`,
  `perronFactor_le_ofReal_iff`, `perronFactor_le_of_strictMono`, and affine invariance
  `perronFactor_image_affine`.
- `MeasureTheory.perronLevelInf`, `MeasureTheory.perronCapacity`: the level-`N` infimum over
  `2 ^ N`-element subsets of `Ω` and its `liminf` as `N → ∞`, with monotonicity
  (`perronLevelInf_antitone`, `perronCapacity_antitone`), finiteness divergence
  (`perronCapacity_eq_top_of_finite`), affine invariance (`perronLevelInf_image_affine`,
  `perronCapacity_image_affine`), upper-bound criteria (`perronCapacity_le_of_eventually_exists`,
  `perronCapacity_le_of_forall_pos_exists`), and witness extraction
  (`exists_strictMono_perronFactor_lt_two_mul`).
- `MeasureTheory.perronFactor_eq_two_iff`: characterization of nonempty finite sets with
  Perron factor `2` as arithmetic progressions.
- `MeasureTheory.homogeneousSet`, `MeasureTheory.perturbedHomogeneousSet`: homogeneous sets
  `{k * a | 1 ≤ k ≤ 2 ^ N}` and multiplicative perturbations `{(1 + ε x) * x | x ∈ H}`, with
  cardinality and Perron-factor estimates (`card_homogeneousSet`, `perronFactor_homogeneousSet`,
  `card_perturbedHomogeneousSet`, `perronFactor_perturbedHomogeneousSet_le_six`).
- `MeasureTheory.perronCapacity_natCast_eq_two`, `MeasureTheory.perronCapacity_geom_half_eq_top`:
  concrete benchmark witnesses achieving `2` and `⊤` respectively.
-/

public section

namespace MeasureTheory

open Set Filter Finset MeasureTheory
open scoped ENNReal NNReal Real

/-! ### Private algebraic and order helpers -/

private lemma two_le_div_add_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ x / y + y / x := by
  rw [div_add_div _ _ hy.ne' hx.ne', le_div_iff₀ (mul_pos hy hx)]
  nlinarith [sq_nonneg (x - y)]

private lemma eq_of_div_add_div_le_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x / y + y / x ≤ 2) : x = y := by
  rw [div_add_div _ _ hy.ne' hx.ne', div_le_iff₀ (mul_pos hy hx)] at h
  nlinarith [sq_nonneg (x - y)]

private lemma card_image_range_of_strictMonoOn {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMonoOn u {k : ℕ | k < n}) :
    ((Finset.range n).image u).card = n := by
  have hinj : Set.InjOn u (Finset.range n : Set ℕ) := by
    refine hu.injOn.mono ?_
    intro k hk
    simpa [Finset.mem_range] using hk
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma orderEmbOfFin_image_range_of_strictMonoOn {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMonoOn u {k : ℕ | k < n}) (i : Fin ((Finset.range n).image u).card) :
    ((Finset.range n).image u).orderEmbOfFin rfl i = u i.1 := by
  have hcard : ((Finset.range n).image u).card = n := card_image_range_of_strictMonoOn hu
  let f : Fin ((Finset.range n).image u).card → ℝ := fun j ↦ u j.1
  have hfs : ∀ j, f j ∈ (Finset.range n).image u := fun j ↦
    Finset.mem_image.2 ⟨j.1, Finset.mem_range.2 (lt_of_lt_of_eq j.2 hcard), rfl⟩
  have hmono : StrictMono f := fun j₁ j₂ hlt ↦
    hu (lt_of_lt_of_eq j₁.2 hcard) (lt_of_lt_of_eq j₂.2 hcard) hlt
  exact (congrFun (Finset.orderEmbOfFin_unique rfl hfs hmono) i).symm

private lemma image_Icc_one_eq_image_range (n : ℕ) (f : ℕ → ℝ) :
    (Finset.Icc 1 n).image f = (Finset.range n).image (fun k ↦ f (k + 1)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
    exact ⟨k - 1, by omega, by congr 1; omega⟩
  · rintro ⟨k, hkn, rfl⟩
    exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩

/-! ### Perron factor -/

/-- The **Perron factor** of a finite set of real numbers `U`, defined as the maximum of `2` and
the supremum of `d₂ / d₁ + d₁ / d₂` over all equally spaced triples `u_k < u_{k+l} < u_{k+2l}`
in the sorted enumeration of `U`, where `d₁ = u_{k+l} - u_k` and `d₂ = u_{k+2l} - u_{k+l}`.
Taking `max 2` ensures `perronFactor U ∈ [2, ∞)` even when `U.card ≤ 2`. -/
noncomputable def perronFactor (U : Finset ℝ) : ℝ≥0∞ :=
  max 2 (⨆ (k : ℕ) (l : ℕ) (_ : 0 < l) (h : k + 2 * l < U.card),
    let e := U.orderEmbOfFin rfl
    let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
    let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
    ENNReal.ofReal (d₂ / d₁ + d₁ / d₂))

/-- Definitional unfolding of `perronFactor`. -/
theorem perronFactor_def (U : Finset ℝ) :
    perronFactor U =
      max 2 (⨆ (k : ℕ) (l : ℕ) (_ : 0 < l) (h : k + 2 * l < U.card),
        let e := U.orderEmbOfFin rfl
        let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
        let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
        ENNReal.ofReal (d₂ / d₁ + d₁ / d₂)) := by
  rfl

/-- Every finite set of real numbers has Perron factor at least `2`. -/
theorem two_le_perronFactor (U : Finset ℝ) : 2 ≤ perronFactor U :=
  le_max_left _ _

@[simp, grind =]
theorem perronFactor_empty : perronFactor ∅ = 2 := by
  rw [perronFactor_def]
  refine max_eq_left ?_
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ ?_
  simp at h

@[simp, grind =]
theorem perronFactor_singleton (x : ℝ) : perronFactor {x} = 2 := by
  rw [perronFactor_def]
  refine max_eq_left ?_
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ ?_
  simp at h
  omega

/-- Every finite set of real numbers has finite Perron factor. -/
theorem perronFactor_lt_top (U : Finset ℝ) : perronFactor U < ⊤ := by
  rw [perronFactor_def]
  let S : Finset (ℕ × ℕ) := Finset.range U.card ×ˢ Finset.range U.card
  let g : ℕ × ℕ → ℝ≥0∞ := fun p ↦
    if h : 0 < p.2 ∧ p.1 + 2 * p.2 < U.card then
      let e := U.orderEmbOfFin rfl
      let d₁ := e ⟨p.1 + p.2, by omega⟩ - e ⟨p.1, by omega⟩
      let d₂ := e ⟨p.1 + 2 * p.2, h.2⟩ - e ⟨p.1 + p.2, by omega⟩
      ENNReal.ofReal (d₂ / d₁ + d₁ / d₂)
    else 0
  have hsup_le :
      (⨆ (k : ℕ) (l : ℕ) (_ : 0 < l) (h : k + 2 * l < U.card),
        let e := U.orderEmbOfFin rfl
        let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
        let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
        ENNReal.ofReal (d₂ / d₁ + d₁ / d₂)) ≤ S.sup g := by
    refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ ?_
    have hmem : (k, l) ∈ S :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
    have hval : g (k, l) =
        let e := U.orderEmbOfFin rfl
        let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
        let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
        ENNReal.ofReal (d₂ / d₁ + d₁ / d₂) := by
      simp [g, hl, h]
    exact hval ▸ Finset.le_sup (f := g) hmem
  have hS_lt : S.sup g < ⊤ := by
    rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro p _
    dsimp only [g]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  exact lt_of_le_of_lt (max_le_max_left 2 hsup_le) (max_lt (by norm_num) hS_lt)

/-- For a finite set with at least `3` elements, `perronFactor U` equals the bare supremum over
equally spaced triples without the `max 2` guard. -/
theorem perronFactor_eq_iSup {U : Finset ℝ} (hU : 3 ≤ U.card) :
    perronFactor U =
      ⨆ (k : ℕ) (l : ℕ) (_ : 0 < l) (h : k + 2 * l < U.card),
        let e := U.orderEmbOfFin rfl
        let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
        let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
        ENNReal.ofReal (d₂ / d₁ + d₁ / d₂) := by
  rw [perronFactor_def]
  refine max_eq_right ?_
  have h01 : 0 + 2 * 1 < U.card := by omega
  refine le_trans ?_
    (le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le Nat.one_pos (le_iSup_of_le h01 le_rfl))))
  let e := U.orderEmbOfFin rfl
  have hd₁ : 0 < e ⟨0 + 1, by omega⟩ - e ⟨0, by omega⟩ :=
    sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
  have hd₂ : 0 < e ⟨0 + 2 * 1, h01⟩ - e ⟨0 + 1, by omega⟩ :=
    sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2]
  exact ENNReal.ofReal_le_ofReal (two_le_div_add_div hd₂ hd₁)

/-- Each valid equally spaced triple contributes a lower bound on `perronFactor U`. -/
theorem ofReal_ratio_le_perronFactor {U : Finset ℝ} {k l : ℕ} (hl : 0 < l)
    (h : k + 2 * l < U.card) :
    let e := U.orderEmbOfFin rfl
    let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
    let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
    ENNReal.ofReal (d₂ / d₁ + d₁ / d₂) ≤ perronFactor U := by
  rw [perronFactor_def]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_
    (le_iSup_of_le k (le_iSup_of_le l (le_iSup_of_le hl (le_iSup_of_le h le_rfl))))
  rfl

/-- For `C ≥ 2`, `perronFactor U ≤ ENNReal.ofReal C` holds if and only if every equally spaced
triple in the sorted enumeration of `U` satisfies `d₂ / d₁ + d₁ / d₂ ≤ C`. -/
theorem perronFactor_le_ofReal_iff {U : Finset ℝ} {C : ℝ} (hC : 2 ≤ C) :
    perronFactor U ≤ ENNReal.ofReal C ↔
      ∀ (k l : ℕ) (_ : 0 < l) (h : k + 2 * l < U.card),
        let e := U.orderEmbOfFin rfl
        let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
        let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
        d₂ / d₁ + d₁ / d₂ ≤ C := by
  have hC0 : 0 ≤ C := by linarith
  have h2C : (2 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2]
    exact ENNReal.ofReal_le_ofReal hC
  rw [perronFactor_def, max_le_iff, and_iff_right h2C]
  simp only [iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC0]

/-- Upper bound on the Perron factor of the image of `Finset.range n` under a function `u`
strictly increasing on `{k | k < n}`. -/
theorem perronFactor_le_of_strictMono {n : ℕ} {u : ℕ → ℝ} {C : ℝ}
    (hu : StrictMonoOn u {k : ℕ | k < n}) (hC : 2 ≤ C)
    (hbound : ∀ (k l : ℕ), 0 < l → k + 2 * l < n →
      (u (k + 2 * l) - u (k + l)) / (u (k + l) - u k) +
        (u (k + l) - u k) / (u (k + 2 * l) - u (k + l)) ≤ C) :
    perronFactor ((Finset.range n).image u) ≤ ENNReal.ofReal C := by
  rw [perronFactor_le_ofReal_iff hC]
  intro k l hl h
  have hcard : ((Finset.range n).image u).card = n := card_image_range_of_strictMonoOn hu
  dsimp only
  rw [orderEmbOfFin_image_range_of_strictMonoOn hu,
    orderEmbOfFin_image_range_of_strictMonoOn hu,
    orderEmbOfFin_image_range_of_strictMonoOn hu]
  exact hbound k l hl (hcard ▸ h)

private lemma perronFactor_image_affine_le {U : Finset ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    perronFactor (U.image (fun x ↦ a * x + b)) ≤ perronFactor U := by
  have hf_inj : Function.Injective (fun x : ℝ ↦ a * x + b) := fun x y hxy ↦
    mul_left_cancel₀ ha (add_right_cancel hxy)
  have hcard : (U.image (fun x ↦ a * x + b)).card = U.card :=
    Finset.card_image_of_injective U hf_inj
  rw [perronFactor_def]
  refine max_le (two_le_perronFactor U) ?_
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ ?_
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · let g : Fin (U.image (fun x ↦ a * x + b)).card → ℝ := fun i ↦
      a * U.orderEmbOfFin rfl ⟨U.card - 1 - i.1, by omega⟩ + b
    have hgs : ∀ i, g i ∈ U.image (fun x ↦ a * x + b) := fun i ↦
      Finset.mem_image.2 ⟨_, Finset.orderEmbOfFin_mem U rfl _, rfl⟩
    have hgmono : StrictMono g := fun i j hij ↦ by
      dsimp only [g]
      have hord : U.orderEmbOfFin rfl ⟨U.card - 1 - j.1, by omega⟩ <
          U.orderEmbOfFin rfl ⟨U.card - 1 - i.1, by omega⟩ :=
        (U.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by omega))
      nlinarith
    have heq : ∀ i, (U.image (fun x ↦ a * x + b)).orderEmbOfFin rfl i = g i := fun i ↦
      (congrFun (Finset.orderEmbOfFin_unique rfl hgs hgmono) i).symm
    let k' : ℕ := U.card - 1 - (k + 2 * l)
    have hk' : k' + 2 * l < U.card := by omega
    have hidx0 : U.card - 1 - k = k' + 2 * l := by omega
    have hidx1 : U.card - 1 - (k + l) = k' + l := by omega
    have hidx2 : U.card - 1 - (k + 2 * l) = k' := by omega
    dsimp only
    rw [heq, heq, heq]
    dsimp only [g]
    have hm0 : (⟨U.card - 1 - k, by omega⟩ : Fin U.card) = ⟨k' + 2 * l, hk'⟩ := Fin.ext hidx0
    have hm1 : (⟨U.card - 1 - (k + l), by omega⟩ : Fin U.card) = ⟨k' + l, by omega⟩ :=
      Fin.ext hidx1
    have hm2 : (⟨U.card - 1 - (k + 2 * l), by omega⟩ : Fin U.card) = ⟨k', by omega⟩ :=
      Fin.ext hidx2
    rw [hm0, hm1, hm2]
    have hratio :
        (a * U.orderEmbOfFin rfl ⟨k', by omega⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k' + l, by omega⟩ + b)) /
        (a * U.orderEmbOfFin rfl ⟨k' + l, by omega⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k' + 2 * l, hk'⟩ + b)) +
        (a * U.orderEmbOfFin rfl ⟨k' + l, by omega⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k' + 2 * l, hk'⟩ + b)) /
        (a * U.orderEmbOfFin rfl ⟨k', by omega⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k' + l, by omega⟩ + b)) =
        (U.orderEmbOfFin rfl ⟨k' + 2 * l, hk'⟩ - U.orderEmbOfFin rfl ⟨k' + l, by omega⟩) /
        (U.orderEmbOfFin rfl ⟨k' + l, by omega⟩ - U.orderEmbOfFin rfl ⟨k', by omega⟩) +
        (U.orderEmbOfFin rfl ⟨k' + l, by omega⟩ - U.orderEmbOfFin rfl ⟨k', by omega⟩) /
        (U.orderEmbOfFin rfl ⟨k' + 2 * l, hk'⟩ - U.orderEmbOfFin rfl ⟨k' + l, by omega⟩) := by
      set x₀ := U.orderEmbOfFin rfl ⟨k', by omega⟩
      set x₁ := U.orderEmbOfFin rfl ⟨k' + l, by omega⟩
      set x₂ := U.orderEmbOfFin rfl ⟨k' + 2 * l, hk'⟩
      have hnum1 : a * x₀ + b - (a * x₁ + b) = (-a) * (x₁ - x₀) := by ring
      have hnum2 : a * x₁ + b - (a * x₂ + b) = (-a) * (x₂ - x₁) := by ring
      rw [hnum1, hnum2, mul_div_mul_left _ _ (neg_ne_zero.2 ha),
        mul_div_mul_left _ _ (neg_ne_zero.2 ha), add_comm]
    rw [hratio]
    exact ofReal_ratio_le_perronFactor hl hk'
  · let g : Fin (U.image (fun x ↦ a * x + b)).card → ℝ := fun i ↦
      a * U.orderEmbOfFin rfl ⟨i.1, by omega⟩ + b
    have hgs : ∀ i, g i ∈ U.image (fun x ↦ a * x + b) := fun i ↦
      Finset.mem_image.2 ⟨_, Finset.orderEmbOfFin_mem U rfl _, rfl⟩
    have hgmono : StrictMono g := fun i j hij ↦ by
      dsimp only [g]
      have hord : U.orderEmbOfFin rfl ⟨i.1, by omega⟩ < U.orderEmbOfFin rfl ⟨j.1, by omega⟩ :=
        (U.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)
      nlinarith
    have heq : ∀ i, (U.image (fun x ↦ a * x + b)).orderEmbOfFin rfl i = g i := fun i ↦
      (congrFun (Finset.orderEmbOfFin_unique rfl hgs hgmono) i).symm
    have hk : k + 2 * l < U.card := by omega
    dsimp only
    rw [heq, heq, heq]
    dsimp only [g]
    have hratio :
        (a * U.orderEmbOfFin rfl ⟨k + 2 * l, hk⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k + l, by omega⟩ + b)) /
        (a * U.orderEmbOfFin rfl ⟨k + l, by omega⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k, by omega⟩ + b)) +
        (a * U.orderEmbOfFin rfl ⟨k + l, by omega⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k, by omega⟩ + b)) /
        (a * U.orderEmbOfFin rfl ⟨k + 2 * l, hk⟩ + b -
          (a * U.orderEmbOfFin rfl ⟨k + l, by omega⟩ + b)) =
        (U.orderEmbOfFin rfl ⟨k + 2 * l, hk⟩ - U.orderEmbOfFin rfl ⟨k + l, by omega⟩) /
        (U.orderEmbOfFin rfl ⟨k + l, by omega⟩ - U.orderEmbOfFin rfl ⟨k, by omega⟩) +
        (U.orderEmbOfFin rfl ⟨k + l, by omega⟩ - U.orderEmbOfFin rfl ⟨k, by omega⟩) /
        (U.orderEmbOfFin rfl ⟨k + 2 * l, hk⟩ - U.orderEmbOfFin rfl ⟨k + l, by omega⟩) := by
      set x₀ := U.orderEmbOfFin rfl ⟨k, by omega⟩
      set x₁ := U.orderEmbOfFin rfl ⟨k + l, by omega⟩
      set x₂ := U.orderEmbOfFin rfl ⟨k + 2 * l, hk⟩
      have hnum1 : a * x₁ + b - (a * x₀ + b) = a * (x₁ - x₀) := by ring
      have hnum2 : a * x₂ + b - (a * x₁ + b) = a * (x₂ - x₁) := by ring
      rw [hnum1, hnum2, mul_div_mul_left _ _ ha, mul_div_mul_left _ _ ha]
    rw [hratio]
    exact ofReal_ratio_le_perronFactor hl hk

/-- The Perron factor is invariant under every invertible affine transformation `x ↦ a * x + b`
with `a ≠ 0`. -/
theorem perronFactor_image_affine {U : Finset ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    perronFactor (U.image (fun x ↦ a * x + b)) = perronFactor U := by
  refine le_antisymm (perronFactor_image_affine_le ha b) ?_
  have hinv :
      (U.image (fun x ↦ a * x + b)).image (fun y ↦ a⁻¹ * y + -(a⁻¹ * b)) = U := by
    rw [Finset.image_image]
    have hcomp : (fun y ↦ a⁻¹ * y + -(a⁻¹ * b)) ∘ (fun x ↦ a * x + b) = id := by
      funext x
      dsimp only [Function.comp_apply, id_eq]
      field_simp [ha]
      ring
    rw [hcomp, Finset.image_id]
  calc perronFactor U
      = perronFactor ((U.image (fun x ↦ a * x + b)).image (fun y ↦ a⁻¹ * y + -(a⁻¹ * b))) := by
        rw [hinv]
    _ ≤ perronFactor (U.image (fun x ↦ a * x + b)) :=
        perronFactor_image_affine_le (inv_ne_zero ha) (-(a⁻¹ * b))

/-! ### Perron capacity -/

/-- The infimum of `perronFactor U` over all `2 ^ N`-element finite subsets `U` of `Ω`.
Evaluates to `⊤` when `Ω` has fewer than `2 ^ N` elements. -/
noncomputable def perronLevelInf (Ω : Set ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ (U : Finset ℝ) (_ : (U : Set ℝ) ⊆ Ω) (_ : U.card = 2 ^ N), perronFactor U

/-- The **Perron capacity** of a set of real slopes `Ω`, defined as
`liminf_{N → ∞} inf_{U ⊆ Ω, #U = 2^N} perronFactor U` in `[2, ∞]`. -/
noncomputable def perronCapacity (Ω : Set ℝ) : ℝ≥0∞ :=
  Filter.liminf (perronLevelInf Ω) Filter.atTop

/-- Definitional unfolding of `perronLevelInf`. -/
theorem perronLevelInf_def (Ω : Set ℝ) (N : ℕ) :
    perronLevelInf Ω N =
      ⨅ (U : Finset ℝ) (_ : (U : Set ℝ) ⊆ Ω) (_ : U.card = 2 ^ N), perronFactor U := by
  rfl

/-- Definitional unfolding of `perronCapacity`. -/
theorem perronCapacity_def (Ω : Set ℝ) :
    perronCapacity Ω = Filter.liminf (perronLevelInf Ω) Filter.atTop := by
  rfl

/-- Every level-`N` Perron infimum is at least `2`. -/
theorem two_le_perronLevelInf (Ω : Set ℝ) (N : ℕ) : 2 ≤ perronLevelInf Ω N :=
  le_iInf fun U ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ two_le_perronFactor U

/-- Every set of real slopes has Perron capacity at least `2`. -/
theorem two_le_perronCapacity (Ω : Set ℝ) : 2 ≤ perronCapacity Ω := by
  rw [perronCapacity_def]
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    (Eventually.of_forall (two_le_perronLevelInf Ω))

/-- The level-`N` Perron infimum is antitone with respect to set inclusion. -/
theorem perronLevelInf_antitone {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) (N : ℕ) :
    perronLevelInf Ω₂ N ≤ perronLevelInf Ω₁ N :=
  le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hcard ↦
    iInf_le_of_le U (iInf_le_of_le (hU.trans h) (iInf_le_of_le hcard le_rfl))

/-- Perron capacity is antitone with respect to set inclusion. -/
theorem perronCapacity_antitone {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) :
    perronCapacity Ω₂ ≤ perronCapacity Ω₁ := by
  rw [perronCapacity_def, perronCapacity_def]
  exact Filter.liminf_le_liminf (Eventually.of_forall (perronLevelInf_antitone h))

/-- Every finite set of slopes has infinite (`⊤`) Perron capacity. -/
theorem perronCapacity_eq_top_of_finite {Ω : Set ℝ} (hΩ : Ω.Finite) :
    perronCapacity Ω = ⊤ := by
  have hev : perronLevelInf Ω =ᶠ[atTop] fun _ ↦ (⊤ : ℝ≥0∞) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨hΩ.toFinset.card, fun N hN ↦ ?_⟩
    rw [perronLevelInf_def, iInf_eq_top]
    intro U
    rw [iInf_eq_top]
    intro hU
    rw [iInf_eq_top]
    intro hcard
    exfalso
    have hsub : U ⊆ hΩ.toFinset := fun x hx ↦ hΩ.mem_toFinset.2 (hU hx)
    have hle : U.card ≤ hΩ.toFinset.card := Finset.card_le_card hsub
    have hlt : hΩ.toFinset.card < 2 ^ N :=
      lt_of_le_of_lt hN Nat.lt_two_pow_self
    omega
  rw [perronCapacity_def, Filter.liminf_congr hev, Filter.liminf_const]

@[simp, grind =]
theorem perronCapacity_empty : perronCapacity ∅ = ⊤ :=
  perronCapacity_eq_top_of_finite Set.finite_empty

private lemma perronLevelInf_image_affine_le {Ω : Set ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) (N : ℕ) :
    perronLevelInf ((fun x ↦ a * x + b) '' Ω) N ≤ perronLevelInf Ω N := by
  let f : ℝ → ℝ := fun x ↦ a * x + b
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    dsimp only [f] at hxy
    exact mul_left_cancel₀ ha (add_right_cancel hxy)
  refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hcard ↦ ?_
  have hsub : ((U.image f : Finset ℝ) : Set ℝ) ⊆ f '' Ω := by
    rw [Finset.coe_image]
    exact Set.image_mono hU
  have hcard' : (U.image f).card = 2 ^ N := by
    rw [Finset.card_image_of_injective U hf_inj, hcard]
  calc perronLevelInf (f '' Ω) N
      ≤ perronFactor (U.image f) :=
        iInf_le_of_le (U.image f) (iInf_le_of_le hsub (iInf_le_of_le hcard' le_rfl))
    _ = perronFactor U := perronFactor_image_affine ha b

/-- The level-`N` Perron infimum is invariant under every invertible affine map `x ↦ a * x + b`
with `a ≠ 0`. -/
theorem perronLevelInf_image_affine {Ω : Set ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) (N : ℕ) :
    perronLevelInf ((fun x ↦ a * x + b) '' Ω) N = perronLevelInf Ω N := by
  refine le_antisymm (perronLevelInf_image_affine_le ha b N) ?_
  have hinv : (fun y ↦ a⁻¹ * y + -(a⁻¹ * b)) '' ((fun x ↦ a * x + b) '' Ω) = Ω := by
    rw [← Set.image_comp]
    have hcomp : (fun y ↦ a⁻¹ * y + -(a⁻¹ * b)) ∘ (fun x ↦ a * x + b) = id := by
      funext x
      dsimp only [Function.comp_apply, id_eq]
      field_simp [ha]
      ring
    rw [hcomp, Set.image_id]
  calc perronLevelInf Ω N
      = perronLevelInf ((fun y ↦ a⁻¹ * y + -(a⁻¹ * b)) '' ((fun x ↦ a * x + b) '' Ω)) N := by
        rw [hinv]
    _ ≤ perronLevelInf ((fun x ↦ a * x + b) '' Ω) N :=
        perronLevelInf_image_affine_le (inv_ne_zero ha) (-(a⁻¹ * b)) N

/-- Perron capacity is invariant under every invertible affine transformation `x ↦ a * x + b`
with `a ≠ 0`. -/
theorem perronCapacity_image_affine {Ω : Set ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    perronCapacity ((fun x ↦ a * x + b) '' Ω) = perronCapacity Ω := by
  rw [perronCapacity_def, perronCapacity_def]
  congr 1
  funext N
  exact perronLevelInf_image_affine ha b N

/-- If eventually for all sufficiently large `N` there exists a `2 ^ N`-element subset `U ⊆ Ω`
with `perronFactor U ≤ C`, then `perronCapacity Ω ≤ C`. -/
theorem perronCapacity_le_of_eventually_exists {Ω : Set ℝ} {C : ℝ≥0∞}
    (h : ∀ᶠ N in atTop, ∃ U : Finset ℝ,
      (U : Set ℝ) ⊆ Ω ∧ U.card = 2 ^ N ∧ perronFactor U ≤ C) :
    perronCapacity Ω ≤ C := by
  have hev : ∀ᶠ N in atTop, perronLevelInf Ω N ≤ C :=
    h.mono fun N ⟨U, hU, hcard, hle⟩ ↦
      (iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le hcard le_rfl))).trans hle
  rw [perronCapacity_def]
  calc Filter.liminf (perronLevelInf Ω) atTop
      ≤ Filter.liminf (fun _ : ℕ ↦ C) atTop := Filter.liminf_le_liminf hev
    _ = C := Filter.liminf_const C

/-- If for every `N ≥ 1` there exists a `2 ^ N`-element subset `U ⊆ Ω` with `perronFactor U ≤ C`,
then `perronCapacity Ω ≤ C`. -/
theorem perronCapacity_le_of_forall_pos_exists {Ω : Set ℝ} {C : ℝ≥0∞}
    (h : ∀ N : ℕ, 1 ≤ N → ∃ U : Finset ℝ,
      (U : Set ℝ) ⊆ Ω ∧ U.card = 2 ^ N ∧ perronFactor U ≤ C) :
    perronCapacity Ω ≤ C :=
  perronCapacity_le_of_eventually_exists (Filter.eventually_atTop.2 ⟨1, h⟩)

/-- Whenever `perronCapacity Ω < ⊤`, there exist a strictly increasing sequence of positive
integers `N : ℕ → ℕ` and subsets `U k ⊆ Ω` of cardinality `2 ^ (N k)` with
`perronFactor (U k) < 2 * perronCapacity Ω`. -/
theorem exists_strictMono_perronFactor_lt_two_mul {Ω : Set ℝ} (hP : perronCapacity Ω < ⊤) :
    ∃ (N : ℕ → ℕ) (U : ℕ → Finset ℝ), StrictMono N ∧ (∀ k, 1 ≤ N k) ∧
      (∀ k, (U k : Set ℝ) ⊆ Ω ∧ (U k).card = 2 ^ (N k) ∧
        perronFactor (U k) < 2 * perronCapacity Ω) := by
  classical
  have hP0 : perronCapacity Ω ≠ 0 := by
    have h2 := two_le_perronCapacity Ω
    intro h0
    rw [h0] at h2
    exact absurd h2 (by norm_num)
  have hlt_two : perronCapacity Ω < 2 * perronCapacity Ω := by
    rw [two_mul]
    exact ENNReal.lt_add_right hP.ne hP0
  have hfreq : ∃ᶠ n in atTop, perronLevelInf Ω n < 2 * perronCapacity Ω :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_two
  have hstep : ∀ m : ℕ, ∃ n ≥ m, ∃ U : Finset ℝ,
      (U : Set ℝ) ⊆ Ω ∧ U.card = 2 ^ n ∧ perronFactor U < 2 * perronCapacity Ω := by
    intro m
    obtain ⟨n, hnm, hn⟩ := Filter.frequently_atTop.1 hfreq m
    rw [perronLevelInf_def] at hn
    simp only [iInf_lt_iff] at hn
    obtain ⟨U, hU, hcard, hlt⟩ := hn
    exact ⟨n, hnm, U, hU, hcard, hlt⟩
  let N : ℕ → ℕ := Nat.rec (hstep 1).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  have hN_spec : ∀ k, (if k = 0 then 1 ≤ N k else True) ∧
      ∃ U : Finset ℝ, (U : Set ℝ) ⊆ Ω ∧ U.card = 2 ^ (N k) ∧
        perronFactor U < 2 * perronCapacity Ω := by
    intro k
    cases k with
    | zero =>
      exact ⟨(hstep 1).choose_spec.1, (hstep 1).choose_spec.2⟩
    | succ k =>
      exact ⟨trivial, (hstep (N k + 1)).choose_spec.2⟩
  have hN_mono : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep (N k + 1)).choose_spec.1
  have hN_pos : ∀ k, 1 ≤ N k := by
    intro k
    induction k with
    | zero => exact (hN_spec 0).1
    | succ k ih => exact le_trans ih (hN_mono (Nat.lt_succ_self k)).le
  refine ⟨N, fun k ↦ (hN_spec k).2.choose, hN_mono, hN_pos, fun k ↦ (hN_spec k).2.choose_spec⟩

/-! ### Arithmetic progression characterization -/

/-- A nonempty finite set of real numbers has Perron factor `2` if and only if it is an
arithmetic progression of the form `{a + k * δ | 1 ≤ k ≤ U.card}` with `δ > 0`. -/
theorem perronFactor_eq_two_iff {U : Finset ℝ} (hU : U.Nonempty) :
    perronFactor U = 2 ↔
      ∃ (a δ : ℝ), 0 < δ ∧ U = (Finset.Icc 1 U.card).image (fun k : ℕ ↦ a + (k : ℝ) * δ) := by
  constructor
  · intro hP
    by_cases hcard : 2 ≤ U.card
    · let e := U.orderEmbOfFin rfl
      set δ : ℝ := e ⟨1, by omega⟩ - e ⟨0, by omega⟩
      set a : ℝ := e ⟨0, by omega⟩ - δ
      have hδ : 0 < δ := sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
      have hle2 : ∀ (k l : ℕ) (_ : 0 < l) (h : k + 2 * l < U.card),
          let d₁ := e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩
          let d₂ := e ⟨k + 2 * l, h⟩ - e ⟨k + l, by omega⟩
          d₂ / d₁ + d₁ / d₂ ≤ 2 := by
        have hP' : perronFactor U ≤ ENNReal.ofReal 2 := by
          rw [hP]
          norm_num
        exact (perronFactor_le_ofReal_iff le_rfl).1 hP'
      have he : ∀ (m : ℕ) (hm : m < U.card), e ⟨m, hm⟩ = a + ((m + 1 : ℕ) : ℝ) * δ := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro hm
          match m with
          | 0 =>
            dsimp only [a]
            push_cast
            ring
          | 1 =>
            dsimp only [a, δ]
            push_cast
            ring
          | m + 2 =>
            have hm0 : m < U.card := by omega
            have hm1 : m + 1 < U.card := by omega
            have h0 := ih m (by omega) hm0
            have h1 := ih (m + 1) (by omega) hm1
            have hd₁ : 0 < e ⟨m + 1, hm1⟩ - e ⟨m, hm0⟩ :=
              sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
            have hd₂ : 0 < e ⟨m + 2, hm⟩ - e ⟨m + 1, hm1⟩ :=
              sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
            have hratio : (e ⟨m + 2, hm⟩ - e ⟨m + 1, hm1⟩) / (e ⟨m + 1, hm1⟩ - e ⟨m, hm0⟩) +
                (e ⟨m + 1, hm1⟩ - e ⟨m, hm0⟩) / (e ⟨m + 2, hm⟩ - e ⟨m + 1, hm1⟩) ≤ 2 :=
              hle2 m 1 Nat.one_pos (by omega)
            have heqd : e ⟨m + 2, hm⟩ - e ⟨m + 1, hm1⟩ = e ⟨m + 1, hm1⟩ - e ⟨m, hm0⟩ :=
              eq_of_div_add_div_le_two hd₂ hd₁ hratio
            rw [h0, h1] at heqd
            push_cast at heqd ⊢
            linarith
      refine ⟨a, δ, hδ, ?_⟩
      ext x
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin U rfl, Set.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i.1 + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        exact (he i.1 i.2).symm
      · rintro ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨k - 1, by omega⟩, ?_⟩
        rw [he (k - 1) (by omega)]
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
    · have hcard1 : U.card = 1 := by
        have hpos := hU.card_pos
        omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard1
      refine ⟨x - 1, 1, zero_lt_one, ?_⟩
      ext y
      simp
  · rintro ⟨a, δ, hδ, hUeq⟩
    refine le_antisymm ?_ (two_le_perronFactor U)
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, hUeq, image_Icc_one_eq_image_range]
    refine perronFactor_le_of_strictMono ?_ le_rfl ?_
    · intro i _ j _ hij
      have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij
      push_cast
      nlinarith
    · intro k l hl _
      have hl' : (0 : ℝ) < (l : ℝ) * δ := mul_pos (Nat.cast_pos.2 hl) hδ
      have h1 : a + ((k + l + 1 : ℕ) : ℝ) * δ - (a + ((k + 1 : ℕ) : ℝ) * δ) = (l : ℝ) * δ := by
        push_cast
        ring
      have h2' : a + ((k + 2 * l + 1 : ℕ) : ℝ) * δ - (a + ((k + l + 1 : ℕ) : ℝ) * δ) =
          (l : ℝ) * δ := by
        push_cast
        ring
      rw [h1, h2', div_self hl'.ne']
      norm_num

/-! ### Homogeneous sets and small perturbations -/

/-- The homogeneous set `{k * a | 1 ≤ k ≤ 2 ^ N}` of `2 ^ N` multiples of `a`. -/
noncomputable def homogeneousSet (a : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (2 ^ N)).image (fun k : ℕ ↦ (k : ℝ) * a)

/-- The multiplicatively perturbed homogeneous set `{(1 + ε x) * x | x ∈ homogeneousSet a N}`. -/
noncomputable def perturbedHomogeneousSet (a : ℝ) (N : ℕ) (ε : ℝ → ℝ) : Finset ℝ :=
  (homogeneousSet a N).image (fun x ↦ (1 + ε x) * x)

/-- Definitional unfolding of `homogeneousSet`. -/
theorem homogeneousSet_def (a : ℝ) (N : ℕ) :
    homogeneousSet a N = (Finset.Icc 1 (2 ^ N)).image (fun k : ℕ ↦ (k : ℝ) * a) := by
  rfl

/-- Definitional unfolding of `perturbedHomogeneousSet`. -/
theorem perturbedHomogeneousSet_def (a : ℝ) (N : ℕ) (ε : ℝ → ℝ) :
    perturbedHomogeneousSet a N ε = (homogeneousSet a N).image (fun x ↦ (1 + ε x) * x) := by
  rfl

@[simp, grind =]
theorem mem_homogeneousSet_iff {a x : ℝ} {N : ℕ} :
    x ∈ homogeneousSet a N ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ N ∧ (k : ℝ) * a = x := by
  simp only [homogeneousSet_def, Finset.mem_image, Finset.mem_Icc, and_assoc]

@[simp, grind =]
theorem mem_perturbedHomogeneousSet_iff {a y : ℝ} {N : ℕ} {ε : ℝ → ℝ} :
    y ∈ perturbedHomogeneousSet a N ε ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ N ∧ (1 + ε ((k : ℝ) * a)) * ((k : ℝ) * a) = y := by
  simp only [perturbedHomogeneousSet_def, Finset.mem_image, mem_homogeneousSet_iff]
  constructor
  · rintro ⟨x, ⟨k, hk1, hk2, rfl⟩, rfl⟩
    exact ⟨k, hk1, hk2, rfl⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨(k : ℝ) * a, ⟨k, hk1, hk2, rfl⟩, rfl⟩

/-- For `a > 0`, `homogeneousSet a N` has cardinality `2 ^ N`. -/
theorem card_homogeneousSet {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (homogeneousSet a N).card = 2 ^ N := by
  rw [homogeneousSet_def, Finset.card_image_of_injective]
  · simp
  · intro m n hmn
    exact Nat.cast_injective (mul_right_cancel₀ ha.ne' hmn)

/-- For `a > 0`, `homogeneousSet a N` has minimal Perron factor `2`. -/
theorem perronFactor_homogeneousSet {a : ℝ} (ha : 0 < a) (N : ℕ) :
    perronFactor (homogeneousSet a N) = 2 := by
  have hcard := card_homogeneousSet ha N
  have hne : (homogeneousSet a N).Nonempty :=
    Finset.card_pos.1 (by rw [hcard]; positivity)
  rw [perronFactor_eq_two_iff hne]
  refine ⟨0, a, ha, ?_⟩
  rw [hcard, homogeneousSet_def]
  simp

private lemma perturbedHomogeneousSet_eq_image_range (a : ℝ) (N : ℕ) (ε : ℝ → ℝ) :
    perturbedHomogeneousSet a N ε =
      (Finset.range (2 ^ N)).image
        (fun k : ℕ ↦ (1 + ε (((k + 1 : ℕ) : ℝ) * a)) * (((k + 1 : ℕ) : ℝ) * a)) := by
  ext y
  simp only [mem_perturbedHomogeneousSet_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    refine ⟨k - 1, by omega, ?_⟩
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k + 1, by omega, by omega, rfl⟩

private lemma strictMonoOn_perturbedHomogeneous {a : ℝ} (ha : 0 < a) {N : ℕ} {ε : ℝ → ℝ}
    (hε_nonneg : ∀ x ∈ homogeneousSet a N, 0 ≤ ε x)
    (hε_bound : ∀ x ∈ homogeneousSet a N, (2 : ℝ) ^ N * ε x ≤ 1 / 2) :
    StrictMonoOn
      (fun k : ℕ ↦ (1 + ε (((k + 1 : ℕ) : ℝ) * a)) * (((k + 1 : ℕ) : ℝ) * a))
      {k : ℕ | k < 2 ^ N} := by
  intro i hi j hj hij
  dsimp only [Set.mem_ofPred_eq] at hi hj
  have hmi : ((i + 1 : ℕ) : ℝ) * a ∈ homogeneousSet a N :=
    mem_homogeneousSet_iff.2 ⟨i + 1, by omega, by omega, rfl⟩
  have hmj : ((j + 1 : ℕ) : ℝ) * a ∈ homogeneousSet a N :=
    mem_homogeneousSet_iff.2 ⟨j + 1, by omega, by omega, rfl⟩
  have hεi0 : 0 ≤ ε (((i + 1 : ℕ) : ℝ) * a) := hε_nonneg _ hmi
  have hεj0 : 0 ≤ ε (((j + 1 : ℕ) : ℝ) * a) := hε_nonneg _ hmj
  have hεib : (2 : ℝ) ^ N * ε (((i + 1 : ℕ) : ℝ) * a) ≤ 1 / 2 := hε_bound _ hmi
  have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ N)
  have hdiff : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) := by
    have : i + 1 + 1 ≤ j + 1 := by omega
    have hcast : ((i + 1 + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢
    linarith
  have hterm_i : ((i + 1 : ℕ) : ℝ) * ε (((i + 1 : ℕ) : ℝ) * a) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right hi_le hεi0) hεib
  have hterm_j : 0 ≤ ((j + 1 : ℕ) : ℝ) * ε (((j + 1 : ℕ) : ℝ) * a) :=
    mul_nonneg (Nat.cast_nonneg _) hεj0
  nlinarith

/-- Under the relative perturbation bound `0 ≤ ε x` and `2 ^ N * ε x ≤ 1 / 2` on
`homogeneousSet a N`, the perturbation map preserves strict order and hence cardinality `2 ^ N`. -/
theorem card_perturbedHomogeneousSet {a : ℝ} (ha : 0 < a) {N : ℕ} {ε : ℝ → ℝ}
    (hε_nonneg : ∀ x ∈ homogeneousSet a N, 0 ≤ ε x)
    (hε_bound : ∀ x ∈ homogeneousSet a N, (2 : ℝ) ^ N * ε x ≤ 1 / 2) :
    (perturbedHomogeneousSet a N ε).card = 2 ^ N := by
  rw [perturbedHomogeneousSet_eq_image_range]
  exact card_image_range_of_strictMonoOn (strictMonoOn_perturbedHomogeneous ha hε_nonneg hε_bound)

/-- Under `0 ≤ ε x` and `2 ^ N * ε x ≤ 1 / 2` on `homogeneousSet a N` with `a > 0`, the perturbed
homogeneous set has Perron factor at most `6`. -/
theorem perronFactor_perturbedHomogeneousSet_le_six {a : ℝ} (ha : 0 < a) {N : ℕ} {ε : ℝ → ℝ}
    (hε_nonneg : ∀ x ∈ homogeneousSet a N, 0 ≤ ε x)
    (hε_bound : ∀ x ∈ homogeneousSet a N, (2 : ℝ) ^ N * ε x ≤ 1 / 2) :
    perronFactor (perturbedHomogeneousSet a N ε) ≤ 6 := by
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  rw [h6, perturbedHomogeneousSet_eq_image_range]
  let u : ℕ → ℝ := fun k ↦ (1 + ε (((k + 1 : ℕ) : ℝ) * a)) * (((k + 1 : ℕ) : ℝ) * a)
  refine perronFactor_le_of_strictMono
    (strictMonoOn_perturbedHomogeneous ha hε_nonneg hε_bound) (by norm_num) ?_
  intro k l hl hkl
  have hstep_bounds : ∀ (m : ℕ), m + l < 2 ^ N →
      ((l : ℝ) - 1 / 2) * a ≤ u (m + l) - u m ∧ u (m + l) - u m ≤ ((l : ℝ) + 1 / 2) * a := by
    intro m hml
    have hm1 : ((m + 1 : ℕ) : ℝ) * a ∈ homogeneousSet a N :=
      mem_homogeneousSet_iff.2 ⟨m + 1, by omega, by omega, rfl⟩
    have hm2 : ((m + l + 1 : ℕ) : ℝ) * a ∈ homogeneousSet a N :=
      mem_homogeneousSet_iff.2 ⟨m + l + 1, by omega, by omega, rfl⟩
    have hε1_0 : 0 ≤ ε (((m + 1 : ℕ) : ℝ) * a) := hε_nonneg _ hm1
    have hε2_0 : 0 ≤ ε (((m + l + 1 : ℕ) : ℝ) * a) := hε_nonneg _ hm2
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (by omega : m + 1 ≤ 2 ^ N)
    have hm2_le : ((m + l + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (by omega : m + l + 1 ≤ 2 ^ N)
    have ht1_le : ((m + 1 : ℕ) : ℝ) * ε (((m + 1 : ℕ) : ℝ) * a) ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right hm1_le hε1_0) (hε_bound _ hm1)
    have ht2_le : ((m + l + 1 : ℕ) : ℝ) * ε (((m + l + 1 : ℕ) : ℝ) * a) ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right hm2_le hε2_0) (hε_bound _ hm2)
    have ht1_0 : 0 ≤ ((m + 1 : ℕ) : ℝ) * ε (((m + 1 : ℕ) : ℝ) * a) :=
      mul_nonneg (Nat.cast_nonneg _) hε1_0
    have ht2_0 : 0 ≤ ((m + l + 1 : ℕ) : ℝ) * ε (((m + l + 1 : ℕ) : ℝ) * a) :=
      mul_nonneg (Nat.cast_nonneg _) hε2_0
    have hdiff : u (m + l) - u m =
        ((l : ℝ) + ((m + l + 1 : ℕ) : ℝ) * ε (((m + l + 1 : ℕ) : ℝ) * a) -
          ((m + 1 : ℕ) : ℝ) * ε (((m + 1 : ℕ) : ℝ) * a)) * a := by
      dsimp only [u]
      push_cast
      ring
    rw [hdiff]
    constructor <;> nlinarith
  obtain ⟨hd₁_lo, hd₁_hi⟩ := hstep_bounds k (by omega)
  obtain ⟨hd₂_lo, hd₂_hi⟩ := hstep_bounds (k + l) (by omega)
  have h2l : k + 2 * l = k + l + l := by omega
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlo_pos : 0 < ((l : ℝ) - 1 / 2) * a := mul_pos (by linarith) ha
  have hd₁_pos : 0 < u (k + l) - u k := lt_of_lt_of_le hlo_pos hd₁_lo
  have hd₂_pos : 0 < u (k + 2 * l) - u (k + l) := by
    rw [h2l]
    exact lt_of_lt_of_le hlo_pos hd₂_lo
  have hr1 : (u (k + 2 * l) - u (k + l)) / (u (k + l) - u k) ≤ 3 := by
    rw [div_le_iff₀ hd₁_pos, h2l]
    nlinarith
  have hr2 : (u (k + l) - u k) / (u (k + 2 * l) - u (k + l)) ≤ 3 := by
    rw [div_le_iff₀ hd₂_pos, h2l]
    nlinarith
  linarith

/-! ### Concrete benchmark witnesses -/

/-- The positive integers `{(n + 1 : ℝ) | n ∈ ℕ}` have minimal Perron capacity `2`. -/
theorem perronCapacity_natCast_eq_two :
    perronCapacity (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) = 2 := by
  refine le_antisymm ?_ (two_le_perronCapacity _)
  refine perronCapacity_le_of_forall_pos_exists fun N _ ↦ ?_
  refine ⟨homogeneousSet 1 N, ?_, card_homogeneousSet zero_lt_one N,
    (perronFactor_homogeneousSet zero_lt_one N).le⟩
  intro x hx
  rw [Finset.mem_coe, mem_homogeneousSet_iff] at hx
  obtain ⟨k, hk1, _, rfl⟩ := hx
  refine ⟨k - 1, ?_⟩
  have hk : k - 1 + 1 = k := by omega
  simp [hk]

/-- The geometric sequence `{(1 / 2) ^ n | n ∈ ℕ}` has infinite (`⊤`) Perron capacity. -/
theorem perronCapacity_geom_half_eq_top :
    perronCapacity (Set.range fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) = ⊤ := by
  set Ω : Set ℝ := Set.range fun n : ℕ ↦ (1 / 2 : ℝ) ^ n
  have hgap : ∀ {x y : ℝ}, x ∈ Ω → y ∈ Ω → x < y → 2 * x ≤ y := by
    rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩ hlt
    have hnm : n < m := by
      by_contra hle
      push Not at hle
      have hge : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      linarith
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc 2 * (1 / 2 : ℝ) ^ m
        ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := by linarith
      _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
  have hpos : ∀ {x : ℝ}, x ∈ Ω → 0 < x := by
    rintro x ⟨n, rfl⟩
    positivity
  have hlevel : ∀ N : ℕ, 2 ≤ N → ((N - 1 : ℕ) : ℝ≥0∞) ≤ perronLevelInf Ω N := by
    intro N hN
    refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hcard ↦ ?_
    let e := U.orderEmbOfFin rfl
    have hexp : ∀ (j i : ℕ) (h : i + j < U.card),
        (2 : ℝ) ^ j * e ⟨i, by omega⟩ ≤ e ⟨i + j, h⟩ := by
      intro j
      induction j with
      | zero =>
        intro i h
        simp
      | succ j ih =>
        intro i h
        have hstep : 2 * e ⟨i + j, by omega⟩ ≤ e ⟨i + (j + 1), h⟩ :=
          hgap (hU (Finset.orderEmbOfFin_mem U rfl _)) (hU (Finset.orderEmbOfFin_mem U rfl _))
            (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
        have hprev := ih i (by omega)
        calc (2 : ℝ) ^ (j + 1) * e ⟨i, by omega⟩
            = 2 * ((2 : ℝ) ^ j * e ⟨i, by omega⟩) := by rw [pow_succ]; ring
          _ ≤ 2 * e ⟨i + j, by omega⟩ := by linarith
          _ ≤ e ⟨i + (j + 1), h⟩ := hstep
    let l : ℕ := 2 ^ (N - 1) - 1
    have h2N : 2 * 2 ^ (N - 1) = 2 ^ N := by
      calc 2 * 2 ^ (N - 1)
          = 2 ^ (N - 1 + 1) := (pow_succ' 2 (N - 1)).symm
        _ = 2 ^ N := by congr 1; omega
    have hpow_ge : 2 ≤ 2 ^ (N - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hl_pos : 0 < l := by omega
    have h2l_lt : 0 + 2 * l < U.card := by omega
    have he0_pos : 0 < e ⟨0, by omega⟩ := hpos (hU (Finset.orderEmbOfFin_mem U rfl _))
    set d₁ := e ⟨0 + l, by omega⟩ - e ⟨0, by omega⟩
    set d₂ := e ⟨0 + 2 * l, h2l_lt⟩ - e ⟨0 + l, by omega⟩
    have hd₁_pos : 0 < d₁ := sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
    have hd₂_pos : 0 < d₂ := sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
    have hd₁_lt : d₁ < e ⟨0 + l, by omega⟩ := by dsimp only [d₁]; linarith
    have hexp_l : (2 : ℝ) ^ l * e ⟨0 + l, by omega⟩ ≤ e ⟨0 + 2 * l, h2l_lt⟩ := by
      have hidx : (⟨0 + l + l, by omega⟩ : Fin U.card) = ⟨0 + 2 * l, h2l_lt⟩ :=
        Fin.ext (show 0 + l + l = 0 + 2 * l by omega)
      have hraw := hexp l (0 + l) (by omega)
      rwa [hidx] at hraw
    have hd₂_ge : ((2 : ℝ) ^ l - 1) * e ⟨0 + l, by omega⟩ ≤ d₂ := by
      dsimp only [d₂]
      linarith
    have h2l_sub_nonneg : 0 ≤ (2 : ℝ) ^ l - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      linarith
    have hratio : (2 : ℝ) ^ l - 1 ≤ d₂ / d₁ + d₁ / d₂ := by
      have hquot : (2 : ℝ) ^ l - 1 ≤ d₂ / d₁ := by
        rw [le_div_iff₀ hd₁_pos]
        calc ((2 : ℝ) ^ l - 1) * d₁
            ≤ ((2 : ℝ) ^ l - 1) * e ⟨0 + l, by omega⟩ :=
              mul_le_mul_of_nonneg_left hd₁_lt.le h2l_sub_nonneg
          _ ≤ d₂ := hd₂_ge
      have hpos2 : 0 < d₁ / d₂ := div_pos hd₁_pos hd₂_pos
      linarith
    have hN_le_l : N - 1 ≤ l := by
      have hlt : N - 1 < 2 ^ (N - 1) := Nat.lt_two_pow_self
      omega
    have hl_le_pow : l ≤ 2 ^ l - 1 := by
      have hlt : l < 2 ^ l := Nat.lt_two_pow_self
      omega
    have hN_le_real : ((N - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ l - 1 := by
      have hnat : N - 1 + 1 ≤ 2 ^ l := by omega
      have hcast : ((N - 1 + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    calc ((N - 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((N - 1 : ℕ) : ℝ) := (ENNReal.ofReal_natCast (N - 1)).symm
      _ ≤ ENNReal.ofReal (d₂ / d₁ + d₁ / d₂) :=
          ENNReal.ofReal_le_ofReal (le_trans hN_le_real hratio)
      _ ≤ perronFactor U := ofReal_ratio_le_perronFactor hl_pos h2l_lt
  have hforall : ∀ M : ℕ, (M : ℝ≥0∞) ≤ perronCapacity Ω := by
    intro M
    rw [perronCapacity_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_atTop]
    refine ⟨max 2 (M + 1), fun N hN ↦ ?_⟩
    have h2N : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hMN : M ≤ N - 1 := by
      have : M + 1 ≤ N := le_trans (le_max_right _ _) hN
      omega
    exact le_trans (Nat.cast_le.2 hMN) (hlevel N h2N)
  by_contra hne
  obtain ⟨M, hM⟩ := exists_nat_gt (perronCapacity Ω).toReal
  have hlt : perronCapacity Ω < (M : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast M]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.2 (by
      by_contra hM0
      have hM0' : M = 0 := by omega
      rw [hM0'] at hM
      simp at hM
      linarith [ENNReal.toReal_nonneg (a := perronCapacity Ω)]))).2 hM
  exact not_le_of_gt hlt (hforall M)

/-- A strictly increasing sequence `u : ℕ → ℝ` whose Perron ratios are uniformly bounded above
by `C` generates a range with Perron capacity at most `max 2 C`, hence finite. -/
theorem perronCapacity_range_le_of_strictMono {u : ℕ → ℝ} (hu : StrictMono u) {C : ℝ}
    (hC : ∀ (k l : ℕ), 0 < l →
      (u (k + 2 * l) - u (k + l)) / (u (k + l) - u k) +
        (u (k + l) - u k) / (u (k + 2 * l) - u (k + l)) ≤ C) :
    perronCapacity (Set.range u) ≤ ENNReal.ofReal (max 2 C) := by
  refine perronCapacity_le_of_forall_pos_exists fun N _ ↦ ?_
  let U : Finset ℝ := (Finset.range (2 ^ N)).image u
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rw [Finset.card_image_of_injective _ hu.injective, Finset.card_range]
  · exact perronFactor_le_of_strictMono (hu.strictMonoOn _) (le_max_left 2 C)
      fun k l hl _ ↦ (hC k l hl).trans (le_max_right 2 C)

/-- Base case (`N = 0`, `2 ^ 0 = 1`) of the Perron tree level-set inequality: for any single
slope `s`, any oriented planar rectangle `R` of slope `s`, and any `α : ℝ`, `X = R.toSet`
satisfies the level-set bound. -/
theorem perronTree_singleton_base_case {s : ℝ} {R : PlanarRect} (hR : R.HasSlopeIn {s})
    {α : ℝ} :
    MeasurableSet R.toSet ∧ 0 < volume R.toSet ∧ volume R.toSet ≠ ⊤ ∧
      volume R.toSet ≤
        (ENNReal.ofReal (α ^ (2 * 0)) +
          perronFactor ({s} : Finset ℝ) * ENNReal.ofReal ((1 - α) ^ 2)) *
          volume {x | (1 / 4 : ℝ≥0∞) <
            directionalMaximalOp (({s} : Finset ℝ) : Set ℝ) (R.toSet.indicator 1) x} := by
  refine ⟨R.measurableSet_toSet, R.volume_toSet_pos, R.volume_toSet_ne_top, ?_⟩
  have hsub : R.toSet ⊆
      {x | (1 / 4 : ℝ≥0∞) <
        directionalMaximalOp (({s} : Finset ℝ) : Set ℝ) (R.toSet.indicator 1) x} := by
    intro x hx
    simp only [mem_ofPred_eq, directionalMaximalOp_eq_angleOp, Finset.coe_singleton]
    have havg : (volume R.toSet)⁻¹ *
        ∫⁻ y in R.toSet, ‖R.toSet.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ = 1 := by
      have hint : ∫⁻ y in R.toSet,
          ‖R.toSet.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ = volume R.toSet := by
        calc ∫⁻ y in R.toSet, ‖R.toSet.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ
            = ∫⁻ _ in R.toSet, (1 : ℝ≥0∞) := by
              refine setLIntegral_congr_fun R.measurableSet_toSet fun y hy ↦ ?_
              simp [hy]
          _ = volume R.toSet := by simp
      rw [hint, ENNReal.inv_mul_cancel R.volume_toSet_pos.ne' R.volume_toSet_ne_top]
    have hang : R.angle ∈ slopeToAngle '' ({s} : Set ℝ) :=
      (hasSlopeIn_iff_angle_mem_slopeToAngle_image R {s}).mp hR
    have hle := avg_le_directionalMaximalAngleOp (f := R.toSet.indicator 1) hang hx
    rw [havg] at hle
    exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ≥0∞) < 1) hle
  have h1_le : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (α ^ (2 * 0)) +
        perronFactor ({s} : Finset ℝ) * ENNReal.ofReal ((1 - α) ^ 2) := by
    have h0 : ENNReal.ofReal (α ^ (2 * 0)) = 1 := by simp
    rw [h0]
    exact le_self_add
  calc volume R.toSet
      = 1 * volume R.toSet := (one_mul _).symm
    _ ≤ (ENNReal.ofReal (α ^ (2 * 0)) +
          perronFactor ({s} : Finset ℝ) * ENNReal.ofReal ((1 - α) ^ 2)) *
          volume {x | (1 / 4 : ℝ≥0∞) <
            directionalMaximalOp (({s} : Finset ℝ) : Set ℝ) (R.toSet.indicator 1) x} :=
        mul_le_mul' h1_le (measure_mono hsub)

end MeasureTheory

end
