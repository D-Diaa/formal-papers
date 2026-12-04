module

public import PaperLib.Combinatorics.Configuration.DesarguesPlane
public import Mathlib.Basic.Real.Basic

/-!
# The Moulton Non-Desarguesian Affine Plane

Constructs the Moulton plane `(ℝ × ℝ, MoultonLine)` over `ℝ`, where lines of negative slope `m < 0`
bend at the `x`-axis (`y < 0` has slope `2 * m`), proves it satisfies the combinatorial affine
plane axioms (`Configuration.instAffinePlaneMoulton`), proves it violates Desargues' axiom
(`Configuration.MoultonLine.not_isDesarguesian`), and computes geometric addition and multiplication
on the `x`-axis explicitly, showing failure of right distributivity and skew-field axioms
(`Configuration.MoultonLine.not_right_distrib`, `Configuration.MoultonLine.not_isSkewFieldOps`).

## Main declarations

- `Configuration.MoultonLine`, `Configuration.instAffinePlaneMoulton`: the Moulton affine plane on
  `ℝ × ℝ`.
- `Configuration.MoultonLine.not_isDesarguesian`: explicit Desargues configuration counterexample
  showing `(ℝ × ℝ, MoultonLine)` is non-Desarguesian.
- `Configuration.MoultonLine.xAxisEquiv`, `Configuration.MoultonLine.lineAdd_xAxis`,
  `Configuration.MoultonLine.lineMul_xAxis`, `Configuration.MoultonLine.not_right_distrib`,
  `Configuration.MoultonLine.not_isSkewFieldOps`: failure of right distributivity
  `(1 + (-2)) * (-1)` vs `1 * (-1) + (-2) * (-1)` on the `x`-axis.
-/

public section

namespace Configuration

section MoultonModel

private noncomputable def moultonPhi (y : ℝ) : ℝ :=
  if 0 ≤ y then y else y / 2

private noncomputable def moultonPhiInv (u : ℝ) : ℝ :=
  if 0 ≤ u then u else 2 * u

private lemma moultonPhi_zero : moultonPhi 0 = 0 := by
  simp [moultonPhi]

private lemma moultonPhi_left_inv (y : ℝ) : moultonPhiInv (moultonPhi y) = y := by
  dsimp [moultonPhi, moultonPhiInv]
  split_ifs <;> linarith

private lemma moultonPhi_right_inv (u : ℝ) : moultonPhi (moultonPhiInv u) = u := by
  dsimp [moultonPhi, moultonPhiInv]
  split_ifs <;> linarith

private lemma moultonPhi_strictMono : StrictMono moultonPhi := by
  intro a b hab
  dsimp [moultonPhi]
  split_ifs <;> linarith

private lemma moultonPhi_injective : Function.Injective moultonPhi :=
  moultonPhi_strictMono.injective

private lemma moultonPhi_sub_pos_iff (y₁ y₂ : ℝ) :
    0 < moultonPhi y₂ - moultonPhi y₁ ↔ 0 < y₂ - y₁ := by
  rw [sub_pos, sub_pos, moultonPhi_strictMono.lt_iff_lt]

private lemma moultonPhi_sub_nonneg_iff (y₁ y₂ : ℝ) :
    0 ≤ moultonPhi y₂ - moultonPhi y₁ ↔ 0 ≤ y₂ - y₁ := by
  rw [sub_nonneg, sub_nonneg, moultonPhi_strictMono.le_iff_le]

/-- Lines of the Moulton plane on `ℝ × ℝ`: vertical lines `x = c`, unbent non-negative slope
lines `y = m * x + b` (`0 ≤ m`), and negative-slope lines `moultonPhi y = m * x + b` (`m < 0`)
having slope `m` in the upper half-plane `y ≥ 0` and slope `2 * m` in `y < 0`. -/
inductive MoultonLine : Type where
  /-- Vertical line `x = c`. -/
  | vertical (c : ℝ)
  /-- Non-vertical line of slope `m ≥ 0` with `y = m * x + b`. -/
  | nonneg (m : ℝ) (hm : 0 ≤ m) (b : ℝ)
  /-- Bent line of slope `m < 0` with `moultonPhi y = m * x + b`. -/
  | neg (m : ℝ) (hm : m < 0) (b : ℝ)

/-- Point-line incidence predicate for `Configuration.MoultonLine`. -/
def MoultonLine.Mem (l : MoultonLine) (p : ℝ × ℝ) : Prop :=
  match l with
  | .vertical c => p.1 = c
  | .nonneg m _ b => p.2 = m * p.1 + b
  | .neg m _ b => moultonPhi p.2 = m * p.1 + b

instance instMembershipMoultonLine : Membership (ℝ × ℝ) MoultonLine where
  mem := MoultonLine.Mem

@[simp, grind =] lemma mem_moultonVertical {c : ℝ} {p : ℝ × ℝ} :
    p ∈ MoultonLine.vertical c ↔ p.1 = c := by rfl

@[simp, grind =] lemma mem_moultonNonneg {m : ℝ} {hm : 0 ≤ m} {b : ℝ} {p : ℝ × ℝ} :
    p ∈ MoultonLine.nonneg m hm b ↔ p.2 = m * p.1 + b := by rfl

@[simp, grind =] lemma mem_moultonNeg {m : ℝ} {hm : m < 0} {b : ℝ} {p : ℝ × ℝ} :
    p ∈ MoultonLine.neg m hm b ↔ (if 0 ≤ p.2 then p.2 else p.2 / 2) = m * p.1 + b := by
  change MoultonLine.Mem (MoultonLine.neg m hm b) p ↔ _
  unfold MoultonLine.Mem moultonPhi
  rfl

private lemma mem_moultonNeg_phi {m : ℝ} {hm : m < 0} {b : ℝ} {p : ℝ × ℝ} :
    p ∈ MoultonLine.neg m hm b ↔ moultonPhi p.2 = m * p.1 + b :=
  mem_moultonNeg

private lemma moulton_ext_mem {l₁ l₂ : MoultonLine} (h : ∀ p : ℝ × ℝ, p ∈ l₁ ↔ p ∈ l₂) :
    l₁ = l₂ := by
  cases l₁ with
  | vertical c₁ =>
    cases l₂ with
    | vertical c₂ =>
      have h1 : c₁ = c₂ := (h (c₁, 0)).mp rfl
      rw [h1]
    | nonneg m hm b =>
      exfalso
      have h1 : (c₁ + 1, m * (c₁ + 1) + b) ∈ MoultonLine.vertical c₁ :=
        (h (c₁ + 1, m * (c₁ + 1) + b)).mpr rfl
      rw [mem_moultonVertical] at h1
      linarith
    | neg m hm b =>
      exfalso
      have h1 : (c₁ + 1, moultonPhiInv (m * (c₁ + 1) + b)) ∈ MoultonLine.vertical c₁ :=
        (h (c₁ + 1, moultonPhiInv (m * (c₁ + 1) + b))).mpr
          (by rw [mem_moultonNeg_phi]; exact moultonPhi_right_inv _)
      rw [mem_moultonVertical] at h1
      linarith
  | nonneg m₁ hm₁ b₁ =>
    cases l₂ with
    | vertical c₂ =>
      exfalso
      have h1 : (c₂ + 1, m₁ * (c₂ + 1) + b₁) ∈ MoultonLine.vertical c₂ :=
        (h (c₂ + 1, m₁ * (c₂ + 1) + b₁)).mp rfl
      rw [mem_moultonVertical] at h1
      linarith
    | nonneg m₂ hm₂ b₂ =>
      have hb : b₁ = b₂ := by
        have h0 := (h (0, b₁)).mp (by simp)
        rw [mem_moultonNonneg] at h0; linarith
      have hm : m₁ = m₂ := by
        have h1 := (h (1, m₁ + b₁)).mp (by simp)
        rw [mem_moultonNonneg] at h1; linarith
      subst hb hm; rfl
    | neg m₂ hm₂ b₂ =>
      exfalso
      by_cases hm0 : m₁ = 0
      · have h0 := (h (0, b₁)).mp (by simp [hm0])
        have h1 := (h (1, b₁)).mp (by simp [hm0])
        rw [mem_moultonNeg_phi] at h0 h1
        linarith
      · have hm1 : 0 < m₁ := lt_of_le_of_ne hm₁ (Ne.symm hm0)
        have h0 := (h ((-b₁) / m₁, 0)).mp (by simp; field_simp; ring)
        have h1 := (h ((1 - b₁) / m₁, 1)).mp (by simp; field_simp; ring)
        rw [mem_moultonNeg_phi] at h0 h1
        have h0' : m₂ * ((-b₁) / m₁) + b₂ = 0 := by rw [← h0, moultonPhi_zero]
        have h1' : m₂ * ((1 - b₁) / m₁) + b₂ = 1 := by
          rw [← h1]; dsimp [moultonPhi]; split_ifs <;> linarith
        have hsub : m₂ / m₁ = 1 := by
          have : m₂ * ((1 - b₁) / m₁) - m₂ * ((-b₁) / m₁) = 1 := by linarith
          convert this using 1; field_simp; ring
        have hneg : m₂ / m₁ < 0 := div_neg_of_neg_of_pos hm₂ hm1
        linarith
  | neg m₁ hm₁ b₁ =>
    cases l₂ with
    | vertical c₂ =>
      exfalso
      have h1 : (c₂ + 1, moultonPhiInv (m₁ * (c₂ + 1) + b₁)) ∈ MoultonLine.vertical c₂ :=
        (h (c₂ + 1, moultonPhiInv (m₁ * (c₂ + 1) + b₁))).mp
          (by rw [mem_moultonNeg_phi]; exact moultonPhi_right_inv _)
      rw [mem_moultonVertical] at h1
      linarith
    | nonneg m₂ hm₂ b₂ =>
      exfalso
      by_cases hm0 : m₂ = 0
      · have h0 := (h (0, b₂)).mpr (by simp [hm0])
        have h1 := (h (1, b₂)).mpr (by simp [hm0])
        rw [mem_moultonNeg_phi] at h0 h1
        linarith
      · have hm2 : 0 < m₂ := lt_of_le_of_ne hm₂ (Ne.symm hm0)
        have h0 := (h ((-b₂) / m₂, 0)).mpr (by simp; field_simp; ring)
        have h1 := (h ((1 - b₂) / m₂, 1)).mpr (by simp; field_simp; ring)
        rw [mem_moultonNeg_phi] at h0 h1
        have h0' : m₁ * ((-b₂) / m₂) + b₁ = 0 := by rw [← h0, moultonPhi_zero]
        have h1' : m₁ * ((1 - b₂) / m₂) + b₁ = 1 := by
          rw [← h1]; dsimp [moultonPhi]; split_ifs <;> linarith
        have hsub : m₁ / m₂ = 1 := by
          have : m₁ * ((1 - b₂) / m₂) - m₁ * ((-b₂) / m₂) = 1 := by linarith
          convert this using 1; field_simp; ring
        have hneg : m₁ / m₂ < 0 := div_neg_of_neg_of_pos hm₁ hm2
        linarith
    | neg m₂ hm₂ b₂ =>
      have hb : b₁ = b₂ := by
        have h0 := (h (0, moultonPhiInv b₁)).mp
          (by rw [mem_moultonNeg_phi, moultonPhi_right_inv]; ring)
        rw [mem_moultonNeg_phi, moultonPhi_right_inv] at h0; linarith
      have hm : m₁ = m₂ := by
        have h1 := (h (1, moultonPhiInv (m₁ + b₁))).mp
          (by rw [mem_moultonNeg_phi, moultonPhi_right_inv]; ring)
        rw [mem_moultonNeg_phi, moultonPhi_right_inv] at h1; linarith
      subst hb hm; rfl

private def moultonSlope : MoultonLine → Option ℝ
  | .vertical _ => none
  | .nonneg m _ _ => some m
  | .neg m _ _ => some m

private lemma moulton_exists_inter_of_slope_ne {l₁ l₂ : MoultonLine}
    (hne : moultonSlope l₁ ≠ moultonSlope l₂) : ∃ q : ℝ × ℝ, q ∈ l₁ ∧ q ∈ l₂ := by
  cases l₁ with
  | vertical c₁ =>
    cases l₂ with
    | vertical c₂ => exact False.elim (hne rfl)
    | nonneg m₂ hm₂ b₂ => exact ⟨(c₁, m₂ * c₁ + b₂), rfl, rfl⟩
    | neg m₂ hm₂ b₂ =>
      refine ⟨(c₁, moultonPhiInv (m₂ * c₁ + b₂)), rfl, ?_⟩
      rw [mem_moultonNeg_phi]; exact moultonPhi_right_inv _
  | nonneg m₁ hm₁ b₁ =>
    cases l₂ with
    | vertical c₂ => exact ⟨(c₂, m₁ * c₂ + b₁), rfl, rfl⟩
    | nonneg m₂ hm₂ b₂ =>
      have hm : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (congrArg some h))
      refine ⟨((b₂ - b₁) / (m₁ - m₂), m₁ * ((b₂ - b₁) / (m₁ - m₂)) + b₁), rfl, ?_⟩
      rw [mem_moultonNonneg]; field_simp; ring
    | neg m₂ hm₂ b₂ =>
      have h12 : m₁ - m₂ ≠ 0 := by linarith
      have h22 : m₁ - 2 * m₂ ≠ 0 := by linarith
      let x₁ := (b₂ - b₁) / (m₁ - m₂)
      let x₂ := (2 * b₂ - b₁) / (m₁ - 2 * m₂)
      by_cases hy : 0 ≤ m₁ * x₁ + b₁
      · refine ⟨(x₁, m₁ * x₁ + b₁), rfl, ?_⟩
        rw [mem_moultonNeg_phi]; dsimp [moultonPhi]
        split_ifs
        dsimp [x₁]; field_simp [h12]; ring
      · have hy2 : ¬ (0 ≤ m₁ * x₂ + b₁) := by
          have hdet1 : (m₁ * x₁ + b₁) * (m₁ - m₂) = m₁ * b₂ - m₂ * b₁ := by
            dsimp [x₁]; field_simp [h12]; ring
          have hdet2 : (m₁ * x₂ + b₁) * (m₁ - 2 * m₂) = 2 * (m₁ * b₂ - m₂ * b₁) := by
            dsimp [x₂]; field_simp [h22]; ring
          have hpos1 : 0 < m₁ - m₂ := by linarith
          have hpos2 : 0 < m₁ - 2 * m₂ := by linarith
          have hneg : m₁ * b₂ - m₂ * b₁ < 0 := by nlinarith
          intro hc; nlinarith
        refine ⟨(x₂, m₁ * x₂ + b₁), rfl, ?_⟩
        rw [mem_moultonNeg_phi]; dsimp [moultonPhi]
        split_ifs
        dsimp [x₂]; field_simp [h22]; ring
  | neg m₁ hm₁ b₁ =>
    cases l₂ with
    | vertical c₂ =>
      exact ⟨(c₂, moultonPhiInv (m₁ * c₂ + b₁)),
        by rw [mem_moultonNeg_phi]; exact moultonPhi_right_inv _, rfl⟩
    | nonneg m₂ hm₂ b₂ =>
      have h12 : m₂ - m₁ ≠ 0 := by linarith
      have h22 : m₂ - 2 * m₁ ≠ 0 := by linarith
      let x₁ := (b₁ - b₂) / (m₂ - m₁)
      let x₂ := (2 * b₁ - b₂) / (m₂ - 2 * m₁)
      by_cases hy : 0 ≤ m₂ * x₁ + b₂
      · refine ⟨(x₁, m₂ * x₁ + b₂), ?_, rfl⟩
        rw [mem_moultonNeg_phi]; dsimp [moultonPhi]
        split_ifs
        dsimp [x₁]; field_simp [h12]; ring
      · have hy2 : ¬ (0 ≤ m₂ * x₂ + b₂) := by
          have hdet1 : (m₂ * x₁ + b₂) * (m₂ - m₁) = m₂ * b₁ - m₁ * b₂ := by
            dsimp [x₁]; field_simp [h12]; ring
          have hdet2 : (m₂ * x₂ + b₂) * (m₂ - 2 * m₁) = 2 * (m₂ * b₁ - m₁ * b₂) := by
            dsimp [x₂]; field_simp [h22]; ring
          have hpos1 : 0 < m₂ - m₁ := by linarith
          have hpos2 : 0 < m₂ - 2 * m₁ := by linarith
          have hneg : m₂ * b₁ - m₁ * b₂ < 0 := by nlinarith
          intro hc; nlinarith
        refine ⟨(x₂, m₂ * x₂ + b₂), ?_, rfl⟩
        rw [mem_moultonNeg_phi]; dsimp [moultonPhi]
        split_ifs
        dsimp [x₂]; field_simp [h22]; ring
    | neg m₂ hm₂ b₂ =>
      have hm : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (congrArg some h))
      let x := (b₂ - b₁) / (m₁ - m₂)
      refine ⟨(x, moultonPhiInv (m₁ * x + b₁)), ?_, ?_⟩
      · rw [mem_moultonNeg_phi, moultonPhi_right_inv]
      · rw [mem_moultonNeg_phi, moultonPhi_right_inv]; dsimp [x]; field_simp [hm]; ring

/-- `(ℝ × ℝ, MoultonLine)` satisfies the combinatorial affine plane axioms. -/
instance instAffinePlaneMoulton : AffinePlane (ℝ × ℝ) MoultonLine := by
  refine AffinePlane.of_playfair (P := ℝ × ℝ) (L := MoultonLine) ?_ ?_ ?_
  · intro p₁ p₂ hne
    by_cases hx : p₁.1 = p₂.1
    · refine ⟨MoultonLine.vertical p₁.1, ⟨rfl, hx.symm⟩, fun m ⟨hm₁, hm₂⟩ ↦ ?_⟩
      cases m with
      | vertical c =>
        have hc : p₁.1 = c := hm₁
        rw [hc]
      | nonneg m hm b =>
        exfalso; apply hne; ext
        · exact hx
        · rw [mem_moultonNonneg] at hm₁ hm₂; rw [hm₁, hm₂, hx]
      | neg m hm b =>
        exfalso; apply hne; ext
        · exact hx
        · rw [mem_moultonNeg_phi] at hm₁ hm₂
          exact moultonPhi_injective (by rw [hm₁, hm₂, hx])
    · have hdx : p₂.1 - p₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      let s := (p₂.2 - p₁.2) / (p₂.1 - p₁.1)
      by_cases hs : 0 ≤ s
      · refine ⟨MoultonLine.nonneg s hs (p₁.2 - s * p₁.1), ⟨?_, ?_⟩, fun m ⟨hm₁, hm₂⟩ ↦ ?_⟩
        · rw [mem_moultonNonneg]; ring
        · rw [mem_moultonNonneg]; dsimp [s]; field_simp [hdx]; ring
        · cases m with
          | vertical c =>
            exfalso; apply hx; rw [mem_moultonVertical] at hm₁ hm₂; linarith
          | nonneg m' hm' b' =>
            rw [mem_moultonNonneg] at hm₁ hm₂
            have hm_eq : m' = s := by
              have hdiff : m' * (p₂.1 - p₁.1) = p₂.2 - p₁.2 := by linarith
              dsimp [s]; field_simp [hdx]; linarith
            have hb_eq : b' = p₁.2 - s * p₁.1 := by rw [← hm_eq]; linarith
            subst hm_eq hb_eq; rfl
          | neg m' hm' b' =>
            exfalso
            rw [mem_moultonNeg_phi] at hm₁ hm₂
            have hdiff : m' * (p₂.1 - p₁.1) = moultonPhi p₂.2 - moultonPhi p₁.2 := by linarith
            have hm_eq : m' = (moultonPhi p₂.2 - moultonPhi p₁.2) / (p₂.1 - p₁.1) := by
              field_simp [hdx]; linarith
            have hs_mul : 0 ≤ (p₂.2 - p₁.2) * (p₂.1 - p₁.1) := by
              have : s * (p₂.1 - p₁.1) ^ 2 = (p₂.2 - p₁.2) * (p₂.1 - p₁.1) := by
                dsimp [s]; field_simp [hdx]
              nlinarith [sq_nonneg (p₂.1 - p₁.1)]
            have hm_nonneg : 0 ≤ m' := by
              rw [hm_eq]
              rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
              · have h1 : 0 < p₂.1 - p₁.1 := sub_pos.mpr hlt
                have h2 : 0 ≤ p₂.2 - p₁.2 := by nlinarith
                exact div_nonneg ((moultonPhi_sub_nonneg_iff p₁.2 p₂.2).mpr h2) h1.le
              · exact False.elim (hx heq)
              · have h1 : p₂.1 - p₁.1 < 0 := sub_neg.mpr hgt
                have h2 : p₂.2 - p₁.2 ≤ 0 := by nlinarith
                have h3 : moultonPhi p₂.2 - moultonPhi p₁.2 ≤ 0 := by
                  rw [sub_nonpos, moultonPhi_strictMono.le_iff_le]; linarith
                exact div_nonneg_of_nonpos h3 h1.le
            linarith
      · push Not at hs
        let s' := (moultonPhi p₂.2 - moultonPhi p₁.2) / (p₂.1 - p₁.1)
        have hs' : s' < 0 := by
          have hs_mul : (p₂.2 - p₁.2) * (p₂.1 - p₁.1) < 0 := by
            have : s * (p₂.1 - p₁.1) ^ 2 = (p₂.2 - p₁.2) * (p₂.1 - p₁.1) := by
              dsimp [s]; field_simp [hdx]
            have hsq : 0 < (p₂.1 - p₁.1) ^ 2 := sq_pos_of_ne_zero hdx
            nlinarith
          rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
          · have h1 : 0 < p₂.1 - p₁.1 := sub_pos.mpr hlt
            have h2 : p₂.2 - p₁.2 < 0 := by nlinarith
            have h3 : moultonPhi p₂.2 - moultonPhi p₁.2 < 0 := by
              rw [sub_neg, moultonPhi_strictMono.lt_iff_lt]; linarith
            exact div_neg_of_neg_of_pos h3 h1
          · exact False.elim (hx heq)
          · have h1 : p₂.1 - p₁.1 < 0 := sub_neg.mpr hgt
            have h2 : 0 < p₂.2 - p₁.2 := by nlinarith
            have h3 : 0 < moultonPhi p₂.2 - moultonPhi p₁.2 :=
              (moultonPhi_sub_pos_iff p₁.2 p₂.2).mpr h2
            exact div_neg_of_pos_of_neg h3 h1
        refine ⟨MoultonLine.neg s' hs' (moultonPhi p₁.2 - s' * p₁.1),
          ⟨?_, ?_⟩, fun m ⟨hm₁, hm₂⟩ ↦ ?_⟩
        · rw [mem_moultonNeg_phi]; ring
        · rw [mem_moultonNeg_phi]; dsimp [s']; field_simp [hdx]; ring
        · cases m with
          | vertical c =>
            exfalso; apply hx; rw [mem_moultonVertical] at hm₁ hm₂; linarith
          | nonneg m' hm' b' =>
            exfalso
            rw [mem_moultonNonneg] at hm₁ hm₂
            have hm_eq : m' = s := by
              dsimp [s]; field_simp [hdx]; linarith
            linarith
          | neg m' hm' b' =>
            rw [mem_moultonNeg_phi] at hm₁ hm₂
            have hm_eq : m' = s' := by
              dsimp [s']; field_simp [hdx]; linarith
            have hb_eq : b' = moultonPhi p₁.2 - s' * p₁.1 := by rw [← hm_eq]; linarith
            subst hm_eq hb_eq; rfl
  · intro l p hpl
    cases l with
    | vertical c =>
      refine ⟨MoultonLine.vertical p.1, ⟨rfl, fun q ⟨hqm, hql⟩ ↦ ?_⟩, fun m ⟨hpm, hdisj⟩ ↦ ?_⟩
      · rw [mem_moultonVertical] at hqm hql; apply hpl; rw [mem_moultonVertical]; linarith
      · have hsl : moultonSlope m = none := by
          by_contra hne
          have hne' : moultonSlope (MoultonLine.vertical c) ≠ moultonSlope m :=
            fun e ↦ hne e.symm
          obtain ⟨q, hql, hqm⟩ := moulton_exists_inter_of_slope_ne hne'
          exact hdisj q ⟨hqm, hql⟩
        cases m with
        | vertical c' =>
          have hc' : p.1 = c' := hpm
          rw [hc']
        | nonneg _ _ _ => simp [moultonSlope] at hsl
        | neg _ _ _ => simp [moultonSlope] at hsl
    | nonneg s hs b =>
      refine ⟨MoultonLine.nonneg s hs (p.2 - s * p.1), ⟨by rw [mem_moultonNonneg]; ring,
        fun q ⟨hqm, hql⟩ ↦ ?_⟩, fun m ⟨hpm, hdisj⟩ ↦ ?_⟩
      · rw [mem_moultonNonneg] at hqm hql; apply hpl; rw [mem_moultonNonneg]; linarith
      · have hsl : moultonSlope m = some s := by
          by_contra hne
          have hne' : moultonSlope (MoultonLine.nonneg s hs b) ≠ moultonSlope m :=
            fun e ↦ hne e.symm
          obtain ⟨q, hql, hqm⟩ := moulton_exists_inter_of_slope_ne hne'
          exact hdisj q ⟨hqm, hql⟩
        cases m with
        | vertical _ => simp [moultonSlope] at hsl
        | nonneg s' hs' b' =>
          simp only [moultonSlope, Option.some.injEq] at hsl
          subst hsl
          rw [mem_moultonNonneg] at hpm
          have hb' : b' = p.2 - s' * p.1 := by linarith
          subst hb'; rfl
        | neg s' hs' b' =>
          simp only [moultonSlope, Option.some.injEq] at hsl
          linarith
    | neg s hs b =>
      refine ⟨MoultonLine.neg s hs (moultonPhi p.2 - s * p.1),
        ⟨by rw [mem_moultonNeg_phi]; ring, fun q ⟨hqm, hql⟩ ↦ ?_⟩, fun m ⟨hpm, hdisj⟩ ↦ ?_⟩
      · rw [mem_moultonNeg_phi] at hqm hql; apply hpl; rw [mem_moultonNeg_phi]; linarith
      · have hsl : moultonSlope m = some s := by
          by_contra hne
          have hne' : moultonSlope (MoultonLine.neg s hs b) ≠ moultonSlope m :=
            fun e ↦ hne e.symm
          obtain ⟨q, hql, hqm⟩ := moulton_exists_inter_of_slope_ne hne'
          exact hdisj q ⟨hqm, hql⟩
        cases m with
        | vertical _ => simp [moultonSlope] at hsl
        | nonneg s' hs' b' =>
          simp only [moultonSlope, Option.some.injEq] at hsl
          linarith
        | neg s' hs' b' =>
          simp only [moultonSlope, Option.some.injEq] at hsl
          subst hsl
          rw [mem_moultonNeg_phi] at hpm
          have hb' : b' = moultonPhi p.2 - s' * p.1 := by linarith
          subst hb'; rfl
  · refine ⟨(0, 0), (1, 0), (0, 1), by norm_num, by norm_num, by norm_num, ?_⟩
    rintro ⟨l, h1, h2, h3⟩
    cases l with
    | vertical c => rw [mem_moultonVertical] at h1 h2; linarith
    | nonneg m hm b => rw [mem_moultonNonneg] at h1 h2 h3; linarith
    | neg m hm b =>
      rw [mem_moultonNeg_phi] at h1 h2 h3
      have h0 : moultonPhi 0 = 0 := moultonPhi_zero
      have hp1 : moultonPhi 1 = 1 := by simp [moultonPhi]
      linarith

private lemma moulton_parallel_iff_slope {l₁ l₂ : MoultonLine} :
    Parallel (ℝ × ℝ) l₁ l₂ ↔ moultonSlope l₁ = moultonSlope l₂ := by
  constructor
  · intro hpar
    by_contra hne
    obtain ⟨q, hq₁, hq₂⟩ := moulton_exists_inter_of_slope_ne hne
    have heq : l₁ = l₂ := hpar.eq_of_mem hq₁ hq₂
    exact hne (congrArg moultonSlope heq)
  · intro hsl
    by_cases heq : l₁ = l₂
    · exact heq ▸ Parallel.refl l₁
    · right; intro q ⟨hq₁, hq₂⟩; apply heq; apply moulton_ext_mem; intro p
      match l₁, l₂ with
      | .vertical c₁, .vertical c₂ =>
        rw [mem_moultonVertical] at hq₁ hq₂
        have hc : c₁ = c₂ := hq₁.symm.trans hq₂
        subst hc; rfl
      | .vertical _, .nonneg _ _ _ => simp [moultonSlope] at hsl
      | .vertical _, .neg _ _ _ => simp [moultonSlope] at hsl
      | .nonneg _ _ _, .vertical _ => simp [moultonSlope] at hsl
      | .neg _ _ _, .vertical _ => simp [moultonSlope] at hsl
      | .nonneg m₁ hm₁ b₁, .nonneg m₂ hm₂ b₂ =>
        simp only [moultonSlope, Option.some.injEq] at hsl
        subst hsl
        rw [mem_moultonNonneg] at hq₁ hq₂
        have hb : b₁ = b₂ := by linarith
        subst hb; rfl
      | .nonneg m₁ hm₁ b₁, .neg m₂ hm₂ b₂ =>
        simp only [moultonSlope, Option.some.injEq] at hsl
        linarith
      | .neg m₁ hm₁ b₁, .nonneg m₂ hm₂ b₂ =>
        simp only [moultonSlope, Option.some.injEq] at hsl
        linarith
      | .neg m₁ hm₁ b₁, .neg m₂ hm₂ b₂ =>
        simp only [moultonSlope, Option.some.injEq] at hsl
        subst hsl
        rw [mem_moultonNeg_phi] at hq₁ hq₂
        have hb : b₁ = b₂ := by linarith
        subst hb; rfl

end MoultonModel

section MoultonSharpness

/-- In the Moulton plane, the concrete parallel-perspective Desargues configuration with vertices
`A = (1, 1)`, `B = (2, 3)`, `C = (4, 1)` and `A' = (1, -1)`, `B' = (2, 1)`, `C' = (4, -2)`
satisfies all hypotheses of `IsDesarguesConfig` yet `AC ∦ A'C'`, proving
`¬ IsDesarguesian (ℝ × ℝ) MoultonLine`. -/
theorem MoultonLine.not_isDesarguesian : ¬ IsDesarguesian (ℝ × ℝ) MoultonLine := by
  intro hD
  let A : ℝ × ℝ := (1, 1)
  let B : ℝ × ℝ := (2, 3)
  let C : ℝ × ℝ := (4, 1)
  let A' : ℝ × ℝ := (1, -1)
  let B' : ℝ × ℝ := (2, 1)
  let C' : ℝ × ℝ := (4, -2)
  let lAA' := MoultonLine.vertical 1
  let lBB' := MoultonLine.vertical 2
  let lCC' := MoultonLine.vertical 4
  let lAB := MoultonLine.nonneg 2 (by norm_num) (-1)
  let lA'B' := MoultonLine.nonneg 2 (by norm_num) (-3)
  let lBC := MoultonLine.neg (-1) (by norm_num) 5
  let lB'C' := MoultonLine.neg (-1) (by norm_num) 3
  let lAC := MoultonLine.nonneg 0 (by norm_num) 1
  let lA'C' := MoultonLine.neg (-1 / 6) (by norm_num) (-1 / 3)
  have hphi1 : moultonPhi 1 = 1 := by simp [moultonPhi]
  have hphi3 : moultonPhi 3 = 3 := by simp [moultonPhi]
  have hphi_neg1 : moultonPhi (-1) = -1 / 2 := by
    dsimp [moultonPhi]; split_ifs <;> linarith
  have hphi_neg2 : moultonPhi (-2) = -1 := by
    dsimp [moultonPhi]; split_ifs <;> linarith
  have hcfg : IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' := by
    rw [isDesarguesConfig_def]
    refine ⟨⟨by simp [A, lAA'], by simp [A', lAA']⟩,
      ⟨by simp [B, lBB'], by simp [B', lBB']⟩,
      ⟨by simp [C, lCC'], by simp [C', lCC']⟩,
      ⟨by simp [A, lAB]; norm_num, by simp [B, lAB]; norm_num⟩,
      ⟨by simp [A', lA'B']; norm_num, by simp [B', lA'B']; norm_num⟩,
      ⟨by rw [mem_moultonNeg_phi]; dsimp [B, lBC]; rw [hphi3]; norm_num,
        by rw [mem_moultonNeg_phi]; dsimp [C, lBC]; rw [hphi1]; norm_num⟩,
      ⟨by rw [mem_moultonNeg_phi]; dsimp [B', lB'C']; rw [hphi1]; norm_num,
        by rw [mem_moultonNeg_phi]; dsimp [C', lB'C']; rw [hphi_neg2]; norm_num⟩,
      ⟨by simp [A, lAC], by simp [C, lAC]⟩,
      ⟨by rw [mem_moultonNeg_phi]; dsimp [A', lA'C']; rw [hphi_neg1]; norm_num,
        by rw [mem_moultonNeg_phi]; dsimp [C', lA'C']; rw [hphi_neg2]; norm_num⟩,
      by norm_num [A, C], by norm_num [A', C'],
      fun h ↦ by
        have := congrArg (fun l ↦ ((0, -1) ∈ l)) h
        simp [lAB, lA'B'] at this,
      fun h ↦ by
        have := congrArg (fun l ↦ ((0, 5) ∈ l)) h
        simp [lBC, lB'C'] at this,
      ?_, ?_, ?_, ?_⟩
    · have hl12 : lAA' ≠ lBB' := fun h ↦ by
        have := congrArg (fun l ↦ ((1, 0) ∈ l)) h; simp [lAA', lBB'] at this
      have hl13 : lAA' ≠ lCC' := fun h ↦ by
        have := congrArg (fun l ↦ ((1, 0) ∈ l)) h; simp [lAA', lCC'] at this
      have hl14 : lAA' ≠ lAC := fun h ↦ by
        have := congrArg (fun l ↦ ((2, 1) ∈ l)) h; simp [lAA', lAC] at this
      have hl15 : lAA' ≠ lA'C' := fun h ↦ by
        have := congrArg (fun l ↦ ((1, 0) ∈ l)) h
        simp [lAA', lA'C'] at this; norm_num at this
      have hl23 : lBB' ≠ lCC' := fun h ↦ by
        have := congrArg (fun l ↦ ((2, 0) ∈ l)) h; simp [lBB', lCC'] at this
      have hl24 : lBB' ≠ lAC := fun h ↦ by
        have := congrArg (fun l ↦ ((1, 1) ∈ l)) h; simp [lBB', lAC] at this
      have hl25 : lBB' ≠ lA'C' := fun h ↦ by
        have := congrArg (fun l ↦ ((2, 0) ∈ l)) h
        simp [lBB', lA'C'] at this; norm_num at this
      have hl34 : lCC' ≠ lAC := fun h ↦ by
        have := congrArg (fun l ↦ ((1, 1) ∈ l)) h; simp [lCC', lAC] at this
      have hl35 : lCC' ≠ lA'C' := fun h ↦ by
        have := congrArg (fun l ↦ ((4, 0) ∈ l)) h
        simp [lCC', lA'C'] at this; norm_num at this
      have hl45 : lAC ≠ lA'C' := fun h ↦ by
        have := congrArg (fun l ↦ ((0, 1) ∈ l)) h
        simp [lAC, lA'C'] at this; norm_num at this
      simp [hl12, hl13, hl14, hl15, hl23, hl24, hl25, hl34, hl35, hl45]
    · rw [moulton_parallel_iff_slope]; rfl
    · rw [moulton_parallel_iff_slope]; rfl
    · exact Or.inl ⟨(moulton_parallel_iff_slope).mpr rfl, (moulton_parallel_iff_slope).mpr rfl⟩
  have hpar := hD.desargues hcfg
  rw [moulton_parallel_iff_slope] at hpar
  simp only [lAC, lA'C', moultonSlope, Option.some.injEq] at hpar
  norm_num at hpar

/-- Distinctness of `(0, 0)` and `(1, 0)` in `ℝ × ℝ`. -/
lemma MoultonLine.zero_ne_one : ((0 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), (0 : ℝ)) := by norm_num

private lemma moulton_xAxis_eq :
    lineOf MoultonLine MoultonLine.zero_ne_one = MoultonLine.nonneg 0 (le_refl 0) 0 :=
  (eq_lineOf (L := MoultonLine) (h := MoultonLine.zero_ne_one)
    (by simp) (by simp)).symm

/-- Membership on the `x`-axis in the Moulton plane is equivalent to `p.2 = 0`. -/
lemma MoultonLine.mem_xAxis_iff (p : ℝ × ℝ) :
    p ∈ lineOf MoultonLine MoultonLine.zero_ne_one ↔ p.2 = 0 := by
  rw [moulton_xAxis_eq, mem_moultonNonneg]; simp

/-- `(0, 1)` does not lie on the `x`-axis in the Moulton plane. -/
lemma MoultonLine.b1_notMem : ((0 : ℝ), (1 : ℝ)) ∉ lineOf MoultonLine MoultonLine.zero_ne_one := by
  rw [MoultonLine.mem_xAxis_iff]; norm_num

/-- Bijection between `ℝ` and points on the `x`-axis of `(ℝ × ℝ, MoultonLine)`. -/
def MoultonLine.xAxisEquiv :
    ℝ ≃ AffinePlane.LinePoint (lineOf MoultonLine MoultonLine.zero_ne_one) where
  toFun x := ⟨(x, 0), (MoultonLine.mem_xAxis_iff (x, 0)).mpr rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((MoultonLine.mem_xAxis_iff p.1).mp p.2).symm)

@[simp] lemma MoultonLine.xAxisEquiv_apply (x : ℝ) :
    ((MoultonLine.xAxisEquiv x : ℝ × ℝ)) = (x, 0) := by
  unfold MoultonLine.xAxisEquiv; rfl

/-- Geometric line addition on the `x`-axis of the Moulton plane equals ordinary `+` on `ℝ`. -/
theorem MoultonLine.lineAdd_xAxis (x y : ℝ) :
    AffinePlane.lineAdd MoultonLine.zero_ne_one MoultonLine.b1_notMem
        (MoultonLine.xAxisEquiv x) (MoultonLine.xAxisEquiv y) =
      MoultonLine.xAxisEquiv (x + y) := by
  symm
  rw [AffinePlane.eq_lineAdd_iff]
  simp only [MoultonLine.xAxisEquiv_apply]
  refine ⟨(x, 1), ?_, ?_, ?_⟩
  · have hl : parallelThrough ((0 : ℝ), (1 : ℝ))
        (directionOf (ℝ × ℝ) (lineOf MoultonLine MoultonLine.zero_ne_one)) =
        MoultonLine.nonneg 0 (le_refl 0) 1 := by
      refine (eq_parallelThrough_iff.mpr ⟨by simp, ?_⟩).symm
      rw [directionOf_eq_iff, moulton_xAxis_eq, moulton_parallel_iff_slope]; rfl
    rw [hl, mem_moultonNonneg]; ring
  · have hOB₁ : ((0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := by norm_num
    have hOB₁_eq : lineOf MoultonLine hOB₁ = MoultonLine.vertical 0 :=
      (eq_lineOf (L := MoultonLine) (h := hOB₁) rfl rfl).symm
    have hl : parallelThrough (x, (0 : ℝ))
        (directionOf (ℝ × ℝ) (lineOf MoultonLine hOB₁)) = MoultonLine.vertical x := by
      refine (eq_parallelThrough_iff.mpr ⟨rfl, ?_⟩).symm
      rw [directionOf_eq_iff, hOB₁_eq, moulton_parallel_iff_slope]; rfl
    rw [hl, mem_moultonVertical]
  · have hBB₁ : (y, (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := fun h ↦ by
      have := congrArg Prod.snd h; norm_num at this
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hs : 0 ≤ (-1 : ℝ) / y := div_nonneg_of_nonpos (by norm_num) hy.le
      have hBB₁_eq : lineOf MoultonLine hBB₁ = MoultonLine.nonneg ((-1) / y) hs 1 := by
        refine (eq_lineOf (L := MoultonLine) (h := hBB₁) ?_ ?_).symm
        · rw [mem_moultonNonneg]; field_simp [hy.ne]; ring
        · rw [mem_moultonNonneg]; ring
      have hl : parallelThrough (x, (1 : ℝ)) (directionOf (ℝ × ℝ) (lineOf MoultonLine hBB₁)) =
          MoultonLine.nonneg ((-1) / y) hs (1 - ((-1) / y) * x) := by
        refine (eq_parallelThrough_iff.mpr ⟨by rw [mem_moultonNonneg]; ring, ?_⟩).symm
        rw [directionOf_eq_iff, hBB₁_eq, moulton_parallel_iff_slope]; rfl
      rw [hl, mem_moultonNonneg]; field_simp [hy.ne]; ring
    · have hBB₁_eq : lineOf MoultonLine hBB₁ = MoultonLine.vertical 0 :=
        (eq_lineOf (L := MoultonLine) (h := hBB₁) rfl rfl).symm
      have hl : parallelThrough (x, (1 : ℝ)) (directionOf (ℝ × ℝ) (lineOf MoultonLine hBB₁)) =
          MoultonLine.vertical x := by
        refine (eq_parallelThrough_iff.mpr ⟨rfl, ?_⟩).symm
        rw [directionOf_eq_iff, hBB₁_eq, moulton_parallel_iff_slope]; rfl
      rw [hl, mem_moultonVertical]; ring
    · have hs : (-1 : ℝ) / y < 0 := div_neg_of_neg_of_pos (by norm_num) hy
      have hphi1 : moultonPhi 1 = 1 := by simp [moultonPhi]
      have hBB₁_eq : lineOf MoultonLine hBB₁ = MoultonLine.neg ((-1) / y) hs 1 := by
        refine (eq_lineOf (L := MoultonLine) (h := hBB₁) ?_ ?_).symm
        · rw [mem_moultonNeg_phi, moultonPhi_zero]; field_simp [hy.ne]; ring
        · rw [mem_moultonNeg_phi, hphi1]; ring
      have hl : parallelThrough (x, (1 : ℝ)) (directionOf (ℝ × ℝ) (lineOf MoultonLine hBB₁)) =
          MoultonLine.neg ((-1) / y) hs (1 - ((-1) / y) * x) := by
        refine (eq_parallelThrough_iff.mpr
          ⟨by rw [mem_moultonNeg_phi, hphi1]; ring, ?_⟩).symm
        rw [directionOf_eq_iff, hBB₁_eq, moulton_parallel_iff_slope]; rfl
      rw [hl, mem_moultonNeg_phi, moultonPhi_zero]; field_simp [hy.ne]; ring

/-- Geometric multiplication on the `x`-axis of the Moulton plane equals `2 * a * b` when
`a < 0 ∧ b < 0`, and `a * b` otherwise. -/
theorem MoultonLine.lineMul_xAxis (a b : ℝ) :
    AffinePlane.lineMul MoultonLine.zero_ne_one MoultonLine.b1_notMem
        (MoultonLine.xAxisEquiv a) (MoultonLine.xAxisEquiv b) =
      MoultonLine.xAxisEquiv (if a < 0 ∧ b < 0 then 2 * a * b else a * b) := by
  symm
  rw [AffinePlane.eq_lineMul_iff]
  simp only [MoultonLine.xAxisEquiv_apply]
  have hOB₁ : ((0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := by norm_num
  have hIB₁ : ((1 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := fun h ↦ by
    have := congrArg Prod.fst h; norm_num at this
  have hBB₁ : (b, (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := fun h ↦ by
    have := congrArg Prod.snd h; norm_num at this
  have hOB₁_eq : lineOf MoultonLine hOB₁ = MoultonLine.vertical 0 :=
    (eq_lineOf (L := MoultonLine) (h := hOB₁) rfl rfl).symm
  have hIB₁_eq : lineOf MoultonLine hIB₁ = MoultonLine.neg (-1) (by norm_num) 1 := by
    refine (eq_lineOf (L := MoultonLine) (h := hIB₁) ?_ ?_).symm
    · rw [mem_moultonNeg_phi, moultonPhi_zero]; ring
    · rw [mem_moultonNeg_phi]; simp [moultonPhi]
  refine ⟨(0, moultonPhiInv a), ?_, ?_, ?_⟩
  · have hl : parallelThrough (a, (0 : ℝ)) (directionOf (ℝ × ℝ) (lineOf MoultonLine hIB₁)) =
        MoultonLine.neg (-1) (by norm_num) a := by
      refine (eq_parallelThrough_iff.mpr
        ⟨by rw [mem_moultonNeg_phi, moultonPhi_zero]; ring, ?_⟩).symm
      rw [directionOf_eq_iff, hIB₁_eq, moulton_parallel_iff_slope]; rfl
    rw [hl, mem_moultonNeg_phi, moultonPhi_right_inv]; ring
  · rw [hOB₁_eq, mem_moultonVertical]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hs : 0 ≤ (-1 : ℝ) / b := div_nonneg_of_nonpos (by norm_num) hb.le
      have hBB₁_eq : lineOf MoultonLine hBB₁ = MoultonLine.nonneg ((-1) / b) hs 1 := by
        refine (eq_lineOf (L := MoultonLine) (h := hBB₁) ?_ ?_).symm
        · rw [mem_moultonNonneg]; field_simp [hb.ne]; ring
        · rw [mem_moultonNonneg]; ring
      have hl : parallelThrough ((0 : ℝ), moultonPhiInv a)
          (directionOf (ℝ × ℝ) (lineOf MoultonLine hBB₁)) =
          MoultonLine.nonneg ((-1) / b) hs (moultonPhiInv a) := by
        refine (eq_parallelThrough_iff.mpr ⟨by rw [mem_moultonNonneg]; ring, ?_⟩).symm
        rw [directionOf_eq_iff, hBB₁_eq, moulton_parallel_iff_slope]; rfl
      rw [hl, mem_moultonNonneg]
      dsimp [moultonPhiInv]
      by_cases ha : 0 ≤ a
      · simp only [ha, ↓reduceIte, not_lt_of_ge ha, false_and]
        field_simp [hb.ne]; ring
      · simp only [ha, ↓reduceIte, lt_of_not_ge ha, hb, and_self]
        field_simp [hb.ne]; ring
    · have hBB₁_eq : lineOf MoultonLine hBB₁ = MoultonLine.vertical 0 :=
        (eq_lineOf (L := MoultonLine) (h := hBB₁) rfl rfl).symm
      have hl : parallelThrough ((0 : ℝ), moultonPhiInv a)
          (directionOf (ℝ × ℝ) (lineOf MoultonLine hBB₁)) = MoultonLine.vertical 0 := by
        refine (eq_parallelThrough_iff.mpr ⟨rfl, ?_⟩).symm
        rw [directionOf_eq_iff, hBB₁_eq, moulton_parallel_iff_slope]
      rw [hl, mem_moultonVertical]
      split_ifs <;> ring
    · have hs : (-1 : ℝ) / b < 0 := div_neg_of_neg_of_pos (by norm_num) hb
      have hphi1 : moultonPhi 1 = 1 := by simp [moultonPhi]
      have hBB₁_eq : lineOf MoultonLine hBB₁ = MoultonLine.neg ((-1) / b) hs 1 := by
        refine (eq_lineOf (L := MoultonLine) (h := hBB₁) ?_ ?_).symm
        · rw [mem_moultonNeg_phi, moultonPhi_zero]; field_simp [hb.ne]; ring
        · rw [mem_moultonNeg_phi, hphi1]; ring
      have hl : parallelThrough ((0 : ℝ), moultonPhiInv a)
          (directionOf (ℝ × ℝ) (lineOf MoultonLine hBB₁)) =
          MoultonLine.neg ((-1) / b) hs a := by
        refine (eq_parallelThrough_iff.mpr
          ⟨by rw [mem_moultonNeg_phi, moultonPhi_right_inv]; ring, ?_⟩).symm
        rw [directionOf_eq_iff, hBB₁_eq, moulton_parallel_iff_slope]; rfl
      rw [hl, mem_moultonNeg_phi, moultonPhi_zero]
      split_ifs with h1
      · linarith
      · field_simp [hb.ne]; ring

/-- Right distributivity fails for geometric `lineAdd` and `lineMul` in the Moulton plane:
`(1 + (-2)) * (-1) = 2 ≠ 3 = 1 * (-1) + (-2) * (-1)`. -/
theorem MoultonLine.not_right_distrib :
    AffinePlane.lineMul MoultonLine.zero_ne_one MoultonLine.b1_notMem
        (AffinePlane.lineAdd MoultonLine.zero_ne_one MoultonLine.b1_notMem
          (MoultonLine.xAxisEquiv 1) (MoultonLine.xAxisEquiv (-2)))
        (MoultonLine.xAxisEquiv (-1)) ≠
      AffinePlane.lineAdd MoultonLine.zero_ne_one MoultonLine.b1_notMem
        (AffinePlane.lineMul MoultonLine.zero_ne_one MoultonLine.b1_notMem
          (MoultonLine.xAxisEquiv 1) (MoultonLine.xAxisEquiv (-1)))
        (AffinePlane.lineMul MoultonLine.zero_ne_one MoultonLine.b1_notMem
          (MoultonLine.xAxisEquiv (-2)) (MoultonLine.xAxisEquiv (-1))) := by
  rw [MoultonLine.lineAdd_xAxis, MoultonLine.lineMul_xAxis,
    MoultonLine.lineMul_xAxis, MoultonLine.lineMul_xAxis, MoultonLine.lineAdd_xAxis]
  intro h
  have hv := congrArg (MoultonLine.xAxisEquiv.symm) h
  simp only [Equiv.symm_apply_apply] at hv
  norm_num at hv

/-- Because right distributivity fails in the Moulton plane, `IsSkewFieldOps` fails on the `x`-axis
without the `[IsDesarguesian P L]` assumption. -/
theorem MoultonLine.not_isSkewFieldOps :
    ¬ IsSkewFieldOps (AffinePlane.LinePoint (lineOf MoultonLine MoultonLine.zero_ne_one))
      (AffinePlane.lineZero MoultonLine MoultonLine.zero_ne_one)
      (AffinePlane.lineOne MoultonLine MoultonLine.zero_ne_one)
      (AffinePlane.lineAdd MoultonLine.zero_ne_one MoultonLine.b1_notMem)
      (AffinePlane.lineMul MoultonLine.zero_ne_one MoultonLine.b1_notMem) := by
  rw [isSkewFieldOps_def]
  rintro ⟨_, _, _, _, _, _, hdistrib⟩
  exact MoultonLine.not_right_distrib
    (hdistrib (MoultonLine.xAxisEquiv 1) (MoultonLine.xAxisEquiv (-2))
      (MoultonLine.xAxisEquiv (-1))).2

end MoultonSharpness

end Configuration

end
