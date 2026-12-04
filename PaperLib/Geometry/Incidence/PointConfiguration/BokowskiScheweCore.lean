module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Foundations for the Bokowski–Schewe `(16_4)` and `(17_4)` Nonexistence Proof

Foundational definitions and unconditional soundness theorems linking real geometric `(n_4)`
configurations in `ℙ ℝ (Fin 3 → ℝ)` to combinatorial `(n_4)` incidence structures, `𝔽_2`
two-term Grassmann–Plücker parity refutation certificates, and triangle-frame projective
coordinate algebra.

## Main definitions

* `PaperLib.PointConfiguration.IsCombConfig`: combinatorial `(n_4)` incidence structure on `Fin n`.
* `PaperLib.PointConfiguration.HasRealGeom`: real geometric realization of an incidence matrix in
  `ℙ ℝ (Fin 3 → ℝ)`.
* `PaperLib.PointConfiguration.det3`, `PaperLib.PointConfiguration.tripleRank`,
  `PaperLib.PointConfiguration.prodMaskFin`, `PaperLib.PointConfiguration.checkF2Eq`,
  `PaperLib.PointConfiguration.checkF2Tree`: computable `𝔽_2` two-term Grassmann–Plücker parity
  certificate checker.
* `PaperLib.PointConfiguration.unpackInc`, `PaperLib.PointConfiguration.getLineMask`: bitmask
  unpacking of `n × n` incidence matrices.
* `PaperLib.PointConfiguration.PropEq`: projective proportionality relation on `Fin 3 → ℝ`.

## Main results

* `PaperLib.PointConfiguration.exists_combConfig_and_hasRealGeom_of_isGeomConfig`: lifts any
  `Projectivization.IsGeomConfig n 4 P L` over `ℝ` to an indexed combinatorial `(n_4)`
  configuration with `HasRealGeom`.
* `PaperLib.PointConfiguration.HasRealGeom.dual`,
  `PaperLib.PointConfiguration.HasRealGeom.relabel`,
  `PaperLib.PointConfiguration.HasRealGeom.of_iso_lines`: duality, relabeling, and line-set
  isomorphism transport for `HasRealGeom`.
* `PaperLib.PointConfiguration.not_hasRealGeom_of_checkF2Tree`: unconditional soundness of the
  `𝔽_2` two-term Grassmann–Plücker parity refutation checker (without forbidding accidental
  collinearities off configuration lines).
* `PaperLib.PointConfiguration.exists_stdFrame_of_triangle`: normalizes any configuration triangle
  `(l_ab, l_ac, l_bc)` and non-incident fourth point `d` to the standard projective frame.

## References

* J. Bokowski and L. Schewe, *There are no realizable 15_4- and 16_4-configurations* (2005),
  Rev. Roumaine Math. Pures Appl. 50, 483-493.
* J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations (n_4)* (2013),
  Comput. Geom. 46, 532-540.
* B. Grünbaum, *Configurations of Points and Lines* (2009), Graduate Studies in Mathematics 103.
-/

public section

open Finset Projectivization
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace PaperLib.PointConfiguration

/-! ### 1. Combinatorial `(n_4)` Configurations and Real Projective Realizations -/

section CombAndReal

/-- A combinatorial `(n_4)` configuration represented by a Boolean incidence matrix
`inc : Fin n → Fin n → Bool` (points × lines): every line has `4` points, every point lies on `4`
lines, and any two distinct points lie on at most one common line. -/
structure IsCombConfig (n : ℕ) (inc : Fin n → Fin n → Bool) : Prop where
  card_pts : ∀ l : Fin n, (Finset.univ.filter fun p ↦ inc p l = true).card = 4
  card_lns : ∀ p : Fin n, (Finset.univ.filter fun l ↦ inc p l = true).card = 4
  unique_pair : ∀ p₁ p₂ l₁ l₂ : Fin n,
    inc p₁ l₁ = true → inc p₂ l₁ = true → inc p₁ l₂ = true → inc p₂ l₂ = true →
      p₁ = p₂ ∨ l₁ = l₂

/-- Real geometric realizability of an incidence matrix `inc` in `ℙ ℝ (Fin 3 → ℝ)`. -/
def HasRealGeom (n : ℕ) (inc : Fin n → Fin n → Bool) : Prop :=
  ∃ (pts lns : Fin n → ℙ ℝ (Fin 3 → ℝ)),
    Function.Injective pts ∧ Function.Injective lns ∧
      ∀ p l : Fin n, (pts p).orthogonal (lns l) ↔ inc p l = true

/-- Swapping points and lines preserves `IsCombConfig`. -/
theorem IsCombConfig.dual {n : ℕ} {inc : Fin n → Fin n → Bool} (h : IsCombConfig n inc) :
    IsCombConfig n (fun p l ↦ inc l p) where
  card_pts l := h.card_lns l
  card_lns p := h.card_pts p
  unique_pair l₁ l₂ p₁ p₂ h₁ h₂ h₃ h₄ := (h.unique_pair p₁ p₂ l₁ l₂ h₁ h₃ h₂ h₄).symm

/-- Relabeling points and lines by bijections preserves `IsCombConfig`. -/
theorem IsCombConfig.relabel {n : ℕ} {inc : Fin n → Fin n → Bool} (h : IsCombConfig n inc)
    (eP eL : Fin n ≃ Fin n) : IsCombConfig n (fun p l ↦ inc (eP p) (eL l)) where
  card_pts l := by
    rw [← h.card_pts (eL l)]
    refine Finset.card_bij (fun p _ ↦ eP p) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro _ _ _ _ heq; exact eP.injective heq
    · intro q hq
      exact ⟨eP.symm q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩, eP.apply_symm_apply q⟩
  card_lns p := by
    rw [← h.card_lns (eP p)]
    refine Finset.card_bij (fun l _ ↦ eL l) ?_ ?_ ?_
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
    · intro _ _ _ _ heq; exact eL.injective heq
    · intro m hm
      exact ⟨eL.symm m, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩, eL.apply_symm_apply m⟩
  unique_pair p₁ p₂ l₁ l₂ h₁ h₂ h₃ h₄ := by
    rcases h.unique_pair (eP p₁) (eP p₂) (eL l₁) (eL l₂) h₁ h₂ h₃ h₄ with hp | hl
    · exact Or.inl (eP.injective hp)
    · exact Or.inr (eL.injective hl)

/-- Duality preserves `HasRealGeom`. -/
theorem HasRealGeom.dual {n : ℕ} {inc : Fin n → Fin n → Bool} (h : HasRealGeom n inc) :
    HasRealGeom n (fun p l ↦ inc l p) := by
  rcases h with ⟨pts, lns, hpts, hlns, hinc⟩
  exact ⟨lns, pts, hlns, hpts, fun l p ↦ by rw [orthogonal_comm, hinc p l]⟩

/-- Relabeling points and lines preserves `HasRealGeom`. -/
theorem HasRealGeom.relabel {n : ℕ} {inc : Fin n → Fin n → Bool} (h : HasRealGeom n inc)
    (eP eL : Fin n ≃ Fin n) : HasRealGeom n (fun p l ↦ inc (eP p) (eL l)) := by
  rcases h with ⟨pts, lns, hpts, hlns, hinc⟩
  exact ⟨pts ∘ eP, lns ∘ eL, hpts.comp eP.injective, hlns.comp eL.injective,
    fun p l ↦ hinc (eP p) (eL l)⟩

/-- Lift any real geometric `(n_4)` configuration to an indexed combinatorial `(n_4)` configuration
with a real realization. -/
theorem exists_combConfig_and_hasRealGeom_of_isGeomConfig {n : ℕ}
    {P L : Finset (ℙ ℝ (Fin 3 → ℝ))} (h : IsGeomConfig n 4 P L) :
    ∃ inc : Fin n → Fin n → Bool, IsCombConfig n inc ∧ HasRealGeom n inc := by
  classical
  obtain ⟨hP, hL, hdegP, hdegL⟩ := isGeomConfig_iff.mp h
  let eP : Fin n ≃ P := (Fintype.equivFinOfCardEq (by simpa using hP)).symm
  let eL : Fin n ≃ L := (Fintype.equivFinOfCardEq (by simpa using hL)).symm
  let inc : Fin n → Fin n → Bool := fun p l ↦ decide ((eP p).1.orthogonal (eL l).1)
  refine ⟨inc, ⟨?_, ?_, ?_⟩, ⟨fun p ↦ (eP p).1, fun l ↦ (eL l).1, ?_, ?_, ?_⟩⟩
  · intro l
    rw [← hdegL (eL l).1 (eL l).2]
    refine Finset.card_bij (fun p _ ↦ (eP p).1) ?_ ?_ ?_
    · intro p hp
      have hinc : (eP p).1.orthogonal (eL l).1 := of_decide_eq_true (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨(eP p).2, hinc⟩
    · intro _ _ _ _ heq; exact eP.injective (Subtype.ext heq)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqP, hql⟩
      refine ⟨eP.symm ⟨q, hqP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [inc] using hql
  · intro p
    rw [← hdegP (eP p).1 (eP p).2]
    refine Finset.card_bij (fun l _ ↦ (eL l).1) ?_ ?_ ?_
    · intro l hl
      have hinc : (eP p).1.orthogonal (eL l).1 := of_decide_eq_true (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨(eL l).2, hinc⟩
    · intro _ _ _ _ heq; exact eL.injective (Subtype.ext heq)
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmL, hpm⟩
      refine ⟨eL.symm ⟨m, hmL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [inc] using hpm
  · intro p₁ p₂ l₁ l₂ h₁ h₂ h₃ h₄
    rcases Configuration.ofField.eq_or_eq_of_orthogonal
        (of_decide_eq_true h₁) (of_decide_eq_true h₂)
        (of_decide_eq_true h₃) (of_decide_eq_true h₄) with hp | hl
    · exact Or.inl (eP.injective (Subtype.ext hp))
    · exact Or.inr (eL.injective (Subtype.ext hl))
  · intro p₁ p₂ hp; exact eP.injective (Subtype.ext hp)
  · intro l₁ l₂ hl; exact eL.injective (Subtype.ext hl)
  · intro p l; simp [inc]

/-- Distinct lines of an `(n_4)` configuration have distinct point sets. -/
theorem IsCombConfig.line_ext {n : ℕ} {inc : Fin n → Fin n → Bool} (h : IsCombConfig n inc)
    {l₁ l₂ : Fin n} (heq : ∀ p : Fin n, inc p l₁ = inc p l₂) : l₁ = l₂ := by
  have hc : (Finset.univ.filter fun p ↦ inc p l₁ = true).card = 4 := h.card_pts l₁
  have h1lt : 1 < (Finset.univ.filter fun p ↦ inc p l₁ = true).card := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
  have h11 : inc p₁ l₁ = true := (Finset.mem_filter.mp hp₁).2
  have h21 : inc p₂ l₁ = true := (Finset.mem_filter.mp hp₂).2
  have h12 : inc p₁ l₂ = true := by rw [← heq p₁]; exact h11
  have h22 : inc p₂ l₂ = true := by rw [← heq p₂]; exact h21
  exact (h.unique_pair p₁ p₂ l₁ l₂ h11 h21 h12 h22).resolve_left hne

/-- Transport `HasRealGeom` along a point bijection sending every line of `inc₁` to some line of
`inc₂`. -/
theorem HasRealGeom.of_iso_lines {n : ℕ} {inc₁ inc₂ : Fin n → Fin n → Bool}
    (hc₁ : IsCombConfig n inc₁) (hr₁ : HasRealGeom n inc₁)
    (π : Fin n ≃ Fin n)
    (hmap : ∀ l₁ : Fin n, ∃ l₂ : Fin n, ∀ p : Fin n, inc₁ p l₁ = inc₂ (π p) l₂) :
    HasRealGeom n inc₂ := by
  classical
  choose f hf using hmap
  have hfinj : Function.Injective f := by
    intro l₁ l₂ heq
    apply hc₁.line_ext
    intro p
    rw [hf l₁ p, hf l₂ p, heq]
  let eL : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hrel := hr₁.relabel π.symm eL.symm
  have heq : (fun p l ↦ inc₁ (π.symm p) (eL.symm l)) = inc₂ := by
    funext p l
    have h1 := hf (eL.symm l) (π.symm p)
    have h2 : f (eL.symm l) = l := eL.apply_symm_apply l
    rw [h2, π.apply_symm_apply p] at h1
    exact h1
  rwa [heq] at hrel

/-- Unpack an incidence matrix from a packed `Nat` storing line `l`'s point bitmask in bits
`[n * l .. n * l + n - 1]`. -/
@[expose] def unpackInc (n packed : ℕ) : Fin n → Fin n → Bool :=
  fun p l ↦ Nat.testBit packed (n * l.1 + p.1)

/-- Public defining equation for `unpackInc`. -/
theorem unpackInc_def (n packed : ℕ) (p l : Fin n) :
    unpackInc n packed p l = Nat.testBit packed (n * l.1 + p.1) := rfl

/-- Extract the `n`-bit point bitmask of line `l` from a packed `Nat`. -/
@[expose] def getLineMask (n packed l : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight packed (Nat.mul n l)) (Nat.sub (Nat.shiftLeft 1 n) 1)

/-- Public defining equation for `getLineMask`. -/
theorem getLineMask_def (n packed l : ℕ) :
    getLineMask n packed l =
      Nat.land (Nat.shiftRight packed (Nat.mul n l)) (Nat.sub (Nat.shiftLeft 1 n) 1) := rfl

/-- Bit extraction from `getLineMask` agrees with direct bit extraction from the packed matrix. -/
@[simp] theorem testBit_getLineMask {n packed l p : ℕ} (hp : p < n) :
    Nat.testBit (getLineMask n packed l) p = Nat.testBit packed (n * l + p) := by
  change Nat.testBit ((packed >>> (n * l)) &&& ((1 <<< n) - 1)) p = Nat.testBit packed (n * l + p)
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true hp, Bool.and_true]

end CombAndReal

/-! ### 2. `𝔽_2` Two-Term Grassmann–Plücker Parity Refutation -/

section F2Plucker

/-- Explicit `3 × 3` determinant of three vectors in `Fin 3 → ℝ`. -/
def det3 (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

theorem det3_eq_cross_dot (x y z : Fin 3 → ℝ) :
    det3 x y z = (crossProduct x y) ⬝ᵥ z := by
  simp [det3, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem det3_swap12 (x y z : Fin 3 → ℝ) : det3 y x z = -det3 x y z := by
  simp only [det3]; ring

theorem det3_swap23 (x y z : Fin 3 → ℝ) : det3 x z y = -det3 x y z := by
  simp only [det3]; ring

/-- **Three-term Grassmann–Plücker identity** in `ℝ³` (pure polynomial identity). -/
theorem three_term_plucker (a b c d e : Fin 3 → ℝ) :
    det3 a b d * det3 a c e - det3 a b e * det3 a c d = det3 a b c * det3 a d e := by
  simp only [det3]; ring

/-- If `x, y, z` are all orthogonal to a nonzero covector `u`, then `det3 x y z = 0`. -/
theorem det3_eq_zero_of_dot_eq_zero {x y z u : Fin 3 → ℝ} (hu : u ≠ 0)
    (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0) (hz : z ⬝ᵥ u = 0) : det3 x y z = 0 := by
  have h0 : x 0 * u 0 + x 1 * u 1 + x 2 * u 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hx
  have h1 : y 0 * u 0 + y 1 * u 1 + y 2 * u 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hy
  have h2 : z 0 * u 0 + z 1 * u 1 + z 2 * u 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hz
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu; funext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2]
  rcases hne with hu0 | hu1 | hu2
  · apply mul_left_cancel₀ hu0
    calc u 0 * det3 x y z
        = (y 1 * z 2 - y 2 * z 1) * (x 0 * u 0 + x 1 * u 1 + x 2 * u 2)
        - (x 1 * z 2 - x 2 * z 1) * (y 0 * u 0 + y 1 * u 1 + y 2 * u 2)
        + (x 1 * y 2 - x 2 * y 1) * (z 0 * u 0 + z 1 * u 1 + z 2 * u 2) := by
          simp only [det3]; ring
      _ = 0 := by rw [h0, h1, h2]; ring
      _ = u 0 * 0 := by ring
  · apply mul_left_cancel₀ hu1
    calc u 1 * det3 x y z
        = -(y 0 * z 2 - y 2 * z 0) * (x 0 * u 0 + x 1 * u 1 + x 2 * u 2)
        + (x 0 * z 2 - x 2 * z 0) * (y 0 * u 0 + y 1 * u 1 + y 2 * u 2)
        - (x 0 * y 2 - x 2 * y 0) * (z 0 * u 0 + z 1 * u 1 + z 2 * u 2) := by
          simp only [det3]; ring
      _ = 0 := by rw [h0, h1, h2]; ring
      _ = u 1 * 0 := by ring
  · apply mul_left_cancel₀ hu2
    calc u 2 * det3 x y z
        = (y 0 * z 1 - y 1 * z 0) * (x 0 * u 0 + x 1 * u 1 + x 2 * u 2)
        - (x 0 * z 1 - x 1 * z 0) * (y 0 * u 0 + y 1 * u 1 + y 2 * u 2)
        + (x 0 * y 1 - x 1 * y 0) * (z 0 * u 0 + z 1 * u 1 + z 2 * u 2) := by
          simp only [det3]; ring
      _ = 0 := by rw [h0, h1, h2]; ring
      _ = u 2 * 0 := by ring

/-- If `x, y` represent distinct projective points orthogonal to `u ≠ 0`, then `x × y` is a
nonzero scalar multiple of `u`. -/
theorem crossProduct_eq_smul_of_dot_eq_zero {x y u : Fin 3 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hxy : mk ℝ x hx ≠ mk ℝ y hy) (hxu : x ⬝ᵥ u = 0) (hyu : y ⬝ᵥ u = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ crossProduct x y = c • u := by
  have hcr : crossProduct x y ≠ 0 := by
    intro h0
    exact hxy ((mk_eq_mk_iff_crossProduct_eq_zero hx hy).mpr h0)
  have heq : mk ℝ (crossProduct x y) hcr = mk ℝ u hu := by
    have h1 : (mk ℝ x hx).orthogonal (mk ℝ (crossProduct x y) hcr) := by
      rw [orthogonal_mk]
      simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    have h2 : (mk ℝ y hy).orthogonal (mk ℝ (crossProduct x y) hcr) := by
      rw [orthogonal_mk]
      simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    have h3 : (mk ℝ x hx).orthogonal (mk ℝ u hu) := (orthogonal_mk hx hu).mpr hxu
    have h4 : (mk ℝ y hy).orthogonal (mk ℝ u hu) := (orthogonal_mk hy hu).mpr hyu
    exact (Configuration.ofField.eq_or_eq_of_orthogonal h1 h2 h3 h4).resolve_left hxy
  rw [Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨c, hc⟩
  exact ⟨(c : ℝ), c.ne_zero, by simpa [Units.smul_def] using hc.symm⟩

/-- If distinct points `a, b` lie on line `l` and `d` does not lie on `l`, then
`det3 (v a) (v b) (v d) ≠ 0` unconditionally (no general-position hypothesis needed!). -/
theorem det3_ne_zero_of_line {v_a v_b v_d u : Fin 3 → ℝ}
    (ha : v_a ≠ 0) (hb : v_b ≠ 0) (hu : u ≠ 0)
    (hab : mk ℝ v_a ha ≠ mk ℝ v_b hb)
    (hau : v_a ⬝ᵥ u = 0) (hbu : v_b ⬝ᵥ u = 0) (hdu : v_d ⬝ᵥ u ≠ 0) :
    det3 v_a v_b v_d ≠ 0 := by
  obtain ⟨c, hc, hcr⟩ := crossProduct_eq_smul_of_dot_eq_zero ha hb hu hab hau hbu
  rw [det3_eq_cross_dot, hcr, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  exact mul_ne_zero hc hdu

/-- Combinatorial rank `C(c, 3) + C(b, 2) + a` for an ordered triple `a < b < c`. -/
@[expose] def combRank3 (a b c : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul c (Nat.mul (Nat.sub c 1) (Nat.sub c 2))) 6)
    (Nat.add (Nat.shiftRight (Nat.mul b (Nat.sub b 1)) 1) a)

private lemma combRank3_eq_choose {a b c : ℕ} :
    combRank3 a b c = c * (c - 1) * (c - 2) / 6 + (b * (b - 1) / 2 + a) := by
  change c * ((c - 1) * (c - 2)) / 6 + ((b * (b - 1)) >>> 1 + a) = _
  rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_assoc]

private lemma choose2_lt_choose2 {b₁ b₂ a₁ : ℕ} (ha₁ : a₁ < b₁) (hb : b₁ < b₂) :
    b₁ * (b₁ - 1) / 2 + a₁ < b₂ * (b₂ - 1) / 2 := by
  have h1 : b₁ * (b₁ - 1) / 2 + b₁ = (b₁ + 1) * b₁ / 2 := by
    have hev : Even (b₁ * (b₁ - 1)) := Nat.even_mul_pred_self b₁
    rcases hev with ⟨k, hk⟩
    have hmul : (b₁ + 1) * b₁ = 2 * (k + b₁) := by
      rcases b₁ with _ | m
      · omega
      · simp only [Nat.add_sub_cancel] at hk ⊢; linarith
    omega
  have h2 : (b₁ + 1) * b₁ / 2 ≤ b₂ * (b₂ - 1) / 2 := by
    apply Nat.div_le_div_right
    have hle1 : b₁ + 1 ≤ b₂ := hb
    have hle2 : b₁ ≤ b₂ - 1 := by omega
    exact Nat.mul_le_mul hle1 hle2
  omega

private lemma choose2_add_lt_choose3_diff {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    b * (b - 1) / 2 + a < c * (c - 1) / 2 :=
  choose2_lt_choose2 hab hbc

private lemma choose3_step (c : ℕ) (hc : 2 ≤ c) :
    c * (c - 1) * (c - 2) / 6 + c * (c - 1) / 2 = (c + 1) * c * (c - 1) / 6 := by
  have hd6 : 6 ∣ c * (c - 1) * (c - 2) := by
    rcases c with _ | _ | m
    · omega
    · omega
    · simp only [Nat.add_sub_cancel]
      have h3 : 3 ∣ (m + 2) * (m + 1) * m := by
        have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases this with h | h | h
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
        · have : 3 ∣ m + 2 := Nat.dvd_of_mod_eq_zero (by omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _
        · have : 3 ∣ m + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _
      have h2 : 2 ∣ (m + 2) * (m + 1) * m := by
        rcases Nat.even_mul_pred_self (m + 1) with ⟨k, hk⟩
        have hk' : (m + 1) * m = 2 * k := by
          simp only [Nat.add_sub_cancel] at hk; omega
        exact ⟨(m + 2) * k, by rw [Nat.mul_assoc, hk']; ring⟩
      exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3)
  have hd2 : 2 ∣ c * (c - 1) := by
    rcases Nat.even_mul_pred_self c with ⟨k, hk⟩; exact ⟨k, by omega⟩
  rcases hd6 with ⟨q6, hq6⟩
  rcases hd2 with ⟨q2, hq2⟩
  have hmul : (c + 1) * c * (c - 1) = 6 * (q6 + q2) := by
    rcases c with _ | _ | m
    · omega
    · omega
    · have hm1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hm2 : m + 1 + 1 - 2 = m := by omega
      rw [hm1, hm2] at hq6
      rw [hm1] at hq2 ⊢
      have heq : (m + 1 + 1 + 1) * (m + 1 + 1) * (m + 1) =
          (m + 1 + 1) * (m + 1) * m + 3 * ((m + 1 + 1) * (m + 1)) := by ring
      rw [heq, hq6, hq2]; ring
  omega

private lemma choose3_mono {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    c₁ * (c₁ - 1) * (c₁ - 2) / 6 ≤ c₂ * (c₂ - 1) * (c₂ - 2) / 6 := by
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)) (Nat.sub_le_sub_right h 2)

/-- `combRank3` is strictly injective on strictly ordered triples `a < b < c`. -/
theorem combRank3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h1 : a₁ < b₁) (h2 : b₁ < c₁) (h3 : a₂ < b₂) (h4 : b₂ < c₂)
    (heq : combRank3 a₁ b₁ c₁ = combRank3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rw [combRank3_eq_choose, combRank3_eq_choose] at heq
  have hc : c₁ = c₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := choose2_add_lt_choose3_diff h1 h2
      have hst := choose3_step c₁ (by omega)
      have hmo := choose3_mono (show c₁ + 1 ≤ c₂ by omega)
      have hsub : (c₁ + 1 - 1) = c₁ := by omega
      have hsub2 : (c₁ + 1 - 2) = c₁ - 1 := by omega
      rw [hsub, hsub2] at hmo
      omega
    · have hlt2 := choose2_add_lt_choose3_diff h3 h4
      have hst := choose3_step c₂ (by omega)
      have hmo := choose3_mono (show c₂ + 1 ≤ c₁ by omega)
      have hsub : (c₂ + 1 - 1) = c₂ := by omega
      have hsub2 : (c₂ + 1 - 2) = c₂ - 1 := by omega
      rw [hsub, hsub2] at hmo
      omega
  subst hc
  have hba : b₁ * (b₁ - 1) / 2 + a₁ = b₂ * (b₂ - 1) / 2 + a₂ := by omega
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := choose2_lt_choose2 h1 hlt; omega
    · have := choose2_lt_choose2 h3 hgt; omega
  subst hb
  exact ⟨by omega, rfl, rfl⟩

/-- Sort `(a, b, c)` into ascending order while tracking permutation parity (`0` even, `1` odd),
returning `(combRank3 x y z <<< 1) ||| parity`. -/
@[expose] def tripleRank (a b c : ℕ) : ℕ :=
  let p1 := if Nat.ble a b then (a, b, 0) else (b, a, 1)
  let p2 := if Nat.ble p1.2.1 c then (p1.2.1, c, p1.2.2) else (c, p1.2.1, Nat.xor p1.2.2 1)
  let p3 := if Nat.ble p1.1 p2.1 then (p1.1, p2.1, p2.2.2) else (p2.1, p1.1, Nat.xor p2.2.2 1)
  Nat.lor (Nat.shiftLeft (combRank3 p3.1 p3.2.1 p2.2.1) 1) p3.2.2

/-- Check one packed `30`-bit two-term Plücker equation `(l, a, b, c, d, e)` with layout
`l(5) | a(5) | b(5) | c(5) | d(5) | e(5)`. Returns `(ok, mask, parity)`. -/
@[expose] def checkF2Eq (n packed w : ℕ) : Bool × ℕ × ℕ :=
  let l := Nat.land w 0x1f
  let a := Nat.land (Nat.shiftRight w 5) 0x1f
  let b := Nat.land (Nat.shiftRight w 10) 0x1f
  let c := Nat.land (Nat.shiftRight w 15) 0x1f
  let d := Nat.land (Nat.shiftRight w 20) 0x1f
  let e := Nat.land (Nat.shiftRight w 25) 0x1f
  let lm := getLineMask n packed l
  let onL (p : ℕ) := !Nat.beq (Nat.land lm (Nat.shiftLeft 1 p)) 0
  if Nat.blt l n && Nat.blt a n && Nat.blt b n && Nat.blt c n && Nat.blt d n && Nat.blt e n &&
     !Nat.beq a b && !Nat.beq a c && !Nat.beq b c && !Nat.beq d e &&
     onL a && onL b && onL c && !onL d && !onL e then
    let r1 := tripleRank a b d
    let r2 := tripleRank a c e
    let r3 := tripleRank a b e
    let r4 := tripleRank a c d
    let m := Nat.xor
      (Nat.xor (Nat.shiftLeft 1 (Nat.shiftRight r1 1)) (Nat.shiftLeft 1 (Nat.shiftRight r2 1)))
      (Nat.xor (Nat.shiftLeft 1 (Nat.shiftRight r3 1)) (Nat.shiftLeft 1 (Nat.shiftRight r4 1)))
    let s := Nat.land (Nat.xor (Nat.xor r1 r2) (Nat.xor r3 r4)) 1
    (true, m, s)
  else
    (false, 0, 0)

/-- Divide-and-conquer `𝔽_2` parity sum over `k` packed `30`-bit equations (depth `d` supports up to
`2^d` equations). Returns `(allOk, xorMask, xorParity)`. -/
@[expose] def checkF2Tree (n packed : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, k, bits =>
    if Nat.beq k 0 then (true, 0, 0) else checkF2Eq n packed (Nat.land bits 0x3fffffff)
  | d + 1, k, bits =>
    if Nat.beq k 0 then (true, 0, 0)
    else
      let half := Nat.shiftLeft 1 d
      if Nat.ble k half then checkF2Tree n packed d k bits
      else
        let (ok1, m1, s1) := checkF2Tree n packed d half bits
        let (ok2, m2, s2) := checkF2Tree n packed d (Nat.sub k half)
          (Nat.shiftRight bits (Nat.mul half 30))
        (ok1 && ok2, Nat.xor m1 m2, Nat.xor s1 s2)

/-- Product of `f k` over all set bits `k` of `mask`. -/
def prodMaskFin (f : ℕ → ℤ) (mask : ℕ) : ℤ :=
  ∏ k ∈ (Finset.range (Nat.log2 mask + 1)).filter (fun k ↦ Nat.testBit mask k = true), f k

private lemma prodMaskFin_eq_range (f : ℕ → ℤ) (mask N : ℕ) (hN : mask < 2 ^ N) :
    prodMaskFin f mask =
      ∏ k ∈ (Finset.range N).filter (fun k ↦ Nat.testBit mask k = true), f k := by
  unfold prodMaskFin
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hk⟩
    refine ⟨?_, hk⟩
    by_contra hge
    have hlt : mask < 2 ^ k := lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hk; cases hk
  · rintro ⟨_, hk⟩
    refine ⟨?_, hk⟩
    by_cases hm : mask = 0
    · subst hm; simp at hk
    · have hlog : mask < 2 ^ (Nat.log2 mask + 1) := Nat.lt_log2_self
      by_contra hge
      have hlt : mask < 2 ^ k := lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hk; cases hk

theorem prodMaskFin_zero (f : ℕ → ℤ) : prodMaskFin f 0 = 1 := by
  rw [prodMaskFin_eq_range f 0 0 (by decide)]; simp

theorem prodMaskFin_one_shiftLeft (f : ℕ → ℤ) (k : ℕ) :
    prodMaskFin f (1 <<< k) = f k := by
  rw [prodMaskFin_eq_range f (1 <<< k) (k + 1) (by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))]
  have hfilt : (Finset.range (k + 1)).filter (fun i ↦ Nat.testBit (1 <<< k) i = true) = {k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.testBit_shiftLeft]
    constructor
    · rintro ⟨_, h1⟩
      by_cases hik : k ≤ i
      · simp only [decide_eq_true hik, Bool.true_and] at h1
        have h0 : i - k = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1
        omega
      · simp [hik] at h1
    · rintro rfl; simp
  rw [hfilt, Finset.prod_singleton]

theorem prodMaskFin_xor {f : ℕ → ℤ} (hf : ∀ k, f k * f k = 1) (a b : ℕ) :
    prodMaskFin f (a ^^^ b) = prodMaskFin f a * prodMaskFin f b := by
  let N := max a b + 1
  have ha : a < 2 ^ N := lt_of_lt_of_le (by omega : a < N) Nat.lt_two_pow_self.le
  have hb : b < 2 ^ N := lt_of_lt_of_le (by omega : b < N) Nat.lt_two_pow_self.le
  have hab : a ^^^ b < 2 ^ N := Nat.xor_lt_two_pow ha hb
  rw [prodMaskFin_eq_range f (a ^^^ b) N hab,
      prodMaskFin_eq_range f a N ha,
      prodMaskFin_eq_range f b N hb]
  have hrewrite : ∀ m : ℕ,
      ∏ k ∈ (Finset.range N).filter (fun k ↦ Nat.testBit m k = true), f k =
      ∏ k ∈ Finset.range N, if Nat.testBit m k = true then f k else 1 := by
    intro m; rw [Finset.prod_filter]
  rw [hrewrite, hrewrite, hrewrite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.testBit_xor]
  cases Nat.testBit a k <;> cases Nat.testBit b k <;> simp [hf k]

private noncomputable def signInt (r : ℝ) : ℤ := if 0 < r then 1 else -1

private lemma signInt_mul_self (r : ℝ) : signInt r * signInt r = 1 := by
  unfold signInt; split_ifs <;> norm_num

private lemma signInt_neg {r : ℝ} (hr : r ≠ 0) : signInt (-r) = -signInt r := by
  unfold signInt
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have h1 : ¬ 0 < r := not_lt.mpr hlt.le
    have h2 : 0 < -r := neg_pos.mpr hlt
    simp [h1, h2]
  · have h1 : ¬ 0 < -r := not_lt.mpr (neg_nonpos.mpr hgt.le)
    simp [h1, hgt]

private lemma signInt_mul {r₁ r₂ : ℝ} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
    signInt (r₁ * r₂) = signInt r₁ * signInt r₂ := by
  unfold signInt
  rcases lt_or_gt_of_ne h₁ with h₁lt | h₁gt <;> rcases lt_or_gt_of_ne h₂ with h₂lt | h₂gt
  · have : 0 < r₁ * r₂ := mul_pos_of_neg_of_neg h₁lt h₂lt
    simp [this, not_lt.mpr h₁lt.le, not_lt.mpr h₂lt.le]
  · have : r₁ * r₂ < 0 := mul_neg_of_neg_of_pos h₁lt h₂gt
    simp [not_lt.mpr this.le, not_lt.mpr h₁lt.le, h₂gt]
  · have : r₁ * r₂ < 0 := mul_neg_of_pos_of_neg h₁gt h₂lt
    simp [not_lt.mpr this.le, h₁gt, not_lt.mpr h₂lt.le]
  · have : 0 < r₁ * r₂ := mul_pos h₁gt h₂gt
    simp [this, h₁gt, h₂gt]

private lemma paritySign_xor (s₁ s₂ : ℕ) :
    (if (s₁ ^^^ s₂) % 2 = 0 then (1 : ℤ) else -1) =
      (if s₁ % 2 = 0 then 1 else -1) * (if s₂ % 2 = 0 then 1 else -1) := by
  have h : (s₁ ^^^ s₂) % 2 = (s₁ % 2 + s₂ % 2) % 2 := by
    have h0 := Nat.testBit_xor s₁ s₂ 0
    simp only [Nat.testBit_zero] at h0
    rcases Nat.mod_two_eq_zero_or_one s₁ with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one s₂ with h2 | h2 <;>
      simp [h1, h2] at h0 ⊢ <;> omega
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one s₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one s₂ with h2 | h2 <;> simp [h1, h2]

private lemma det3_tripleRank_sign {n : ℕ} (v : Fin n → Fin 3 → ℝ)
    (f : ℕ → ℤ)
    (hf : ∀ (x y z : Fin n), x.1 < y.1 → y.1 < z.1 →
      det3 (v x) (v y) (v z) ≠ 0 → f (combRank3 x.1 y.1 z.1) = signInt (det3 (v x) (v y) (v z)))
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdet : det3 (v a) (v b) (v c) ≠ 0) :
    f (Nat.shiftRight (tripleRank a.1 b.1 c.1) 1) =
      signInt (det3 (v a) (v b) (v c)) *
        (if (tripleRank a.1 b.1 c.1) % 2 = 0 then 1 else -1) := by
  have h12 : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  have h13 : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h)
  have h23 : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
  have haux : ∀ (x y z : Fin n) (s : ℕ), s < 2 → x.1 < y.1 → y.1 < z.1 →
      (Nat.shiftRight (Nat.lor (Nat.shiftLeft (combRank3 x.1 y.1 z.1) 1) s) 1 =
        combRank3 x.1 y.1 z.1) ∧
      ((Nat.lor (Nat.shiftLeft (combRank3 x.1 y.1 z.1) 1) s) % 2 = s) := by
    intro x y z s hs _ _
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      change Nat.testBit (((combRank3 x.1 y.1 z.1 <<< 1) ||| s) >>> 1) i =
        Nat.testBit (combRank3 x.1 y.1 z.1) i
      rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hpow : 2 ^ 1 ≤ 2 ^ (1 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      have hs0 : Nat.testBit s (1 + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hs hpow)
      simp [hs0]
    · have h0 : Nat.testBit ((combRank3 x.1 y.1 z.1 <<< 1) ||| s) 0 = Nat.testBit s 0 := by
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp
      simp only [Nat.testBit_zero] at h0
      have hmod : ((combRank3 x.1 y.1 z.1 <<< 1) ||| s) % 2 = s % 2 := by
        rcases Nat.mod_two_eq_zero_or_one ((combRank3 x.1 y.1 z.1 <<< 1) ||| s) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one s with h2 | h2 <;> simp [h1, h2] at h0 ⊢
      change ((combRank3 x.1 y.1 z.1 <<< 1) ||| s) % 2 = s
      rw [hmod, Nat.mod_eq_of_lt hs]
  have hxor01 : Nat.xor 0 1 = 1 := rfl
  have hxor11 : Nat.xor 1 1 = 0 := rfl
  unfold tripleRank
  by_cases h1 : a.1 ≤ b.1 <;> by_cases h2 : b.1 ≤ c.1 <;> by_cases h3 : a.1 ≤ c.1
  · -- a < b < c (s = 0)
    have hab' : a.1 < b.1 := by omega
    have hbc' : b.1 < c.1 := by omega
    have hble1 : Nat.ble a.1 b.1 = true := Nat.ble_eq.mpr h1
    have hble2 : Nat.ble b.1 c.1 = true := Nat.ble_eq.mpr h2
    simp only [hble1, hble2, ↓reduceIte]
    obtain ⟨hr, hm⟩ := haux a b c 0 (by decide) hab' hbc'
    rw [hr, hm, hf a b c hab' hbc' hdet]; norm_num
  · omega
  · -- a < c < b (s = 1)
    have hac' : a.1 < c.1 := by omega
    have hcb' : c.1 < b.1 := by omega
    have hble1 : Nat.ble a.1 b.1 = true := Nat.ble_eq.mpr h1
    have hble2 : Nat.ble b.1 c.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h2 (Nat.ble_eq.mp h)
    have hble3 : Nat.ble a.1 c.1 = true := Nat.ble_eq.mpr h3
    simp only [hble1, ↓reduceIte]
    simp only [hble2, Bool.false_eq_true, ↓reduceIte]
    simp only [hble3, ↓reduceIte, hxor01]
    obtain ⟨hr, hm⟩ := haux a c b 1 (by decide) hac' hcb'
    have hdet' : det3 (v a) (v c) (v b) ≠ 0 := by rw [det3_swap23]; exact neg_ne_zero.mpr hdet
    rw [hr, hm, hf a c b hac' hcb' hdet', det3_swap23, signInt_neg hdet]; norm_num
  · -- c < a < b (s = 0)
    have hca' : c.1 < a.1 := by omega
    have hab' : a.1 < b.1 := by omega
    have hble1 : Nat.ble a.1 b.1 = true := Nat.ble_eq.mpr h1
    have hble2 : Nat.ble b.1 c.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h2 (Nat.ble_eq.mp h)
    have hble3 : Nat.ble a.1 c.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h3 (Nat.ble_eq.mp h)
    simp only [hble1, ↓reduceIte]
    simp only [hble2, Bool.false_eq_true, ↓reduceIte]
    simp only [hble3, Bool.false_eq_true, ↓reduceIte, hxor01, hxor11]
    obtain ⟨hr, hm⟩ := haux c a b 0 (by decide) hca' hab'
    have hsw : det3 (v c) (v a) (v b) = det3 (v a) (v b) (v c) := by
      rw [det3_swap12, det3_swap23, neg_neg]
    have hdet' : det3 (v c) (v a) (v b) ≠ 0 := hsw ▸ hdet
    rw [hr, hm, hf c a b hca' hab' hdet', hsw]; norm_num
  · -- b < a < c (s = 1)
    have hba' : b.1 < a.1 := by omega
    have hac' : a.1 < c.1 := by omega
    have hble1 : Nat.ble a.1 b.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h1 (Nat.ble_eq.mp h)
    have hble2 : Nat.ble a.1 c.1 = true := Nat.ble_eq.mpr h3
    have hble3 : Nat.ble b.1 a.1 = true := Nat.ble_eq.mpr (by omega)
    simp only [hble1, Bool.false_eq_true, ↓reduceIte]
    simp only [hble2, ↓reduceIte]
    simp only [hble3, ↓reduceIte]
    obtain ⟨hr, hm⟩ := haux b a c 1 (by decide) hba' hac'
    have hdet' : det3 (v b) (v a) (v c) ≠ 0 := by rw [det3_swap12]; exact neg_ne_zero.mpr hdet
    rw [hr, hm, hf b a c hba' hac' hdet', det3_swap12, signInt_neg hdet]; norm_num
  · -- b < c < a (s = 0)
    have hbc' : b.1 < c.1 := by omega
    have hca' : c.1 < a.1 := by omega
    have hble1 : Nat.ble a.1 b.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h1 (Nat.ble_eq.mp h)
    have hble2 : Nat.ble a.1 c.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h3 (Nat.ble_eq.mp h)
    have hble3 : Nat.ble b.1 c.1 = true := Nat.ble_eq.mpr h2
    simp only [hble1, Bool.false_eq_true, ↓reduceIte]
    simp only [hble2, Bool.false_eq_true, ↓reduceIte]
    simp only [hble3, ↓reduceIte, hxor11]
    obtain ⟨hr, hm⟩ := haux b c a 0 (by decide) hbc' hca'
    have hsw : det3 (v b) (v c) (v a) = det3 (v a) (v b) (v c) := by
      rw [det3_swap23, det3_swap12, neg_neg]
    have hdet' : det3 (v b) (v c) (v a) ≠ 0 := hsw ▸ hdet
    rw [hr, hm, hf b c a hbc' hca' hdet', hsw]; norm_num
  · omega
  · -- c < b < a (s = 1)
    have hcb' : c.1 < b.1 := by omega
    have hba' : b.1 < a.1 := by omega
    have hble1 : Nat.ble a.1 b.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h1 (Nat.ble_eq.mp h)
    have hble2 : Nat.ble a.1 c.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h3 (Nat.ble_eq.mp h)
    have hble3 : Nat.ble b.1 c.1 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h2 (Nat.ble_eq.mp h)
    simp only [hble1, Bool.false_eq_true, ↓reduceIte]
    simp only [hble2, Bool.false_eq_true, ↓reduceIte]
    simp only [hble3, Bool.false_eq_true, ↓reduceIte, hxor11, hxor01]
    obtain ⟨hr, hm⟩ := haux c b a 1 (by decide) hcb' hba'
    have hsw : det3 (v c) (v b) (v a) = -det3 (v a) (v b) (v c) := by
      rw [det3_swap12, det3_swap23, det3_swap12, neg_neg]
    have hdet' : det3 (v c) (v b) (v a) ≠ 0 := by rw [hsw]; exact neg_ne_zero.mpr hdet
    rw [hr, hm, hf c b a hcb' hba' hdet', hsw, signInt_neg hdet]; norm_num

private lemma checkF2Eq_sound {n packed w : ℕ}
    (v : Fin n → Fin 3 → ℝ) (u : Fin n → Fin 3 → ℝ)
    (hv : ∀ p, v p ≠ 0) (hu : ∀ l, u l ≠ 0)
    (hpts : Function.Injective fun p ↦ mk ℝ (v p) (hv p))
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ unpackInc n packed p l = true)
    (f : ℕ → ℤ) (hf1 : ∀ k, f k * f k = 1)
    (hf : ∀ (x y z : Fin n), x.1 < y.1 → y.1 < z.1 →
      det3 (v x) (v y) (v z) ≠ 0 → f (combRank3 x.1 y.1 z.1) = signInt (det3 (v x) (v y) (v z)))
    (hok : (checkF2Eq n packed w).1 = true) :
    prodMaskFin f (checkF2Eq n packed w).2.1 =
      if (checkF2Eq n packed w).2.2 % 2 = 0 then 1 else -1 := by
  unfold checkF2Eq at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hab⟩, hac⟩, _⟩, _⟩,
      honA⟩, honB⟩, honC⟩, hoffD⟩, hoffE⟩
    let lF : Fin n := ⟨Nat.land w 0x1f, hl⟩
    let aF : Fin n := ⟨Nat.land (Nat.shiftRight w 5) 0x1f, ha⟩
    let bF : Fin n := ⟨Nat.land (Nat.shiftRight w 10) 0x1f, hb⟩
    let cF : Fin n := ⟨Nat.land (Nat.shiftRight w 15) 0x1f, hc⟩
    let dF : Fin n := ⟨Nat.land (Nat.shiftRight w 20) 0x1f, hd⟩
    let eF : Fin n := ⟨Nat.land (Nat.shiftRight w 25) 0x1f, he⟩
    have htb_on : ∀ (p : Fin n),
        (Nat.beq (Nat.land (getLineMask n packed lF.1) (Nat.shiftLeft 1 p.1)) 0 = false) ↔
          unpackInc n packed p lF = true := by
      intro p
      have h0 : (getLineMask n packed lF.1 &&& (1 <<< p.1) = 0) ↔
          Nat.testBit (getLineMask n packed lF.1) p.1 = false := by
        constructor
        · intro h
          have := congrArg (fun x ↦ Nat.testBit x p.1) h
          simp only [Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le, le_refl, decide_true,
            Nat.sub_self, Nat.testBit_one_zero, Bool.and_true, Nat.zero_testBit] at this
          exact this
        · intro h
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
          by_cases hip : p.1 ≤ i
          · rcases eq_or_lt_of_le hip with rfl | hlt'
            · simp [h]
            · simp [hip, Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr (by omega : i - p.1 ≠ 0)]
          · simp [hip]
      change (Nat.beq (getLineMask n packed lF.1 &&& (1 <<< p.1)) 0 = false) ↔ _
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq, h0, testBit_getLineMask p.2]
      simp [unpackInc]
    have hAon : v aF ⬝ᵥ u lF = 0 := (hinc aF lF).mpr ((htb_on aF).mp honA)
    have hBon : v bF ⬝ᵥ u lF = 0 := (hinc bF lF).mpr ((htb_on bF).mp honB)
    have hCon : v cF ⬝ᵥ u lF = 0 := (hinc cF lF).mpr ((htb_on cF).mp honC)
    have hDoff : v dF ⬝ᵥ u lF ≠ 0 := by
      intro h0
      have h1 := (htb_on dF).mpr ((hinc dF lF).mp h0)
      change (!Nat.beq (Nat.land (getLineMask n packed lF.1) (Nat.shiftLeft 1 dF.1)) 0) =
        false at hoffD
      rw [h1] at hoffD; cases hoffD
    have hEoff : v eF ⬝ᵥ u lF ≠ 0 := by
      intro h0
      have h1 := (htb_on eF).mpr ((hinc eF lF).mp h0)
      change (!Nat.beq (Nat.land (getLineMask n packed lF.1) (Nat.shiftLeft 1 eF.1)) 0) =
        false at hoffE
      rw [h1] at hoffE; cases hoffE
    have habF : aF ≠ bF := fun h ↦ by
      have hval : aF.1 = bF.1 := congrArg Fin.val h
      have hbeq : Nat.beq aF.1 bF.1 = true := Nat.beq_eq.mpr hval
      rw [hbeq] at hab; cases hab
    have hacF : aF ≠ cF := fun h ↦ by
      have hval : aF.1 = cF.1 := congrArg Fin.val h
      have hbeq : Nat.beq aF.1 cF.1 = true := Nat.beq_eq.mpr hval
      rw [hbeq] at hac; cases hac
    have hadF : aF ≠ dF := fun h ↦ hDoff (h ▸ hAon)
    have haeF : aF ≠ eF := fun h ↦ hEoff (h ▸ hAon)
    have hbdF : bF ≠ dF := fun h ↦ hDoff (h ▸ hBon)
    have hbeF : bF ≠ eF := fun h ↦ hEoff (h ▸ hBon)
    have hcdF : cF ≠ dF := fun h ↦ hDoff (h ▸ hCon)
    have hceF : cF ≠ eF := fun h ↦ hEoff (h ▸ hCon)
    have hd1 : det3 (v aF) (v bF) (v dF) ≠ 0 :=
      det3_ne_zero_of_line (hv aF) (hv bF) (hu lF) (fun h ↦ habF (hpts h)) hAon hBon hDoff
    have hd2 : det3 (v aF) (v cF) (v eF) ≠ 0 :=
      det3_ne_zero_of_line (hv aF) (hv cF) (hu lF) (fun h ↦ hacF (hpts h)) hAon hCon hEoff
    have hd3 : det3 (v aF) (v bF) (v eF) ≠ 0 :=
      det3_ne_zero_of_line (hv aF) (hv bF) (hu lF) (fun h ↦ habF (hpts h)) hAon hBon hEoff
    have hd4 : det3 (v aF) (v cF) (v dF) ≠ 0 :=
      det3_ne_zero_of_line (hv aF) (hv cF) (hu lF) (fun h ↦ hacF (hpts h)) hAon hCon hDoff
    have hgp : det3 (v aF) (v bF) (v dF) * det3 (v aF) (v cF) (v eF) =
        det3 (v aF) (v bF) (v eF) * det3 (v aF) (v cF) (v dF) := by
      have h0 := three_term_plucker (v aF) (v bF) (v cF) (v dF) (v eF)
      have habc : det3 (v aF) (v bF) (v cF) = 0 :=
        det3_eq_zero_of_dot_eq_zero (hu lF) hAon hBon hCon
      rw [habc, zero_mul] at h0
      exact sub_eq_zero.mp h0
    have hsgn : signInt (det3 (v aF) (v bF) (v dF)) * signInt (det3 (v aF) (v cF) (v eF)) *
        (signInt (det3 (v aF) (v bF) (v eF)) * signInt (det3 (v aF) (v cF) (v dF))) = 1 := by
      rw [← signInt_mul hd1 hd2, ← signInt_mul hd3 hd4, hgp, signInt_mul_self]
    have h1 := det3_tripleRank_sign v f hf habF hadF hbdF hd1
    have h2 := det3_tripleRank_sign v f hf hacF haeF hceF hd2
    have h3 := det3_tripleRank_sign v f hf habF haeF hbeF hd3
    have h4 := det3_tripleRank_sign v f hf hacF hadF hcdF hd4
    change prodMaskFin f
        (((1 <<< (Nat.shiftRight (tripleRank aF.1 bF.1 dF.1) 1)) ^^^
          (1 <<< (Nat.shiftRight (tripleRank aF.1 cF.1 eF.1) 1))) ^^^
         ((1 <<< (Nat.shiftRight (tripleRank aF.1 bF.1 eF.1) 1)) ^^^
          (1 <<< (Nat.shiftRight (tripleRank aF.1 cF.1 dF.1) 1)))) =
      if (((tripleRank aF.1 bF.1 dF.1 ^^^ tripleRank aF.1 cF.1 eF.1) ^^^
           (tripleRank aF.1 bF.1 eF.1 ^^^ tripleRank aF.1 cF.1 dF.1)) &&& 1) % 2 = 0
      then 1 else -1
    rw [prodMaskFin_xor hf1, prodMaskFin_xor hf1, prodMaskFin_xor hf1,
        prodMaskFin_one_shiftLeft, prodMaskFin_one_shiftLeft,
        prodMaskFin_one_shiftLeft, prodMaskFin_one_shiftLeft, h1, h2, h3, h4]
    have hand1 : ∀ x : ℕ, (x &&& 1) % 2 = x % 2 := fun x ↦ by
      rw [Nat.and_one_is_mod, Nat.mod_mod]
    rw [hand1, paritySign_xor, paritySign_xor, paritySign_xor]
    calc (signInt (det3 (v aF) (v bF) (v dF)) *
            if tripleRank aF.1 bF.1 dF.1 % 2 = 0 then 1 else -1) *
          (signInt (det3 (v aF) (v cF) (v eF)) *
            if tripleRank aF.1 cF.1 eF.1 % 2 = 0 then 1 else -1) *
         ((signInt (det3 (v aF) (v bF) (v eF)) *
            if tripleRank aF.1 bF.1 eF.1 % 2 = 0 then 1 else -1) *
          (signInt (det3 (v aF) (v cF) (v dF)) *
            if tripleRank aF.1 cF.1 dF.1 % 2 = 0 then 1 else -1))
        = (signInt (det3 (v aF) (v bF) (v dF)) * signInt (det3 (v aF) (v cF) (v eF)) *
            (signInt (det3 (v aF) (v bF) (v eF)) * signInt (det3 (v aF) (v cF) (v dF)))) *
          ((if tripleRank aF.1 bF.1 dF.1 % 2 = 0 then 1 else -1) *
           (if tripleRank aF.1 cF.1 eF.1 % 2 = 0 then 1 else -1) *
           ((if tripleRank aF.1 bF.1 eF.1 % 2 = 0 then 1 else -1) *
            (if tripleRank aF.1 cF.1 dF.1 % 2 = 0 then 1 else -1))) := by ring
      _ = _ := by rw [hsgn, one_mul]
  · cases hok

/-- **Unconditional `𝔽_2` Two-Term Grassmann–Plücker Parity Refutation Theorem**:
if `checkF2Tree n packed d k bits = (true, 0, 1)`, then `unpackInc n packed` has no real geometric
realization in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem not_hasRealGeom_of_checkF2Tree {n packed d k bits : ℕ}
    (hchk : checkF2Tree n packed d k bits = (true, 0, 1)) :
    ¬ HasRealGeom n (unpackInc n packed) := by
  intro hr
  classical
  rcases hr with ⟨pts, lns, hpts, _, hinc⟩
  let v : Fin n → Fin 3 → ℝ := fun p ↦ (pts p).rep
  let u : Fin n → Fin 3 → ℝ := fun l ↦ (lns l).rep
  have hv : ∀ p, v p ≠ 0 := fun p ↦ Projectivization.rep_ne_zero (pts p)
  have hu : ∀ l, u l ≠ 0 := fun l ↦ Projectivization.rep_ne_zero (lns l)
  have hpts' : Function.Injective fun p ↦ mk ℝ (v p) (hv p) := by
    intro p₁ p₂ h
    apply hpts
    rw [← Projectivization.mk_rep (pts p₁), ← Projectivization.mk_rep (pts p₂)]
    exact h
  have hinc' : ∀ p l, v p ⬝ᵥ u l = 0 ↔ unpackInc n packed p l = true := by
    intro p l
    rw [← orthogonal_mk (hv p) (hu l), Projectivization.mk_rep, Projectivization.mk_rep]
    exact hinc p l
  let f : ℕ → ℤ := fun r ↦
    if h : ∃ (x y z : Fin n), x.1 < y.1 ∧ y.1 < z.1 ∧ combRank3 x.1 y.1 z.1 = r then
      signInt (det3 (v h.choose) (v h.choose_spec.choose) (v h.choose_spec.choose_spec.choose))
    else 1
  have hf1 : ∀ r, f r * f r = 1 := by
    intro r; dsimp only [f]; split_ifs
    · exact signInt_mul_self _
    · norm_num
  have hf : ∀ (x y z : Fin n), x.1 < y.1 → y.1 < z.1 →
      det3 (v x) (v y) (v z) ≠ 0 →
      f (combRank3 x.1 y.1 z.1) = signInt (det3 (v x) (v y) (v z)) := by
    intro x y z hxy hyz _
    have hex : ∃ (x' y' z' : Fin n), x'.1 < y'.1 ∧ y'.1 < z'.1 ∧
        combRank3 x'.1 y'.1 z'.1 = combRank3 x.1 y.1 z.1 := ⟨x, y, z, hxy, hyz, rfl⟩
    dsimp only [f]
    simp only [hex, ↓reduceDIte]
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec.choose_spec.choose_spec
    obtain ⟨ex, ey, ez⟩ := combRank3_inj h1 h2 hxy hyz h3
    congr 2
    · exact congrArg v (Fin.ext ex)
    · exact congrArg v (Fin.ext ey)
    · exact congrArg v (Fin.ext ez)
  have htree : ∀ d k bits, (checkF2Tree n packed d k bits).1 = true →
      prodMaskFin f (checkF2Tree n packed d k bits).2.1 =
        if (checkF2Tree n packed d k bits).2.2 % 2 = 0 then 1 else -1 := by
    intro d
    induction d with
    | zero =>
      intro k bits hok
      rw [checkF2Tree] at hok ⊢
      by_cases hk0 : Nat.beq k 0 = true
      · simp [hk0, prodMaskFin_zero]
      · simp only [hk0] at hok ⊢
        exact checkF2Eq_sound v u hv hu hpts' hinc' f hf1 hf hok
    | succ d ih =>
      intro k bits hok
      rw [checkF2Tree] at hok ⊢
      by_cases hk0 : Nat.beq k 0 = true
      · simp [hk0, prodMaskFin_zero]
      · simp only [hk0] at hok ⊢
        by_cases hle : Nat.ble k (Nat.shiftLeft 1 d) = true
        · simp only [hle, ↓reduceIte] at hok ⊢
          exact ih k bits hok
        · simp only [hle] at hok ⊢
          set t1 := checkF2Tree n packed d (Nat.shiftLeft 1 d) bits
          set t2 := checkF2Tree n packed d (Nat.sub k (Nat.shiftLeft 1 d))
            (Nat.shiftRight bits (Nat.mul (Nat.shiftLeft 1 d) 30))
          have hok' : (t1.1 && t2.1) = true := hok
          rcases Bool.and_eq_true_iff.mp hok' with ⟨hok1, hok2⟩
          have h1 := ih (Nat.shiftLeft 1 d) bits hok1
          have h2 := ih (Nat.sub k (Nat.shiftLeft 1 d))
            (Nat.shiftRight bits (Nat.mul (Nat.shiftLeft 1 d) 30)) hok2
          change prodMaskFin f (t1.2.1 ^^^ t2.2.1) =
            if (t1.2.2 ^^^ t2.2.2) % 2 = 0 then 1 else -1
          rw [prodMaskFin_xor hf1, h1, h2, paritySign_xor]
  have hres := htree d k bits (by rw [hchk])
  rw [hchk] at hres
  simp [prodMaskFin_zero] at hres

end F2Plucker

/-! ### 3. Projective Triangle-Frame Normalization and Coordinate Propagation -/

section ProjFrame

/-- Projective proportionality `x = c • y` for some nonzero scalar `c : ℝ`. -/
def PropEq (x y : Fin 3 → ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ x = c • y

theorem PropEq.refl (x : Fin 3 → ℝ) : PropEq x x :=
  ⟨1, one_ne_zero, by simp⟩

theorem PropEq.symm {x y : Fin 3 → ℝ} (h : PropEq x y) : PropEq y x := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

theorem PropEq.trans {x y z : Fin 3 → ℝ} (h1 : PropEq x y) (h2 : PropEq y z) : PropEq x z := by
  rcases h1 with ⟨c1, hc1, rfl⟩
  rcases h2 with ⟨c2, hc2, rfl⟩
  exact ⟨c1 * c2, mul_ne_zero hc1 hc2, by rw [smul_smul]⟩

/-- Simplify a representative by factoring out a nonzero scalar `c`. -/
theorem PropEq.rescale {x y z : Fin 3 → ℝ} (h : PropEq x y) {c : ℝ} (hc : c ≠ 0)
    (hy : y = c • z) : PropEq x z :=
  h.trans ⟨c, hc, hy⟩

theorem PropEq.ne_zero {x y : Fin 3 → ℝ} (h : PropEq x y) (hx : x ≠ 0) : y ≠ 0 := by
  rcases h with ⟨c, _, rfl⟩
  intro hy; exact hx (by simp [hy])

theorem PropEq.dot_eq_zero {x y x' y' : Fin 3 → ℝ}
    (hx : PropEq x x') (hy : PropEq y y') (h : x ⬝ᵥ y = 0) : x' ⬝ᵥ y' = 0 := by
  rcases hx with ⟨c1, hc1, rfl⟩
  rcases hy with ⟨c2, hc2, rfl⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc1)).resolve_left hc2

theorem PropEq.dot_ne_zero {x y x' y' : Fin 3 → ℝ}
    (hx : PropEq x x') (hy : PropEq y y') (h : x ⬝ᵥ y ≠ 0) : x' ⬝ᵥ y' ≠ 0 := by
  intro h0
  rcases hx with ⟨c1, _, rfl⟩
  rcases hy with ⟨c2, _, rfl⟩
  apply h
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h0, mul_zero, mul_zero]

theorem PropEq.cross_ne_zero {x y x' y' : Fin 3 → ℝ}
    (hx : PropEq x x') (hy : PropEq y y') (h : crossProduct x y ≠ 0) :
    crossProduct x' y' ≠ 0 := by
  intro h0
  rcases hx with ⟨c1, _, rfl⟩
  rcases hy with ⟨c2, _, rfl⟩
  apply h
  have hsm : crossProduct (c1 • x') (c2 • y') = (c1 * c2) • crossProduct x' y' := by
    funext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [hsm, h0, smul_zero]

/-- If `u` is orthogonal to two linearly independent vectors `x, y`, then `u` is proportional to
`crossProduct x y`. -/
theorem propEq_crossProduct_of_dot_eq_zero {x y u : Fin 3 → ℝ}
    (hu : u ≠ 0) (hcr : crossProduct x y ≠ 0) (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0) :
    PropEq u (crossProduct x y) := by
  have hx0 : x ≠ 0 := by intro h; apply hcr; simp [h]
  have hy0 : y ≠ 0 := by intro h; apply hcr; simp [h]
  have hne : mk ℝ x hx0 ≠ mk ℝ y hy0 := by
    intro h; exact hcr ((mk_eq_mk_iff_crossProduct_eq_zero hx0 hy0).mp h)
  obtain ⟨c, hc, heq⟩ := crossProduct_eq_smul_of_dot_eq_zero hx0 hy0 hu hne hx hy
  exact PropEq.symm ⟨c, hc, heq⟩

/-- Line join propagation: if distinct points `p₁, p₂` lie on line `l`, then `u l` is proportional
to `crossProduct x y`. -/
theorem PropEq.line_join {x y p₁ p₂ u : Fin 3 → ℝ}
    (h1 : PropEq p₁ x) (h2 : PropEq p₂ y) (hu : u ≠ 0)
    (hcr : crossProduct p₁ p₂ ≠ 0) (hp1 : p₁ ⬝ᵥ u = 0) (hp2 : p₂ ⬝ᵥ u = 0) :
    PropEq u (crossProduct x y) := by
  have hcr' : crossProduct x y ≠ 0 := h1.cross_ne_zero h2 hcr
  have hx : x ⬝ᵥ u = 0 := h1.dot_eq_zero (PropEq.refl u) hp1
  have hy : y ⬝ᵥ u = 0 := h2.dot_eq_zero (PropEq.refl u) hp2
  exact propEq_crossProduct_of_dot_eq_zero hu hcr' hx hy

/-- Line join propagation combined with rescaling `crossProduct x y = c • z`. -/
theorem PropEq.line_join_eq {x y z p₁ p₂ u : Fin 3 → ℝ}
    (h1 : PropEq p₁ x) (h2 : PropEq p₂ y) (hu : u ≠ 0)
    (hcr : crossProduct p₁ p₂ ≠ 0) (hp1 : p₁ ⬝ᵥ u = 0) (hp2 : p₂ ⬝ᵥ u = 0)
    {c : ℝ} (hc : c ≠ 0) (hz : crossProduct x y = c • z) :
    PropEq u z :=
  (h1.line_join h2 hu hcr hp1 hp2).rescale hc hz

/-- Point meet propagation: if distinct lines `l₁, l₂` pass through point `p`, then `v p` is
proportional to `crossProduct x y`. -/
theorem PropEq.point_meet {x y l₁ l₂ v : Fin 3 → ℝ}
    (h1 : PropEq l₁ x) (h2 : PropEq l₂ y) (hv : v ≠ 0)
    (hcr : crossProduct l₁ l₂ ≠ 0) (hl1 : v ⬝ᵥ l₁ = 0) (hl2 : v ⬝ᵥ l₂ = 0) :
    PropEq v (crossProduct x y) := by
  rw [dotProduct_comm] at hl1 hl2
  exact PropEq.line_join h1 h2 hv hcr hl1 hl2

/-- Point meet propagation combined with rescaling `crossProduct x y = c • z`. -/
theorem PropEq.point_meet_eq {x y z l₁ l₂ v : Fin 3 → ℝ}
    (h1 : PropEq l₁ x) (h2 : PropEq l₂ y) (hv : v ≠ 0)
    (hcr : crossProduct l₁ l₂ ≠ 0) (hl1 : v ⬝ᵥ l₁ = 0) (hl2 : v ⬝ᵥ l₂ = 0)
    {c : ℝ} (hc : c ≠ 0) (hz : crossProduct x y = c • z) :
    PropEq v z :=
  (h1.point_meet h2 hv hcr hl1 hl2).rescale hc hz

/-- Parametric representation of a point `v` on line `w` avoiding `e₂`: if `e₁, e₂` span `w⊥` and
`crossProduct v e₂ ≠ 0`, then `∃ t : ℝ, PropEq v (e₁ + t • e₂)`. -/
theorem PropEq.param_on_line {v w e₁ e₂ : Fin 3 → ℝ}
    (hw : w ≠ 0) (he1 : e₁ ⬝ᵥ w = 0) (he2 : e₂ ⬝ᵥ w = 0)
    (hcr12 : crossProduct e₁ e₂ ≠ 0) (hvw : v ⬝ᵥ w = 0) (hcrv2 : crossProduct v e₂ ≠ 0) :
    ∃ t : ℝ, PropEq v (e₁ + t • e₂) := by
  have hcr12_prop : PropEq w (crossProduct e₁ e₂) :=
    propEq_crossProduct_of_dot_eq_zero hw hcr12 he1 he2
  have h1 : PropEq w (crossProduct v e₂) :=
    propEq_crossProduct_of_dot_eq_zero hw hcrv2 hvw he2
  have hcr_eq : PropEq (crossProduct v e₂) (crossProduct e₁ e₂) := h1.symm.trans hcr12_prop
  rcases hcr_eq with ⟨c₁, hc1, heqc1⟩
  have hsub0 : crossProduct (v - c₁ • e₁) e₂ = 0 := by
    funext i
    have hi := congrFun heqc1 i
    fin_cases i <;> simp [cross_apply] at hi ⊢ <;> linarith
  have he2_ne : e₂ ≠ 0 := by intro h; apply hcr12; simp [h]
  by_cases hdiff : v - c₁ • e₁ = 0
  · refine ⟨0, c₁, hc1, ?_⟩
    rw [zero_smul, add_zero]
    exact sub_eq_zero.mp hdiff
  · have hmk : mk ℝ (v - c₁ • e₁) hdiff = mk ℝ e₂ he2_ne :=
      (mk_eq_mk_iff_crossProduct_eq_zero hdiff he2_ne).mpr hsub0
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨u, hu⟩
    refine ⟨(u : ℝ) / c₁, c₁, hc1, ?_⟩
    funext i
    have hi := congrFun hu i
    simp only [Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, Pi.add_apply] at hi ⊢
    field_simp [hc1]
    linarith

/-- Pure Cramer identity for `3 × 3` rows `r₀, r₁, r₂`. -/
private lemma cramer_dot_identity (r₀ r₁ r₂ x y : Fin 3 → ℝ) :
    (r₀ ⬝ᵥ x) * (crossProduct r₁ r₂ ⬝ᵥ y) +
    (r₁ ⬝ᵥ x) * (crossProduct r₂ r₀ ⬝ᵥ y) +
    (r₂ ⬝ᵥ x) * (crossProduct r₀ r₁ ⬝ᵥ y) =
    det3 r₀ r₁ r₂ * (x ⬝ᵥ y) := by
  simp [det3, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- **Projective Triangle-Frame Normalization**: given any real realization of `inc` and four
points `a, b, c, d` with triangle sides `l_ab, l_ac, l_bc` (so `a, b ∈ l_ab`, `a, c ∈ l_ac`,
`b, c ∈ l_bc`, and the opposite vertex + `d` are off each side), there exist nonzero vector
representatives `v, u : Fin n → Fin 3 → ℝ` satisfying the exact same incidences and distinctness,
normalized to the standard frame `![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1]`. -/
theorem exists_stdFrame_of_triangle {n : ℕ} {inc : Fin n → Fin n → Bool}
    (hr : HasRealGeom n inc)
    (a b c d l_ab l_ac l_bc : Fin n)
    (ha_ab : inc a l_ab = true) (hb_ab : inc b l_ab = true)
    (hc_ab : inc c l_ab = false) (hd_ab : inc d l_ab = false)
    (ha_ac : inc a l_ac = true) (hc_ac : inc c l_ac = true)
    (hb_ac : inc b l_ac = false) (hd_ac : inc d l_ac = false)
    (hb_bc : inc b l_bc = true) (hc_bc : inc c l_bc = true)
    (ha_bc : inc a l_bc = false) (hd_bc : inc d l_bc = false) :
    ∃ (v u : Fin n → Fin 3 → ℝ),
      (∀ p, v p ≠ 0) ∧ (∀ l, u l ≠ 0) ∧
      (∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (u l₁) (u l₂) ≠ 0) ∧
      (∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true) ∧
      PropEq (v a) ![1, 0, 0] ∧ PropEq (v b) ![0, 1, 0] ∧
      PropEq (v c) ![0, 0, 1] ∧ PropEq (v d) ![1, 1, 1] := by
  rcases hr with ⟨pts, lns, hpts, hlns, hinc⟩
  let v0 : Fin n → Fin 3 → ℝ := fun p ↦ (pts p).rep
  let u0 : Fin n → Fin 3 → ℝ := fun l ↦ (lns l).rep
  have hv0 : ∀ p, v0 p ≠ 0 := fun p ↦ Projectivization.rep_ne_zero (pts p)
  have hu0 : ∀ l, u0 l ≠ 0 := fun l ↦ Projectivization.rep_ne_zero (lns l)
  have hinc0 : ∀ p l, v0 p ⬝ᵥ u0 l = 0 ↔ inc p l = true := fun p l ↦ by
    rw [← orthogonal_mk (hv0 p) (hu0 l), Projectivization.mk_rep, Projectivization.mk_rep]
    exact hinc p l
  have hcr_v0 : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v0 p₁) (v0 p₂) ≠ 0 := by
    intro p₁ p₂ hne h0
    apply hne; apply hpts
    rw [← Projectivization.mk_rep (pts p₁), ← Projectivization.mk_rep (pts p₂)]
    exact (mk_eq_mk_iff_crossProduct_eq_zero (hv0 p₁) (hv0 p₂)).mpr h0
  have hcr_u0 : ∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (u0 l₁) (u0 l₂) ≠ 0 := by
    intro l₁ l₂ hne h0
    apply hne; apply hlns
    rw [← Projectivization.mk_rep (lns l₁), ← Projectivization.mk_rep (lns l₂)]
    exact (mk_eq_mk_iff_crossProduct_eq_zero (hu0 l₁) (hu0 l₂)).mpr h0
  have hd0 : v0 d ⬝ᵥ u0 l_bc ≠ 0 := by
    intro h; rw [(hinc0 d l_bc).mp h] at hd_bc; cases hd_bc
  have hd1 : v0 d ⬝ᵥ u0 l_ac ≠ 0 := by
    intro h; rw [(hinc0 d l_ac).mp h] at hd_ac; cases hd_ac
  have hd2 : v0 d ⬝ᵥ u0 l_ab ≠ 0 := by
    intro h; rw [(hinc0 d l_ab).mp h] at hd_ab; cases hd_ab
  let r₀ : Fin 3 → ℝ := (v0 d ⬝ᵥ u0 l_bc)⁻¹ • u0 l_bc
  let r₁ : Fin 3 → ℝ := (v0 d ⬝ᵥ u0 l_ac)⁻¹ • u0 l_ac
  let r₂ : Fin 3 → ℝ := (v0 d ⬝ᵥ u0 l_ab)⁻¹ • u0 l_ab
  have hl_ac_ab : l_ac ≠ l_ab := by
    intro h; subst h; rw [hb_ab] at hb_ac; cases hb_ac
  have hdet_u : det3 (u0 l_bc) (u0 l_ac) (u0 l_ab) ≠ 0 := by
    have hswap : det3 (u0 l_bc) (u0 l_ac) (u0 l_ab) = det3 (u0 l_ac) (u0 l_ab) (u0 l_bc) := by
      rw [det3_swap12, det3_swap23, neg_neg]
    rw [hswap]
    have ha_off : u0 l_bc ⬝ᵥ v0 a ≠ 0 := by
      rw [dotProduct_comm]; intro h; rw [(hinc0 a l_bc).mp h] at ha_bc; cases ha_bc
    have ha_ac' : u0 l_ac ⬝ᵥ v0 a = 0 := by rw [dotProduct_comm]; exact (hinc0 a l_ac).mpr ha_ac
    have ha_ab' : u0 l_ab ⬝ᵥ v0 a = 0 := by rw [dotProduct_comm]; exact (hinc0 a l_ab).mpr ha_ab
    have hmk_ne : mk ℝ (u0 l_ac) (hu0 l_ac) ≠ mk ℝ (u0 l_ab) (hu0 l_ab) := by
      intro h; exact hl_ac_ab (hlns (by
        rw [← Projectivization.mk_rep (lns l_ac), ← Projectivization.mk_rep (lns l_ab)]; exact h))
    exact det3_ne_zero_of_line (hu0 l_ac) (hu0 l_ab) (hv0 a) hmk_ne ha_ac' ha_ab' ha_off
  have hΔ : det3 r₀ r₁ r₂ ≠ 0 := by
    have hsc : det3 r₀ r₁ r₂ =
        (v0 d ⬝ᵥ u0 l_bc)⁻¹ * (v0 d ⬝ᵥ u0 l_ac)⁻¹ * (v0 d ⬝ᵥ u0 l_ab)⁻¹ *
          det3 (u0 l_bc) (u0 l_ac) (u0 l_ab) := by
      simp only [r₀, r₁, r₂, det3, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hd0) (inv_ne_zero hd1))
      (inv_ne_zero hd2)) hdet_u
  let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![r₀ ⬝ᵥ x, r₁ ⬝ᵥ x, r₂ ⬝ᵥ x]
  let S : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ ![crossProduct r₁ r₂ ⬝ᵥ y, crossProduct r₂ r₀ ⬝ᵥ y, crossProduct r₀ r₁ ⬝ᵥ y]
  have hTS : ∀ x y, T x ⬝ᵥ S y = det3 r₀ r₁ r₂ * (x ⬝ᵥ y) := fun x y ↦ by
    simpa [T, S, dotProduct, Fin.sum_univ_three] using cramer_dot_identity r₀ r₁ r₂ x y
  have hT_inj_zero : ∀ x, T x = 0 → x = 0 := by
    intro x hTx
    funext i
    have hi : det3 r₀ r₁ r₂ * (x ⬝ᵥ Pi.single i 1) = 0 := by
      rw [← hTS x (Pi.single i 1), hTx, zero_dotProduct]
    have hdot : x ⬝ᵥ Pi.single i 1 = x i := by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    rw [hdot] at hi
    exact (mul_eq_zero.mp hi).resolve_left hΔ
  have hS_inj_zero : ∀ y, S y = 0 → y = 0 := by
    intro y hSy
    funext i
    have hi : det3 r₀ r₁ r₂ * (Pi.single i 1 ⬝ᵥ y) = 0 := by
      rw [← hTS (Pi.single i 1) y, hSy, dotProduct_zero]
    have hdot : Pi.single i 1 ⬝ᵥ y = y i := by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    rw [hdot] at hi
    exact (mul_eq_zero.mp hi).resolve_left hΔ
  have hT_lin : ∀ (c : ℝ) (x₁ x₂ : Fin 3 → ℝ), T (x₁ - c • x₂) = T x₁ - c • T x₂ := by
    intro c x₁ x₂; funext i; fin_cases i <;> simp [T, dotProduct, Fin.sum_univ_three] <;> ring
  have hS_lin : ∀ (c : ℝ) (y₁ y₂ : Fin 3 → ℝ), S (y₁ - c • y₂) = S y₁ - c • S y₂ := by
    intro c y₁ y₂; funext i; fin_cases i <;> simp [S, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨fun p ↦ T (v0 p), fun l ↦ S (u0 l), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h0; exact hv0 p (hT_inj_zero _ h0)
  · intro l h0; exact hu0 l (hS_inj_zero _ h0)
  · intro p₁ p₂ hne hcr
    have h1 : T (v0 p₁) ≠ 0 := fun h ↦ hv0 p₁ (hT_inj_zero _ h)
    have h2 : T (v0 p₂) ≠ 0 := fun h ↦ hv0 p₂ (hT_inj_zero _ h)
    have hmk := (mk_eq_mk_iff_crossProduct_eq_zero h1 h2).mpr hcr
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have hsub : T (v0 p₁ - (c : ℝ) • v0 p₂) = 0 := by
      rw [hT_lin, ← hc, Units.smul_def, sub_self]
    have heq : v0 p₁ = (c : ℝ) • v0 p₂ := sub_eq_zero.mp (hT_inj_zero _ hsub)
    apply hcr_v0 p₁ p₂ hne
    rw [heq]; funext i; fin_cases i <;> simp
  · intro l₁ l₂ hne hcr
    have h1 : S (u0 l₁) ≠ 0 := fun h ↦ hu0 l₁ (hS_inj_zero _ h)
    have h2 : S (u0 l₂) ≠ 0 := fun h ↦ hu0 l₂ (hS_inj_zero _ h)
    have hmk := (mk_eq_mk_iff_crossProduct_eq_zero h1 h2).mpr hcr
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have hsub : S (u0 l₁ - (c : ℝ) • u0 l₂) = 0 := by
      rw [hS_lin, ← hc, Units.smul_def, sub_self]
    have heq : u0 l₁ = (c : ℝ) • u0 l₂ := sub_eq_zero.mp (hS_inj_zero _ hsub)
    apply hcr_u0 l₁ l₂ hne
    rw [heq]; funext i; fin_cases i <;> simp
  · intro p l
    rw [hTS, mul_eq_zero, or_iff_right hΔ, hinc0 p l]
  · have ha0 : r₀ ⬝ᵥ v0 a ≠ 0 := by
      simp only [r₀, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_bc)]
      exact mul_ne_zero (inv_ne_zero hd0)
        (fun h ↦ by rw [(hinc0 a l_bc).mp h] at ha_bc; cases ha_bc)
    refine ⟨r₀ ⬝ᵥ v0 a, ha0, ?_⟩
    have h1 : r₁ ⬝ᵥ v0 a = 0 := by
      simp only [r₁, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ac),
        (hinc0 a l_ac).mpr ha_ac, mul_zero]
    have h2 : r₂ ⬝ᵥ v0 a = 0 := by
      simp only [r₂, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ab),
        (hinc0 a l_ab).mpr ha_ab, mul_zero]
    funext i; fin_cases i <;> simp [T, h1, h2]
  · have hb1 : r₁ ⬝ᵥ v0 b ≠ 0 := by
      simp only [r₁, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ac)]
      exact mul_ne_zero (inv_ne_zero hd1)
        (fun h ↦ by rw [(hinc0 b l_ac).mp h] at hb_ac; cases hb_ac)
    refine ⟨r₁ ⬝ᵥ v0 b, hb1, ?_⟩
    have h0 : r₀ ⬝ᵥ v0 b = 0 := by
      simp only [r₀, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_bc),
        (hinc0 b l_bc).mpr hb_bc, mul_zero]
    have h2 : r₂ ⬝ᵥ v0 b = 0 := by
      simp only [r₂, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ab),
        (hinc0 b l_ab).mpr hb_ab, mul_zero]
    funext i; fin_cases i <;> simp [T, h0, h2]
  · have hc2 : r₂ ⬝ᵥ v0 c ≠ 0 := by
      simp only [r₂, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ab)]
      exact mul_ne_zero (inv_ne_zero hd2)
        (fun h ↦ by rw [(hinc0 c l_ab).mp h] at hc_ab; cases hc_ab)
    refine ⟨r₂ ⬝ᵥ v0 c, hc2, ?_⟩
    have h0 : r₀ ⬝ᵥ v0 c = 0 := by
      simp only [r₀, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_bc),
        (hinc0 c l_bc).mpr hc_bc, mul_zero]
    have h1 : r₁ ⬝ᵥ v0 c = 0 := by
      simp only [r₁, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ac),
        (hinc0 c l_ac).mpr hc_ac, mul_zero]
    funext i; fin_cases i <;> simp [T, h0, h1]
  · refine ⟨1, one_ne_zero, ?_⟩
    have h0 : r₀ ⬝ᵥ v0 d = 1 := by
      simp only [r₀, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_bc), inv_mul_cancel₀ hd0]
    have h1 : r₁ ⬝ᵥ v0 d = 1 := by
      simp only [r₁, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ac), inv_mul_cancel₀ hd1]
    have h2 : r₂ ⬝ᵥ v0 d = 1 := by
      simp only [r₂, smul_dotProduct, smul_eq_mul, dotProduct_comm (u0 l_ab), inv_mul_cancel₀ hd2]
    funext i; fin_cases i <;> simp [T, h0, h1, h2]

/-- Bundled version of `exists_stdFrame_of_triangle` taking a single conjunction of the twelve
triangle incidence checks and also returning the projective coordinates of the three sides
`l_ab`, `l_ac`, `l_bc`. -/
theorem exists_stdFrame_of_triangle_sides {n : ℕ} {inc : Fin n → Fin n → Bool}
    (hr : HasRealGeom n inc) (a b c d l_ab l_ac l_bc : Fin n)
    (h : inc a l_ab = true ∧ inc b l_ab = true ∧ inc c l_ab = false ∧ inc d l_ab = false ∧
         inc a l_ac = true ∧ inc c l_ac = true ∧ inc b l_ac = false ∧ inc d l_ac = false ∧
         inc b l_bc = true ∧ inc c l_bc = true ∧ inc a l_bc = false ∧ inc d l_bc = false) :
    ∃ (v u : Fin n → Fin 3 → ℝ),
      (∀ p, v p ≠ 0) ∧ (∀ l, u l ≠ 0) ∧
      (∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (u l₁) (u l₂) ≠ 0) ∧
      (∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true) ∧
      PropEq (v a) ![1, 0, 0] ∧ PropEq (v b) ![0, 1, 0] ∧
      PropEq (v c) ![0, 0, 1] ∧ PropEq (v d) ![1, 1, 1] ∧
      PropEq (u l_ab) ![0, 0, 1] ∧ PropEq (u l_ac) ![0, 1, 0] ∧
      PropEq (u l_bc) ![1, 0, 0] := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨v, u, hv, hu, hcrv, hcru, hinc, ha, hb, hc, hd⟩ :=
    exists_stdFrame_of_triangle hr a b c d l_ab l_ac l_bc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hab : a ≠ b := fun he ↦ by subst he; simp [h5] at h7
  have hac : a ≠ c := fun he ↦ by subst he; simp [h1] at h3
  have hbc : b ≠ c := fun he ↦ by subst he; simp [h2] at h3
  refine ⟨v, u, hv, hu, hcrv, hcru, hinc, ha, hb, hc, hd, ?_, ?_, ?_⟩
  · exact ha.line_join_eq hb (hu l_ab) (hcrv a b hab) ((hinc a l_ab).mpr h1) ((hinc b l_ab).mpr h2)
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  · exact hc.line_join_eq ha (hu l_ac) (hcrv c a hac.symm) ((hinc c l_ac).mpr h6)
      ((hinc a l_ac).mpr h5) (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  · exact hb.line_join_eq hc (hu l_bc) (hcrv b c hbc) ((hinc b l_bc).mpr h9)
      ((hinc c l_bc).mpr h10) (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)

/-- Parametrize a third point `p` on the line `l` joining `![1, 0, 0]` and `![0, 1, 0]` as
`![1, t, 0]` with `t ≠ 0`. -/
theorem exists_param_on_line_xy {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ}
    (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {a b p l : Fin n} (ha : PropEq (v a) ![1, 0, 0]) (hb : PropEq (v b) ![0, 1, 0])
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (h1 : inc a l = true) (h2 : inc b l = true) (h3 : inc p l = true) :
    ∃ t : ℝ, PropEq (v p) ![1, t, 0] ∧ t ≠ 0 := by
  obtain ⟨t, hraw⟩ := PropEq.param_on_line (hu l)
    (ha.dot_eq_zero (PropEq.refl _) ((hinc a l).mpr h1))
    (hb.dot_eq_zero (PropEq.refl _) ((hinc b l).mpr h2))
    (ha.cross_ne_zero hb (hcrv a b hab))
    ((hinc p l).mpr h3)
    ((PropEq.refl _).cross_ne_zero hb (hcrv p b hpb))
  refine ⟨t, hraw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring), ?_⟩
  intro h; subst h
  exact hraw.cross_ne_zero ha (hcrv p a hpa) (by funext i; fin_cases i <;> simp)

/-- Given `v d ∼ ![1, 1, 1]`, `v c ∼ ![0, 0, 1]`, and `u l0 ∼ ![0, 0, 1]`, deduce the diagonal
line `u ld ∼ ![1, -1, 0]` joining `d` and `c` and its intersection `v pm ∼ ![1, 1, 0]` with `l0`. -/
theorem diag_join_and_meet {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ}
    (hv : ∀ p, v p ≠ 0) (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hcru : ∀ l₁ l₂, l₁ ≠ l₂ → crossProduct (u l₁) (u l₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {d c pm l0 ld : Fin n}
    (hd : PropEq (v d) ![1, 1, 1]) (hc : PropEq (v c) ![0, 0, 1])
    (hl0 : PropEq (u l0) ![0, 0, 1])
    (hdc : d ≠ c) (hl0d : l0 ≠ ld)
    (h1 : inc d ld = true) (h2 : inc c ld = true)
    (h3 : inc pm l0 = true) (h4 : inc pm ld = true) :
    PropEq (u ld) ![1, -1, 0] ∧ PropEq (v pm) ![1, 1, 0] := by
  have hld : PropEq (u ld) ![1, -1, 0] :=
    hd.line_join_eq hc (hu ld) (hcrv d c hdc) ((hinc d ld).mpr h1) ((hinc c ld).mpr h2)
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  have hpm : PropEq (v pm) ![1, 1, 0] :=
    hl0.point_meet_eq hld (hv pm) (hcru l0 ld hl0d) ((hinc pm l0).mpr h3) ((hinc pm ld).mpr h4)
      (c := (1 : ℝ)) (by norm_num)
      (by funext i; fin_cases i <;> simp only [cross_apply] <;> dsimp <;> ring)
  exact ⟨hld, hpm⟩

/-- Parametrize a third point `p` on the line `l` joining `![0, 0, 1]` and `![1, 0, 0]` as
`![t, 0, 1]` with `t ≠ 0`. -/
theorem exists_param_on_line_zx {n : ℕ} {inc : Fin n → Fin n → Bool}
    {v u : Fin n → Fin 3 → ℝ}
    (hu : ∀ l, u l ≠ 0)
    (hcrv : ∀ p₁ p₂, p₁ ≠ p₂ → crossProduct (v p₁) (v p₂) ≠ 0)
    (hinc : ∀ p l, v p ⬝ᵥ u l = 0 ↔ inc p l = true)
    {c a p l : Fin n} (hc : PropEq (v c) ![0, 0, 1]) (ha : PropEq (v a) ![1, 0, 0])
    (hca : c ≠ a) (hpc : p ≠ c) (hpa : p ≠ a)
    (h1 : inc c l = true) (h2 : inc a l = true) (h3 : inc p l = true) :
    ∃ t : ℝ, PropEq (v p) ![t, 0, 1] ∧ t ≠ 0 := by
  obtain ⟨t, hraw⟩ := PropEq.param_on_line (hu l)
    (hc.dot_eq_zero (PropEq.refl _) ((hinc c l).mpr h1))
    (ha.dot_eq_zero (PropEq.refl _) ((hinc a l).mpr h2))
    (hc.cross_ne_zero ha (hcrv c a hca))
    ((hinc p l).mpr h3)
    ((PropEq.refl _).cross_ne_zero ha (hcrv p a hpa))
  refine ⟨t, hraw.rescale one_ne_zero (by funext i; fin_cases i <;> dsimp <;> ring), ?_⟩
  intro h; subst h
  exact hraw.cross_ne_zero hc (hcrv p c hpc) (by funext i; fin_cases i <;> simp)

end ProjFrame

end PaperLib.PointConfiguration
