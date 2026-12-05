module

public import PaperLib.Algebra.VectorLattice.Truncation
public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice

/-!
# Alexandroff Unitization of Truncated Vector Lattices

Construction and fundamental structure of the Alexandroff unitization $E \oplus \mathbb{R}$
(`PaperLib.VectorLattice.AlexandroffUnitization t`) of a truncated real vector lattice `(E, t)` in
`PaperLib.Algebra.VectorLattice.Unitization`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), following Boulabiar–Chiheb, Ball, and Schaefer:

1. **Carrier, vector space, and order cone**: `PaperLib.VectorLattice.AlexandroffUnitization t`
   with underlying pair `(fst : E, snd : ℝ)`, real vector space structure, and positive cone
   `IsNonneg` given by $(x, \lambda) \ge 0$ iff ($\lambda = 0$ and $0 \le x$) or
   ($\lambda > 0$ and $\lambda^{-1} x^- \in \bar{E}$).
2. **Lattice operations and Riesz formulas**: explicit positive part formula `rawPosPart`, full
   `Lattice`, `IsOrderedAddMonoid`, and `PosSMulMono ℝ` instances on `AlexandroffUnitization t`,
   the modulus formula `abs_of_snd_ne_zero`, and the second-coordinate Riesz projection `sndHom`.
3. **Canonical embedding and unit**: `inl : E →ₗ[ℝ] AlexandroffUnitization t`, `unit`, the unit
   truncation `unitTruncation`, and the isomorphisms `linearEquivProd` and `isoProdOfIsUnital`
   with `E × ℝ` in the unital case.
4. **Structure theorem**: fixed-point characterization `|inl x| ≤ unit`, maximal-ideal property of
   `rangeInl t`, disjoint complement `(rangeInl t)^d` in both the non-unital and unital cases,
   order density characterization, and projection-band property in the unital case.
5. **Non-vacuity witnesses**: unitizations on `(ℝ, Truncation.unitalReal)` and
   `(ℝ, Truncation.identity ℝ)`.

## Main definitions

- `PaperLib.VectorLattice.AlexandroffUnitization`: carrier $E \oplus \mathbb{R}$ of the Alexandroff
  unitization of `(E, t)`.
- `PaperLib.VectorLattice.AlexandroffUnitization.IsNonneg`: positive-cone predicate on
  `AlexandroffUnitization t`.
- `PaperLib.VectorLattice.AlexandroffUnitization.rawPosPart`: explicit positive-part formula.
- `PaperLib.VectorLattice.AlexandroffUnitization.unit`: distinguished unit `⟨0, 1⟩`.
- `PaperLib.VectorLattice.AlexandroffUnitization.sndHom`: second-coordinate projection to `ℝ`.
- `PaperLib.VectorLattice.AlexandroffUnitization.inl`,
  `PaperLib.VectorLattice.AlexandroffUnitization.rangeInl`: canonical embedding $E \hookrightarrow
  E \oplus \mathbb{R}$ and its range submodule.
- `PaperLib.VectorLattice.AlexandroffUnitization.unitTruncation`: canonical unital truncation
  `p ↦ p ⊓ unit t`.
- `PaperLib.VectorLattice.AlexandroffUnitization.linearEquivProd`,
  `PaperLib.VectorLattice.AlexandroffUnitization.isoProdOfIsUnital`: linear and order isomorphisms
  with `E × ℝ` in the unital case.

## Main results

- `PaperLib.VectorLattice.AlexandroffUnitization.nonneg_iff`,
  `PaperLib.VectorLattice.AlexandroffUnitization.le_iff`: order characterizations.
- `PaperLib.VectorLattice.AlexandroffUnitization.posPart_eq_rawPosPart`,
  `PaperLib.VectorLattice.AlexandroffUnitization.abs_of_snd_zero`,
  `PaperLib.VectorLattice.AlexandroffUnitization.abs_of_snd_ne_zero`: positive-part and modulus
  formulas.
- `PaperLib.VectorLattice.AlexandroffUnitization.mem_fixedPoints_iff_abs_inl_le_unit`,
  `PaperLib.VectorLattice.AlexandroffUnitization.isOrderIdeal_rangeInl`,
  `PaperLib.VectorLattice.AlexandroffUnitization.isMaximalIdeal_rangeInl`,
  `PaperLib.VectorLattice.AlexandroffUnitization.disjointComplementSubmodule_rangeInl_eq_bot`,
  `PaperLib.VectorLattice.AlexandroffUnitization.disjointComplementSubmodule_rangeInl_eq_span`,
  `PaperLib.VectorLattice.AlexandroffUnitization.isOrderDense_rangeInl_iff_not_isUnital`,
  `PaperLib.VectorLattice.AlexandroffUnitization.isProjectionBand_rangeInl_of_isUnital`:
  structure theorem for `rangeInl t` inside `AlexandroffUnitization t`.
- `PaperLib.VectorLattice.AlexandroffUnitization.exists_mem_disjointComplement_unitization_real`,
  `PaperLib.VectorLattice.AlexandroffUnitization.isOrderDense_rangeInl_identity_real`:
  non-vacuity and separation witnesses.

## References

- K. Boulabiar and H. Chiheb, *Alexandroff unitization of a truncated vector lattice*,
  Algebra Universalis **79** (2018), Art. 56 (`doi:10.1007/s00012-018-0532-x`).
- R. N. Ball, *Truncated abelian lattice-ordered groups I: The pointed (Yosida) representation*,
  Topology and its Applications (2013) (`doi:10.1016/j.topol.2013.11.007`).
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Grundlehren der mathematischen
  Wissenschaften, Vol. 215, Springer-Verlag, Berlin, 1974 (`doi:10.1007/978-3-642-65970-6`).

## Tags

vector lattice, Riesz space, truncation, Alexandroff unitization, maximal order ideal,
projection band, order-dense sublattice
-/

public section

namespace PaperLib.VectorLattice

open _root_.VectorLattice

/-! ### Carrier and Vector Space Structure -/

/-- The Alexandroff unitization $E \oplus \mathbb{R}$ of a truncated real vector lattice `(E, t)`.
Elements are pairs `(fst, snd) : E × ℝ`, equipped with the Boulabiar–Chiheb positive cone and
lattice structure determined by `t`. -/
@[ext]
structure AlexandroffUnitization {E : Type*} [AddCommGroup E] [Lattice E]
    (t : Truncation E) where
  /-- Component in the underlying vector lattice `E`. -/
  fst : E
  /-- Scalar component in `ℝ`. -/
  snd : ℝ

namespace AlexandroffUnitization

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Lattice E] {t : Truncation E}

instance instAddCommGroup : AddCommGroup (AlexandroffUnitization t) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul k p := ⟨k • p.fst, k • p.snd⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change ((n : ℤ) + 1) • a.fst = (n : ℤ) • a.fst + a.fst
      rw [add_zsmul, one_zsmul]
    · change ((n : ℤ) + 1) • a.snd = (n : ℤ) • a.snd + a.snd
      rw [add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.fst = -(((n.succ : ℕ) : ℤ) • a.fst)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
    · change Int.negSucc n • a.snd = -(((n.succ : ℕ) : ℤ) • a.snd)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

@[simp] lemma zero_fst : (0 : AlexandroffUnitization t).fst = 0 := rfl

@[simp] lemma zero_snd : (0 : AlexandroffUnitization t).snd = 0 := rfl

@[simp] lemma add_fst (p q : AlexandroffUnitization t) : (p + q).fst = p.fst + q.fst := rfl

@[simp] lemma add_snd (p q : AlexandroffUnitization t) : (p + q).snd = p.snd + q.snd := rfl

@[simp] lemma neg_fst (p : AlexandroffUnitization t) : (-p).fst = -p.fst := rfl

@[simp] lemma neg_snd (p : AlexandroffUnitization t) : (-p).snd = -p.snd := rfl

@[simp] lemma sub_fst (p q : AlexandroffUnitization t) : (p - q).fst = p.fst - q.fst := rfl

@[simp] lemma sub_snd (p q : AlexandroffUnitization t) : (p - q).snd = p.snd - q.snd := rfl

@[simp] lemma nsmul_fst (n : ℕ) (p : AlexandroffUnitization t) : (n • p).fst = n • p.fst := rfl

@[simp] lemma nsmul_snd (n : ℕ) (p : AlexandroffUnitization t) : (n • p).snd = n • p.snd := rfl

@[simp] lemma zsmul_fst (k : ℤ) (p : AlexandroffUnitization t) : (k • p).fst = k • p.fst := rfl

@[simp] lemma zsmul_snd (k : ℤ) (p : AlexandroffUnitization t) : (k • p).snd = k • p.snd := rfl

instance instModule [Module ℝ E] : Module ℝ (AlexandroffUnitization t) where
  smul r p := ⟨r • p.fst, r • p.snd⟩
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul r s a := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r a b := by ext <;> exact smul_add _ _ _
  add_smul r s a := by ext <;> exact add_smul _ _ _
  zero_smul a := by ext <;> exact zero_smul ℝ _

@[simp] lemma smul_fst [Module ℝ E] (r : ℝ) (p : AlexandroffUnitization t) :
    (r • p).fst = r • p.fst := rfl

@[simp] lemma smul_snd [Module ℝ E] (r : ℝ) (p : AlexandroffUnitization t) :
    (r • p).snd = r • p.snd := rfl

end VectorSpace

/-! ### Positive Cone, Lattice Structure, and Order Instances -/

section OrderAndLattice

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] {t : Truncation E}

/-- Positive-cone predicate on `AlexandroffUnitization t`: `(x, λ) ≥ 0` iff either `λ = 0` and
`0 ≤ x`, or `λ > 0` and `λ⁻¹ • x⁻ ∈ t.fixedPoints`. -/
@[expose] def IsNonneg (p : AlexandroffUnitization t) : Prop :=
  (p.snd = 0 ∧ 0 ≤ p.fst) ∨ (0 < p.snd ∧ (p.snd⁻¹ • p.fst⁻) ∈ t.fixedPoints)

lemma isNonneg_def (p : AlexandroffUnitization t) :
    IsNonneg p =
      ((p.snd = 0 ∧ 0 ≤ p.fst) ∨ (0 < p.snd ∧ (p.snd⁻¹ • p.fst⁻) ∈ t.fixedPoints)) := rfl

@[simp, grind =]
lemma isNonneg_iff {p : AlexandroffUnitization t} :
    IsNonneg p ↔
      (p.snd = 0 ∧ 0 ≤ p.fst) ∨ (0 < p.snd ∧ (p.snd⁻¹ • p.fst⁻) ∈ t.fixedPoints) := Iff.rfl

/-- Explicit positive part formula on `AlexandroffUnitization t`, matching `(x, λ)⁺`. -/
noncomputable def rawPosPart (p : AlexandroffUnitization t) : AlexandroffUnitization t := by
  classical
  exact if 0 < p.snd then
    ⟨p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻), p.snd⟩
  else if p.snd = 0 then
    ⟨p.fst⁺, 0⟩
  else
    ⟨p.fst⁺ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺), 0⟩

lemma rawPosPart_of_snd_pos {p : AlexandroffUnitization t} (hp : 0 < p.snd) :
    rawPosPart p = ⟨p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻), p.snd⟩ := by
  classical simp [rawPosPart, hp]

lemma rawPosPart_of_snd_zero {p : AlexandroffUnitization t} (hp : p.snd = 0) :
    rawPosPart p = ⟨p.fst⁺, 0⟩ := by
  classical simp [rawPosPart, hp]

lemma rawPosPart_of_snd_neg {p : AlexandroffUnitization t} (hp : p.snd < 0) :
    rawPosPart p = ⟨p.fst⁺ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺), 0⟩ := by
  classical simp [rawPosPart, not_lt.mpr hp.le, hp.ne]

section ConeAndPosPart

private lemma isNonneg_zero : IsNonneg (0 : AlexandroffUnitization t) :=
  Or.inl ⟨rfl, le_rfl⟩

section PosSMulOnly
variable [PosSMulMono ℝ E]

private lemma isNonneg_smul {r : ℝ} {p : AlexandroffUnitization t} (hr : 0 ≤ r)
    (hp : IsNonneg p) : IsNonneg (r • p) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [zero_smul]
    exact isNonneg_zero
  · rcases hp with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · exact Or.inl ⟨by simp [hp0], smul_nonneg hrpos.le hp1⟩
    · refine Or.inr ⟨mul_pos hrpos hp0, ?_⟩
      change ((r * p.snd)⁻¹ • (r • p.fst)⁻) ∈ t.fixedPoints
      rw [negPart_smul_of_nonneg hrpos.le, smul_smul]
      have hcoef : (r * p.snd)⁻¹ * r = p.snd⁻¹ := by field_simp
      rwa [hcoef]

end PosSMulOnly

section OrderedAddOnly
variable [IsOrderedAddMonoid E]

private lemma eq_zero_of_isNonneg_of_neg {p : AlexandroffUnitization t} (hp : IsNonneg p)
    (hnp : IsNonneg (-p)) : p = 0 := by
  rcases hp with ⟨hp0, hp1⟩ | ⟨hp0, _⟩
  · rcases hnp with ⟨_, hnp1⟩ | ⟨hnp0, _⟩
    · exact AlexandroffUnitization.ext (le_antisymm (neg_nonneg.mp hnp1) hp1) hp0
    · simp [hp0] at hnp0
  · rcases hnp with ⟨hnp0, _⟩ | ⟨hnp0, _⟩
    · simp only [neg_snd, neg_eq_zero] at hnp0
      exact (hp0.ne' hnp0).elim
    · simp only [neg_snd, neg_pos] at hnp0
      exact (hp0.asymm hnp0).elim

end OrderedAddOnly

variable [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

private lemma isNonneg_add {p q : AlexandroffUnitization t} (hp : IsNonneg p) (hq : IsNonneg q) :
    IsNonneg (p + q) := by
  rcases hp with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩ <;> rcases hq with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
  · exact Or.inl ⟨by simp [hp0, hq0], add_nonneg hp1 hq1⟩
  · refine Or.inr ⟨by simp [hp0, hq0], ?_⟩
    have hle : (p + q).fst⁻ ≤ q.fst⁻ := by
      have hneg : -(p.fst + q.fst) ≤ -q.fst := by
        simpa [add_comm] using neg_le_neg (le_add_of_nonneg_left (a := q.fst) hp1)
      exact sup_le_sup_right hneg 0
    have hmem : q.snd⁻¹ • (p + q).fst⁻ ∈ t.fixedPoints :=
      t.mem_fixedPoints_of_le (smul_nonneg (inv_nonneg.mpr hq0.le) (negPart_nonneg _))
        (smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hq0.le)) hq1
    simpa [hp0] using hmem
  · refine Or.inr ⟨by simp [hp0, hq0], ?_⟩
    have hle : (p + q).fst⁻ ≤ p.fst⁻ := by
      have hneg : -(p.fst + q.fst) ≤ -p.fst := neg_le_neg (le_add_of_nonneg_right hq1)
      exact sup_le_sup_right hneg 0
    have hmem : p.snd⁻¹ • (p + q).fst⁻ ∈ t.fixedPoints :=
      t.mem_fixedPoints_of_le (smul_nonneg (inv_nonneg.mpr hp0.le) (negPart_nonneg _))
        (smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hp0.le)) hp1
    simpa [hq0] using hmem
  · have hsum_pos : 0 < p.snd + q.snd := add_pos hp0 hq0
    refine Or.inr ⟨hsum_pos, ?_⟩
    have hneg_le : (p.fst + q.fst)⁻ ≤ p.fst⁻ + q.fst⁻ := by
      rw [negPart_def, neg_add, ← posPart_def]
      exact posPart_add_le (-p.fst) (-q.fst)
    have hconv : (p.snd + q.snd)⁻¹ • (p.fst + q.fst)⁻ ≤
        (p.snd / (p.snd + q.snd)) • (p.snd⁻¹ • p.fst⁻) +
          (q.snd / (p.snd + q.snd)) • (q.snd⁻¹ • q.fst⁻) := by
      have h1 : (p.snd / (p.snd + q.snd)) • (p.snd⁻¹ • p.fst⁻) = (p.snd + q.snd)⁻¹ • p.fst⁻ := by
        rw [smul_smul]; congr 1; field_simp
      have h2 : (q.snd / (p.snd + q.snd)) • (q.snd⁻¹ • q.fst⁻) = (p.snd + q.snd)⁻¹ • q.fst⁻ := by
        rw [smul_smul]; congr 1; field_simp
      rw [h1, h2, ← smul_add]
      exact smul_le_smul_of_nonneg_left hneg_le (inv_nonneg.mpr hsum_pos.le)
    have hfixed : (p.snd / (p.snd + q.snd)) • (p.snd⁻¹ • p.fst⁻) +
        (q.snd / (p.snd + q.snd)) • (q.snd⁻¹ • q.fst⁻) ∈ t.fixedPoints :=
      t.convex_mem_fixedPoints hp1 hq1 (div_nonneg hp0.le hsum_pos.le)
        (div_nonneg hq0.le hsum_pos.le) (by field_simp)
    exact t.mem_fixedPoints_of_le (smul_nonneg (inv_nonneg.mpr hsum_pos.le) (negPart_nonneg _))
      hconv hfixed

private lemma isNonneg_rawPosPart (p : AlexandroffUnitization t) : IsNonneg (rawPosPart p) := by
  rcases lt_trichotomy p.snd 0 with hneg | hzero | hpos
  · rw [rawPosPart_of_snd_neg hneg, isNonneg_iff]
    refine Or.inl ⟨rfl, sub_nonneg.mpr ?_⟩
    have hμ : 0 < -p.snd := neg_pos.mpr hneg
    have hle := smul_le_smul_of_nonneg_left
      (t.apply_le (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg p.fst))) hμ.le
    rwa [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul] at hle
  · rw [rawPosPart_of_snd_zero hzero, isNonneg_iff]
    exact Or.inl ⟨rfl, posPart_nonneg p.fst⟩
  · rw [rawPosPart_of_snd_pos hpos, isNonneg_iff]
    refine Or.inr ⟨hpos, ?_⟩
    let z : E := t (p.snd⁻¹ • p.fst⁻)
    have hz_le : p.snd • z ≤ p.fst⁻ := by
      have hle := smul_le_smul_of_nonneg_left
        (t.apply_le (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg p.fst))) hpos.le
      rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hle
    have hdisj : Disjoint p.fst⁺ (p.snd • z) :=
      disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (smul_nonneg hpos.le (t.nonneg _)), abs_of_nonneg (negPart_nonneg _)]
            exact hz_le)
        (disjoint_posPart_negPart p.fst)
    have hneg_eq : (p.fst⁺ - p.snd • z)⁻ = p.snd • z :=
      (eq_negPart_of_inf_eq_zero_of_eq_sub
        ((disjoint_iff_of_nonneg (posPart_nonneg p.fst)
          (smul_nonneg hpos.le (t.nonneg _))).mp hdisj) rfl).symm
    change (p.snd⁻¹ • (p.fst⁺ - p.snd • z)⁻) ∈ t.fixedPoints
    rw [hneg_eq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    exact t.apply_mem_fixedPoints (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg p.fst))

private lemma isNonneg_rawPosPart_sub (p : AlexandroffUnitization t) :
    IsNonneg (rawPosPart p - p) := by
  rcases lt_trichotomy p.snd 0 with hneg | hzero | hpos
  · rw [rawPosPart_of_snd_neg hneg, isNonneg_iff]
    refine Or.inr ⟨by simp [hneg], ?_⟩
    have hμ : 0 < -p.snd := neg_pos.mpr hneg
    let z : E := t ((-p.snd)⁻¹ • p.fst⁺)
    have hz_le : (-p.snd) • z ≤ p.fst⁺ := by
      have hle := smul_le_smul_of_nonneg_left
        (t.apply_le (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg p.fst))) hμ.le
      rwa [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul] at hle
    have hdisj : Disjoint p.fst⁻ ((-p.snd) • z) :=
      disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (smul_nonneg hμ.le (t.nonneg _)), abs_of_nonneg (posPart_nonneg _)]
            exact hz_le)
        (disjoint_posPart_negPart p.fst).symm
    have hdiff : (p.fst⁺ - (-p.snd) • z) - p.fst = p.fst⁻ - (-p.snd) • z := by
      calc (p.fst⁺ - (-p.snd) • z) - p.fst
          = (p.fst⁺ - (-p.snd) • z) - (p.fst⁺ - p.fst⁻) := by rw [posPart_sub_negPart]
        _ = p.fst⁻ - (-p.snd) • z := by abel
    have hneg_eq : ((p.fst⁺ - (-p.snd) • z) - p.fst)⁻ = (-p.snd) • z := by
      rw [hdiff]
      exact (eq_negPart_of_inf_eq_zero_of_eq_sub
        ((disjoint_iff_of_nonneg (negPart_nonneg p.fst)
          (smul_nonneg hμ.le (t.nonneg _))).mp hdisj) rfl).symm
    change ((0 - p.snd)⁻¹ • ((p.fst⁺ - (-p.snd) • z) - p.fst)⁻) ∈ t.fixedPoints
    rw [zero_sub, hneg_eq, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    exact t.apply_mem_fixedPoints (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg p.fst))
  · rw [rawPosPart_of_snd_zero hzero, isNonneg_iff]
    exact Or.inl ⟨by simp [hzero], sub_nonneg.mpr (le_posPart p.fst)⟩
  · rw [rawPosPart_of_snd_pos hpos, isNonneg_iff]
    refine Or.inl ⟨sub_self p.snd, sub_nonneg.mpr ?_⟩
    change p.fst ≤ p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻)
    have hle : p.snd • t (p.snd⁻¹ • p.fst⁻) ≤ p.fst⁻ := by
      have h := smul_le_smul_of_nonneg_left
        (t.apply_le (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg p.fst))) hpos.le
      rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h
    calc p.fst = p.fst⁺ - p.fst⁻ := (posPart_sub_negPart p.fst).symm
      _ ≤ p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻) := sub_le_sub_left hle p.fst⁺

private lemma isNonneg_sub_rawPosPart_of_snd_neg {p w : AlexandroffUnitization t}
    (hneg : p.snd < 0) (hw0 : IsNonneg w) (hpw : IsNonneg (w - p)) :
    IsNonneg (w - rawPosPart p) := by
  rw [isNonneg_iff] at hw0 hpw
  rw [rawPosPart_of_snd_neg hneg, isNonneg_iff]
  have hμ : 0 < -p.snd := neg_pos.mpr hneg
  let z : E := t ((-p.snd)⁻¹ • p.fst⁺)
  rcases hw0 with ⟨hw0s, hw0f⟩ | ⟨hw0s, hw0f⟩
  · refine Or.inl ⟨by simp [hw0s], sub_nonneg.mpr ?_⟩
    change p.fst⁺ - (-p.snd) • z ≤ w.fst
    rcases hpw with ⟨hws, _⟩ | ⟨_, hwf⟩
    · exfalso
      have h' : w.snd = p.snd := eq_of_sub_eq_zero hws
      linarith
    · have hmem : (-p.snd)⁻¹ • (p.fst - w.fst)⁺ ∈ t.fixedPoints := by
        rw [sub_snd, sub_fst, hw0s, zero_sub, negPart_def, neg_sub, ← posPart_def] at hwf
        exact hwf
      have hle1 : p.fst⁺ - w.fst ≤ (p.fst - w.fst)⁺ := by
        have h1 : p.fst⁺ - w.fst = (p.fst - w.fst) ⊔ (-w.fst) := by
          rw [posPart_def, sup_sub, zero_sub]
        exact h1 ▸ sup_le (le_posPart _) ((neg_nonpos.mpr hw0f).trans (posPart_nonneg _))
      have hle2 : p.fst⁺ - w.fst ≤ p.fst⁺ := sub_le_self _ hw0f
      have hinf : (-p.snd)⁻¹ • (p.fst⁺ - w.fst) ≤
          ((-p.snd)⁻¹ • p.fst⁺) ⊓ ((-p.snd)⁻¹ • (p.fst - w.fst)⁺) :=
        le_inf (smul_le_smul_of_nonneg_left hle2 (inv_nonneg.mpr hμ.le))
          (smul_le_smul_of_nonneg_left hle1 (inv_nonneg.mpr hμ.le))
      have htau : ((-p.snd)⁻¹ • p.fst⁺) ⊓ ((-p.snd)⁻¹ • (p.fst - w.fst)⁺) ≤ z := by
        have hfix : t ((-p.snd)⁻¹ • (p.fst - w.fst)⁺) = (-p.snd)⁻¹ • (p.fst - w.fst)⁺ :=
          (t.mem_fixedPoints_iff_of_nonneg (smul_nonneg (inv_nonneg.mpr hμ.le)
            (posPart_nonneg _))).mp hmem
        have h1 := t.inf_apply_le (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg p.fst))
          (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg (p.fst - w.fst)))
        rwa [hfix] at h1
      have hres := smul_le_smul_of_nonneg_left (hinf.trans htau) hμ.le
      rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul] at hres
      exact sub_le_comm.mp hres
  · refine Or.inr ⟨by simpa using hw0s, ?_⟩
    change ((w.snd - 0)⁻¹ • (w.fst - (p.fst⁺ - (-p.snd) • z))⁻) ∈ t.fixedPoints
    rw [sub_zero]
    have hδ : 0 < w.snd - p.snd := sub_pos.mpr (hneg.trans hw0s)
    rcases hpw with ⟨hws, _⟩ | ⟨_, hwf⟩
    · exact (hδ.ne' hws).elim
    · let a : E := w.snd⁻¹ • w.fst⁻
      let b : E := (w.snd - p.snd)⁻¹ • (p.fst - w.fst)⁺
      have ha : a ∈ t.fixedPoints := hw0f
      have hb : b ∈ t.fixedPoints := by
        rw [sub_snd, sub_fst, negPart_def, neg_sub, ← posPart_def] at hwf
        exact hwf
      let M : E := a ⊔ b
      have hM0 : 0 ≤ M := le_sup_of_le_left (smul_nonneg (inv_nonneg.mpr hw0s.le)
        (negPart_nonneg _))
      have hM_mem : M ∈ t.fixedPoints := t.sup_mem_fixedPoints
        (smul_nonneg (inv_nonneg.mpr hw0s.le) (negPart_nonneg _))
        (smul_nonneg (inv_nonneg.mpr hδ.le) (posPart_nonneg _)) ha hb
      have hM_fix : t M = M := (t.mem_fixedPoints_iff_of_nonneg hM0).mp hM_mem
      have haM : w.fst⁻ ≤ w.snd • M := by
        have ha_eq : w.fst⁻ = w.snd • a := by
          simp [a, smul_smul, mul_inv_cancel₀ hw0s.ne']
        rw [ha_eq]
        exact smul_le_smul_of_nonneg_left le_sup_left hw0s.le
      have hbM : (p.fst - w.fst)⁺ ≤ (w.snd - p.snd) • M := by
        have hb_eq : (p.fst - w.fst)⁺ = (w.snd - p.snd) • b := by
          simp [b, smul_smul, mul_inv_cancel₀ hδ.ne']
        rw [hb_eq]
        exact smul_le_smul_of_nonneg_left le_sup_right hδ.le
      have hle_sum : (p.fst - w.fst)⁺ ≤ p.fst⁺ + w.fst⁻ := by
        refine sup_le ?_ (add_nonneg (posPart_nonneg _) (negPart_nonneg _))
        calc p.fst - w.fst = p.fst + (-w.fst) := sub_eq_add_neg _ _
          _ ≤ p.fst⁺ + w.fst⁻ := add_le_add (le_posPart _) (le_posPart (-w.fst))
      have hsub1 : (p.fst - w.fst)⁺ - w.snd • M ≤ p.fst⁺ :=
        sub_le_iff_le_add.mpr (hle_sum.trans (add_le_add le_rfl haM))
      have hsub2 : (p.fst - w.fst)⁺ - w.snd • M ≤ (-p.snd) • M := by
        have hadd : (w.snd - p.snd) • M = w.snd • M + (-p.snd) • M := by
          rw [sub_eq_add_neg, add_smul]
        exact sub_le_iff_le_add'.mpr (hbM.trans_eq hadd)
      have hz_bound : (p.fst - w.fst)⁺ - w.snd • M ≤ (-p.snd) • z := by
        have hpos_le : ((-p.snd)⁻¹ • ((p.fst - w.fst)⁺ - w.snd • M))⁺ ≤ z := by
          have h1 : ((-p.snd)⁻¹ • ((p.fst - w.fst)⁺ - w.snd • M))⁺ ≤
              ((-p.snd)⁻¹ • p.fst⁺) ⊓ M := by
            refine sup_le (le_inf ?_ ?_) (le_inf (smul_nonneg (inv_nonneg.mpr hμ.le)
              (posPart_nonneg _)) hM0)
            · exact smul_le_smul_of_nonneg_left hsub1 (inv_nonneg.mpr hμ.le)
            · have h2 := smul_le_smul_of_nonneg_left hsub2 (inv_nonneg.mpr hμ.le)
              rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h2
          have h2 : ((-p.snd)⁻¹ • p.fst⁺) ⊓ M ≤ z := by
            have hinf := t.inf_apply_le
              (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg p.fst)) hM0
            rwa [hM_fix] at hinf
          exact h1.trans h2
        have h3 := smul_le_smul_of_nonneg_left ((le_posPart _).trans hpos_le) hμ.le
        rwa [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul] at h3
      have hbound_main : (w.fst - (p.fst⁺ - (-p.snd) • z))⁻ ≤ w.snd • M := by
        rw [negPart_def, neg_sub]
        have hdiff : p.fst⁺ - (-p.snd) • z - w.fst = (p.fst⁺ - w.fst) - (-p.snd) • z := by abel
        rw [hdiff]
        refine sup_le ?_ (smul_nonneg hw0s.le hM0)
        have h1 : p.fst⁺ - w.fst = (p.fst - w.fst) ⊔ (-w.fst) := by
          rw [posPart_def, sup_sub, zero_sub]
        have h2 : p.fst⁺ - w.fst ≤ (p.fst - w.fst)⁺ ⊔ w.fst⁻ :=
          h1 ▸ sup_le_sup (le_posPart _) (le_posPart (-w.fst))
        have h3 : (p.fst⁺ - w.fst) - (-p.snd) • z ≤
            ((p.fst - w.fst)⁺ - (-p.snd) • z) ⊔ (w.fst⁻ - (-p.snd) • z) := by
          rw [← sup_sub]
          exact sub_le_sub_right h2 _
        refine h3.trans (sup_le ?_ ?_)
        · exact sub_le_comm.mp hz_bound
        · exact (sub_le_self _ (smul_nonneg hμ.le (t.nonneg _))).trans haM
      have hfin := smul_le_smul_of_nonneg_left hbound_main (inv_nonneg.mpr hw0s.le)
      rw [smul_smul, inv_mul_cancel₀ hw0s.ne', one_smul] at hfin
      exact t.mem_fixedPoints_of_le (smul_nonneg (inv_nonneg.mpr hw0s.le) (negPart_nonneg _))
        hfin hM_mem

private lemma isNonneg_sub_rawPosPart_of_snd_zero {p w : AlexandroffUnitization t}
    (hzero : p.snd = 0) (hw0 : IsNonneg w) (hpw : IsNonneg (w - p)) :
    IsNonneg (w - rawPosPart p) := by
  rw [isNonneg_iff] at hw0 hpw
  rw [rawPosPart_of_snd_zero hzero, isNonneg_iff]
  rcases hw0 with ⟨hw0s, hw0f⟩ | ⟨hw0s, hw0f⟩
  · refine Or.inl ⟨by simp [hw0s], sub_nonneg.mpr ?_⟩
    rcases hpw with ⟨_, hwf⟩ | ⟨hws, _⟩
    · exact sup_le (sub_nonneg.mp hwf) hw0f
    · exfalso
      simp [hzero, hw0s] at hws
  · refine Or.inr ⟨by simpa using hw0s, ?_⟩
    rw [sub_snd, sub_fst, sub_zero]
    change (w.snd⁻¹ • (w.fst - p.fst⁺)⁻) ∈ t.fixedPoints
    rcases hpw with ⟨hws, _⟩ | ⟨_, hwf⟩
    · exfalso
      rw [sub_snd, hzero, sub_zero] at hws
      exact hw0s.ne' hws
    · have hwp : w.snd⁻¹ • (w.fst - p.fst)⁻ ∈ t.fixedPoints := by
        simpa [hzero] using hwf
      have hsup_zero : ∀ a b : E, (a ⊔ b) ⊔ 0 = (a ⊔ 0) ⊔ (b ⊔ 0) := fun a b ↦
        le_antisymm
          (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
            (le_sup_right.trans le_sup_left))
          (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
            (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
      have heq : (w.fst - p.fst⁺)⁻ = (w.fst - p.fst)⁻ ⊔ w.fst⁻ := by
        rw [negPart_def, negPart_def, negPart_def, neg_sub, neg_sub, posPart_def, sup_sub,
          zero_sub]
        exact hsup_zero (p.fst - w.fst) (-w.fst)
      rw [heq, smul_sup_of_nonneg (inv_nonneg.mpr hw0s.le)]
      exact t.sup_mem_fixedPoints
        (smul_nonneg (inv_nonneg.mpr hw0s.le) (negPart_nonneg _))
        (smul_nonneg (inv_nonneg.mpr hw0s.le) (negPart_nonneg _)) hwp hw0f

private lemma isNonneg_sub_rawPosPart_of_snd_pos {p w : AlexandroffUnitization t}
    (hpos : 0 < p.snd) (hw0 : IsNonneg w) (hpw : IsNonneg (w - p)) :
    IsNonneg (w - rawPosPart p) := by
  rw [isNonneg_iff] at hw0 hpw
  rw [rawPosPart_of_snd_pos hpos, isNonneg_iff]
  let z : E := t (p.snd⁻¹ • p.fst⁻)
  rcases hpw with ⟨hws, hwf⟩ | ⟨hws, hwf⟩
  · refine Or.inl ⟨by simp only [sub_snd] at hws ⊢; exact hws, sub_nonneg.mpr ?_⟩
    change p.fst⁺ - p.snd • z ≤ w.fst
    have hpw_snd : w.snd = p.snd := eq_of_sub_eq_zero (by simpa [sub_snd] using hws)
    have hwm : p.snd⁻¹ • w.fst⁻ ∈ t.fixedPoints := by
      rcases hw0 with ⟨h0, _⟩ | ⟨_, hf⟩
      · exact (hpos.ne' (hpw_snd ▸ h0)).elim
      · simpa [hpw_snd] using hf
    have hwf' : p.fst ≤ w.fst := sub_nonneg.mp hwf
    have hle1 : p.fst⁺ - w.fst ≤ w.fst⁻ := by
      have h1 : p.fst⁺ - w.fst = (p.fst - w.fst) ⊔ (-w.fst) := by
        rw [posPart_def, sup_sub, zero_sub]
      have h2 : p.fst - w.fst ≤ 0 := sub_nonpos.mpr hwf'
      exact h1 ▸ sup_le (h2.trans (negPart_nonneg _)) (le_posPart (-w.fst))
    have hle2 : p.fst⁺ - w.fst ≤ p.fst⁻ := by
      calc p.fst⁺ - w.fst ≤ p.fst⁺ - p.fst := sub_le_sub_left hwf' _
        _ = p.fst⁻ := by
            calc p.fst⁺ - p.fst = p.fst⁺ - (p.fst⁺ - p.fst⁻) := by rw [posPart_sub_negPart]
              _ = p.fst⁻ := by abel
    have hinf : p.snd⁻¹ • (p.fst⁺ - w.fst) ≤ (p.snd⁻¹ • p.fst⁻) ⊓ (p.snd⁻¹ • w.fst⁻) :=
      le_inf (smul_le_smul_of_nonneg_left hle2 (inv_nonneg.mpr hpos.le))
        (smul_le_smul_of_nonneg_left hle1 (inv_nonneg.mpr hpos.le))
    have htau : (p.snd⁻¹ • p.fst⁻) ⊓ (p.snd⁻¹ • w.fst⁻) ≤ z := by
      have hfix : t (p.snd⁻¹ • w.fst⁻) = p.snd⁻¹ • w.fst⁻ :=
        (t.mem_fixedPoints_iff_of_nonneg (smul_nonneg (inv_nonneg.mpr hpos.le)
          (negPart_nonneg _))).mp hwm
      have h1 := t.inf_apply_le (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg p.fst))
        (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg w.fst))
      rwa [hfix] at h1
    have hres := smul_le_smul_of_nonneg_left (hinf.trans htau) hpos.le
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hres
    exact sub_le_comm.mp hres
  · refine Or.inr ⟨hws, ?_⟩
    change ((w.snd - p.snd)⁻¹ • (w.fst - (p.fst⁺ - p.snd • z))⁻) ∈ t.fixedPoints
    have hwpos : 0 < w.snd := hpos.trans (sub_pos.mp hws)
    have hδ : 0 < w.snd - p.snd := hws
    have hwm : w.snd⁻¹ • w.fst⁻ ∈ t.fixedPoints := by
      rcases hw0 with ⟨h0, _⟩ | ⟨_, hf⟩
      · exact (hwpos.ne' h0).elim
      · exact hf
    let a : E := w.snd⁻¹ • w.fst⁻
    let b : E := (w.snd - p.snd)⁻¹ • (p.fst - w.fst)⁺
    have ha : a ∈ t.fixedPoints := hwm
    have hb : b ∈ t.fixedPoints := by
      rw [sub_snd, sub_fst, negPart_def, neg_sub, ← posPart_def] at hwf
      exact hwf
    let M : E := a ⊔ b
    have hM0 : 0 ≤ M := le_sup_of_le_left (smul_nonneg (inv_nonneg.mpr hwpos.le)
      (negPart_nonneg _))
    have hM_mem : M ∈ t.fixedPoints := t.sup_mem_fixedPoints
      (smul_nonneg (inv_nonneg.mpr hwpos.le) (negPart_nonneg _))
      (smul_nonneg (inv_nonneg.mpr hδ.le) (posPart_nonneg _)) ha hb
    have hM_fix : t M = M := (t.mem_fixedPoints_iff_of_nonneg hM0).mp hM_mem
    have haM : w.fst⁻ ≤ w.snd • M := by
      have ha_eq : w.fst⁻ = w.snd • a := by
        simp [a, smul_smul, mul_inv_cancel₀ hwpos.ne']
      rw [ha_eq]
      exact smul_le_smul_of_nonneg_left le_sup_left hwpos.le
    have hbM : (p.fst - w.fst)⁺ ≤ (w.snd - p.snd) • M := by
      have hb_eq : (p.fst - w.fst)⁺ = (w.snd - p.snd) • b := by
        simp [b, smul_smul, mul_inv_cancel₀ hδ.ne']
      rw [hb_eq]
      exact smul_le_smul_of_nonneg_left le_sup_right hδ.le
    have hsub1 : w.fst⁻ - (w.snd - p.snd) • M ≤ p.snd • M := by
      have hadd : w.snd • M = (w.snd - p.snd) • M + p.snd • M := by
        rw [← add_smul]; congr 1; ring
      exact sub_le_iff_le_add'.mpr (haM.trans_eq hadd)
    have hsub2 : w.fst⁻ - (w.snd - p.snd) • M ≤ p.fst⁻ := by
      have hle_sum : w.fst⁻ ≤ p.fst⁻ + (p.fst - w.fst)⁺ := by
        have h1 : -w.fst = -p.fst + (p.fst - w.fst) := by abel
        rw [negPart_def, h1, ← posPart_def]
        exact posPart_add_le (-p.fst) (p.fst - w.fst)
      exact sub_le_iff_le_add.mpr (hle_sum.trans (add_le_add le_rfl hbM))
    have hz_bound : w.fst⁻ - (w.snd - p.snd) • M ≤ p.snd • z := by
      have hpos_le : (p.snd⁻¹ • (w.fst⁻ - (w.snd - p.snd) • M))⁺ ≤ z := by
        have h1 : (p.snd⁻¹ • (w.fst⁻ - (w.snd - p.snd) • M))⁺ ≤ (p.snd⁻¹ • p.fst⁻) ⊓ M := by
          refine sup_le (le_inf ?_ ?_) (le_inf (smul_nonneg (inv_nonneg.mpr hpos.le)
            (negPart_nonneg _)) hM0)
          · exact smul_le_smul_of_nonneg_left hsub2 (inv_nonneg.mpr hpos.le)
          · have h2 := smul_le_smul_of_nonneg_left hsub1 (inv_nonneg.mpr hpos.le)
            rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2
        have h2 : (p.snd⁻¹ • p.fst⁻) ⊓ M ≤ z := by
          have hinf := t.inf_apply_le
            (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg p.fst)) hM0
          rwa [hM_fix] at hinf
        exact h1.trans h2
      have h3 := smul_le_smul_of_nonneg_left ((le_posPart _).trans hpos_le) hpos.le
      rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h3
    have hbound_main : (w.fst - (p.fst⁺ - p.snd • z))⁻ ≤ (w.snd - p.snd) • M := by
      rw [negPart_def, neg_sub]
      have hdiff : p.fst⁺ - p.snd • z - w.fst = (p.fst⁺ - w.fst) - p.snd • z := by abel
      rw [hdiff]
      refine sup_le ?_ (smul_nonneg hδ.le hM0)
      have h1 : p.fst⁺ - w.fst = (p.fst - w.fst) ⊔ (-w.fst) := by
        rw [posPart_def, sup_sub, zero_sub]
      have h2 : p.fst⁺ - w.fst ≤ (p.fst - w.fst)⁺ ⊔ w.fst⁻ :=
        h1 ▸ sup_le_sup (le_posPart _) (le_posPart (-w.fst))
      have h3 : (p.fst⁺ - w.fst) - p.snd • z ≤
          ((p.fst - w.fst)⁺ - p.snd • z) ⊔ (w.fst⁻ - p.snd • z) := by
        rw [← sup_sub]
        exact sub_le_sub_right h2 _
      refine h3.trans (sup_le ?_ ?_)
      · exact (sub_le_self _ (smul_nonneg hpos.le (t.nonneg _))).trans hbM
      · exact sub_le_comm.mp hz_bound
    have hfin := smul_le_smul_of_nonneg_left hbound_main (inv_nonneg.mpr hδ.le)
    rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at hfin
    exact t.mem_fixedPoints_of_le (smul_nonneg (inv_nonneg.mpr hδ.le) (negPart_nonneg _))
      hfin hM_mem

private lemma isNonneg_sub_rawPosPart {p w : AlexandroffUnitization t} (hw0 : IsNonneg w)
    (hpw : IsNonneg (w - p)) : IsNonneg (w - rawPosPart p) := by
  rcases lt_trichotomy p.snd 0 with hneg | hzero | hpos
  · exact isNonneg_sub_rawPosPart_of_snd_neg hneg hw0 hpw
  · exact isNonneg_sub_rawPosPart_of_snd_zero hzero hw0 hpw
  · exact isNonneg_sub_rawPosPart_of_snd_pos hpos hw0 hpw

noncomputable instance instLattice : Lattice (AlexandroffUnitization t) where
  le p q := IsNonneg (q - p)
  le_refl p := by
    rw [sub_self]
    exact isNonneg_zero
  le_trans p q r hpq hqr := by
    have h : r - p = (r - q) + (q - p) := by abel
    change IsNonneg (r - p)
    rw [h]
    exact isNonneg_add hqr hpq
  le_antisymm p q hpq hqp := by
    have hneg : p - q = -(q - p) := by abel
    have hqp' : IsNonneg (-(q - p)) := hneg ▸ hqp
    exact (sub_eq_zero.mp (eq_zero_of_isNonneg_of_neg hpq hqp')).symm
  sup p q := q + rawPosPart (p - q)
  inf p q := p - rawPosPart (p - q)
  le_sup_left p q := by
    rw [show (q + rawPosPart (p - q)) - p = rawPosPart (p - q) - (p - q) by abel]
    exact isNonneg_rawPosPart_sub (p - q)
  le_sup_right p q := by
    rw [add_sub_cancel_left]
    exact isNonneg_rawPosPart (p - q)
  sup_le p q w hpw hqw := by
    rw [show w - (q + rawPosPart (p - q)) = (w - q) - rawPosPart (p - q) by abel]
    have hwpq : IsNonneg ((w - q) - (p - q)) := by
      rw [sub_sub_sub_cancel_right]
      exact hpw
    exact isNonneg_sub_rawPosPart hqw hwpq
  inf_le_left p q := by
    rw [sub_sub_cancel]
    exact isNonneg_rawPosPart (p - q)
  inf_le_right p q := by
    rw [show q - (p - rawPosPart (p - q)) = rawPosPart (p - q) - (p - q) by abel]
    exact isNonneg_rawPosPart_sub (p - q)
  le_inf w p q hwp hwq := by
    rw [show (p - rawPosPart (p - q)) - w = (p - w) - rawPosPart (p - q) by abel]
    have hwpq : IsNonneg ((p - w) - (p - q)) := by
      rw [show (p - w) - (p - q) = q - w by abel]
      exact hwq
    exact isNonneg_sub_rawPosPart hwp hwpq

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (AlexandroffUnitization t) where
  add_le_add_left a b h c := by
    change IsNonneg ((b + c) - (a + c))
    rw [add_sub_add_right_eq_sub]
    exact h

instance instPosSMulMono : PosSMulMono ℝ (AlexandroffUnitization t) :=
  ⟨fun r hr a b h ↦ by
    change IsNonneg (r • b - r • a)
    rw [← smul_sub]
    exact isNonneg_smul hr h⟩

theorem nonneg_iff {p : AlexandroffUnitization t} :
    0 ≤ p ↔ (p.snd = 0 ∧ 0 ≤ p.fst) ∨ (0 < p.snd ∧ (p.snd⁻¹ • p.fst⁻) ∈ t.fixedPoints) := by
  change IsNonneg (p - 0) ↔ _
  rw [sub_zero, isNonneg_iff]

theorem le_iff {p q : AlexandroffUnitization t} :
    p ≤ q ↔
      (q.snd - p.snd = 0 ∧ p.fst ≤ q.fst) ∨
        (p.snd < q.snd ∧ ((q.snd - p.snd)⁻¹ • (q.fst - p.fst)⁻) ∈ t.fixedPoints) := by
  change IsNonneg (q - p) ↔ _
  rw [isNonneg_iff]
  simp [sub_nonneg, sub_pos]

theorem posPart_eq_rawPosPart (p : AlexandroffUnitization t) : p⁺ = rawPosPart p := by
  change p ⊔ 0 = rawPosPart p
  change 0 + rawPosPart (p - 0) = rawPosPart p
  rw [zero_add, sub_zero]

theorem posPart_of_snd_pos {p : AlexandroffUnitization t} (hp : 0 < p.snd) :
    p⁺ = ⟨p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻), p.snd⟩ :=
  (posPart_eq_rawPosPart p).trans (rawPosPart_of_snd_pos hp)

theorem posPart_of_snd_zero {p : AlexandroffUnitization t} (hp : p.snd = 0) :
    p⁺ = ⟨p.fst⁺, 0⟩ :=
  (posPart_eq_rawPosPart p).trans (rawPosPart_of_snd_zero hp)

theorem posPart_of_snd_neg {p : AlexandroffUnitization t} (hp : p.snd < 0) :
    p⁺ = ⟨p.fst⁺ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺), 0⟩ :=
  (posPart_eq_rawPosPart p).trans (rawPosPart_of_snd_neg hp)

/-- Explicit modulus formula on `AlexandroffUnitization t` for `p.snd = 0`. -/
theorem abs_of_snd_zero {p : AlexandroffUnitization t} (hp : p.snd = 0) :
    |p| = ⟨|p.fst|, 0⟩ := by
  have h1 : p⁺ = ⟨p.fst⁺, 0⟩ := posPart_of_snd_zero hp
  have h2 : p⁻ = ⟨p.fst⁻, 0⟩ := by
    rw [negPart_def]
    exact posPart_of_snd_zero (by simp [hp] : (-p).snd = 0)
  rw [← posPart_add_negPart p, h1, h2]
  ext <;> simp [← posPart_add_negPart]

/-- Explicit modulus formula on `AlexandroffUnitization t` matching the Boulabiar–Chiheb formula
for `p.snd ≠ 0`. -/
theorem abs_of_snd_ne_zero {p : AlexandroffUnitization t} (hp : p.snd ≠ 0) :
    |p| =
      ⟨|p.fst| - (2 * |p.snd|) • t ((p.snd⁻¹ • p.fst⁻) ⊔ (-(p.snd⁻¹ • p.fst⁺))), |p.snd|⟩ := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hμ : 0 < -p.snd := neg_pos.mpr hneg
    have h1 : p⁺ = ⟨p.fst⁺ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺), 0⟩ := posPart_of_snd_neg hneg
    have h2 : p⁻ = ⟨p.fst⁻ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺), -p.snd⟩ := by
      have hp' := posPart_of_snd_pos (by simp [hneg] : 0 < (-p).snd)
      change (-p)⁺ = _
      rw [hp']
      ext
      · change (-p.fst)⁺ - (-p.snd) • t ((-p.snd)⁻¹ • (-p.fst)⁻) =
          p.fst⁻ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺)
        rw [negPart_neg]; rfl
      · rfl
    have hsup : (p.snd⁻¹ • p.fst⁻) ⊔ (-(p.snd⁻¹ • p.fst⁺)) = (-p.snd)⁻¹ • p.fst⁺ := by
      have hle : p.snd⁻¹ • p.fst⁻ ≤ (-p.snd)⁻¹ • p.fst⁺ := by
        have hlo : p.snd⁻¹ • p.fst⁻ ≤ 0 := by
          rw [show p.snd⁻¹ • p.fst⁻ = -((-p.snd)⁻¹ • p.fst⁻) by rw [← neg_smul, inv_neg, neg_neg]]
          exact neg_nonpos.mpr (smul_nonneg (inv_nonneg.mpr hμ.le) (negPart_nonneg _))
        exact hlo.trans (smul_nonneg (inv_nonneg.mpr hμ.le) (posPart_nonneg _))
      have hswap : -(p.snd⁻¹ • p.fst⁺) = (-p.snd)⁻¹ • p.fst⁺ := by
        rw [inv_neg, neg_smul]
      rw [hswap, sup_eq_right.mpr hle]
    rw [← posPart_add_negPart p, h1, h2, hsup, abs_of_neg hneg]
    ext
    · change (p.fst⁺ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺)) +
          (p.fst⁻ - (-p.snd) • t ((-p.snd)⁻¹ • p.fst⁺)) =
        |p.fst| - (2 * (-p.snd)) • t ((-p.snd)⁻¹ • p.fst⁺)
      rw [← posPart_add_negPart p.fst, two_mul, add_smul]
      abel
    · simp
  · have h1 : p⁺ = ⟨p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻), p.snd⟩ := posPart_of_snd_pos hpos
    have h2 : p⁻ = ⟨p.fst⁻ - p.snd • t (p.snd⁻¹ • p.fst⁻), 0⟩ := by
      have hp' := posPart_of_snd_neg (by simp [hpos] : (-p).snd < 0)
      change (-p)⁺ = _
      rw [hp']
      ext
      · change (-p.fst)⁺ - (-(-p.snd)) • t ((-(-p.snd))⁻¹ • (-p.fst)⁺) =
          p.fst⁻ - p.snd • t (p.snd⁻¹ • p.fst⁻)
        rw [neg_neg]; rfl
      · rfl
    have hsup : (p.snd⁻¹ • p.fst⁻) ⊔ (-(p.snd⁻¹ • p.fst⁺)) = p.snd⁻¹ • p.fst⁻ := by
      have hle : -(p.snd⁻¹ • p.fst⁺) ≤ p.snd⁻¹ • p.fst⁻ :=
        (neg_nonpos.mpr (smul_nonneg (inv_nonneg.mpr hpos.le) (posPart_nonneg _))).trans
          (smul_nonneg (inv_nonneg.mpr hpos.le) (negPart_nonneg _))
      exact sup_eq_left.mpr hle
    rw [← posPart_add_negPart p, h1, h2, hsup, abs_of_pos hpos]
    ext
    · change (p.fst⁺ - p.snd • t (p.snd⁻¹ • p.fst⁻)) +
          (p.fst⁻ - p.snd • t (p.snd⁻¹ • p.fst⁻)) =
        |p.fst| - (2 * p.snd) • t (p.snd⁻¹ • p.fst⁻)
      rw [← posPart_add_negPart p.fst, two_mul, add_smul]
      abel
    · simp

end ConeAndPosPart

end OrderAndLattice

/-! ### Canonical Maps, Unit Element, and Structure Theorem -/

section StructureTheorem

section UnorderedUnit
variable {E : Type*} [AddCommGroup E] [Lattice E] {t : Truncation E}

variable (t) in
/-- Distinguished truncation unit `1 := ⟨0, 1⟩` in `AlexandroffUnitization t`. -/
@[expose] def unit : AlexandroffUnitization t := ⟨0, 1⟩

@[simp] lemma unit_fst : (unit t).fst = 0 := rfl

@[simp] lemma unit_snd : (unit t).snd = 1 := rfl

end UnorderedUnit

section UnorderedMaps
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] {t : Truncation E}

/-- The second-coordinate projection `AlexandroffUnitization t →ₗ[ℝ] ℝ`. -/
@[expose] def sndHom (t : Truncation E) : AlexandroffUnitization t →ₗ[ℝ] ℝ where
  toFun p := p.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sndHom_apply (p : AlexandroffUnitization t) : sndHom t p = p.snd := rfl

variable (t) in
/-- Canonical embedding `E →ₗ[ℝ] AlexandroffUnitization t` given by `x ↦ ⟨x, 0⟩`. -/
@[expose] def inl : E →ₗ[ℝ] AlexandroffUnitization t where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] lemma inl_fst (x : E) : (inl t x).fst = x := rfl

@[simp] lemma inl_snd (x : E) : (inl t x).snd = 0 := rfl

theorem inl_injective : Function.Injective (inl t) := fun _ _ h ↦ congrArg fst h

variable (t) in
/-- Range of `inl t` viewed as a real submodule of `AlexandroffUnitization t`. -/
@[expose] def rangeInl : Submodule ℝ (AlexandroffUnitization t) := LinearMap.range (inl t)

lemma rangeInl_def : rangeInl t = LinearMap.range (inl t) := rfl

@[simp, grind =]
lemma mem_rangeInl_iff {p : AlexandroffUnitization t} : p ∈ rangeInl t ↔ p.snd = 0 :=
  ⟨by rintro ⟨x, rfl⟩; rfl, fun h ↦ ⟨p.fst, AlexandroffUnitization.ext rfl h.symm⟩⟩

/-- **Boulabiar–Hafsi–Mounir structure theorem**: `rangeInl t` is a maximal ideal (coatom) of
`AlexandroffUnitization t`. -/
theorem isMaximalIdeal_rangeInl :
    rangeInl t ≠ ⊤ ∧ ∀ J : Submodule ℝ (AlexandroffUnitization t), rangeInl t < J → J = ⊤ := by
  refine ⟨fun htop ↦ one_ne_zero (mem_rangeInl_iff.mp (htop ▸ trivial : unit t ∈ rangeInl t)), ?_⟩
  intro J hlt
  obtain ⟨q, hqJ, hqnot⟩ := IsConcreteLE.exists_of_lt hlt
  have hqsnd : q.snd ≠ 0 := fun h ↦ hqnot (mem_rangeInl_iff.mpr h)
  refine le_antisymm le_top fun p _ ↦ ?_
  let r : ℝ := p.snd / q.snd
  have hpq : p - r • q ∈ rangeInl t := by
    rw [mem_rangeInl_iff, sub_snd, smul_snd]
    dsimp [r]
    field_simp
    ring
  have hpqJ : p - r • q ∈ J := hlt.le hpq
  simpa using J.add_mem hpqJ (J.smul_mem r hqJ)

end UnorderedMaps

section OrderedStructure

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] {t : Truncation E}

theorem sndHom_mono {p q : AlexandroffUnitization t} (hpq : p ≤ q) : p.snd ≤ q.snd := by
  rw [le_iff] at hpq
  rcases hpq with ⟨h0, _⟩ | ⟨hlt, _⟩
  · linarith
  · exact hlt.le

@[simp]
theorem sup_snd (p q : AlexandroffUnitization t) : (p ⊔ q).snd = p.snd ⊔ q.snd := by
  change (q + rawPosPart (p - q)).snd = max p.snd q.snd
  rcases lt_trichotomy (p.snd - q.snd) 0 with hneg | hzero | hpos
  · rw [add_snd, rawPosPart_of_snd_neg (by simpa using hneg), add_zero]
    exact (max_eq_right (by linarith)).symm
  · rw [add_snd, rawPosPart_of_snd_zero (by simpa using hzero), add_zero]
    exact (max_eq_right (by linarith)).symm
  · rw [add_snd, rawPosPart_of_snd_pos (by simpa using hpos)]
    change q.snd + (p.snd - q.snd) = max p.snd q.snd
    rw [add_sub_cancel, max_eq_left (by linarith)]

@[simp]
theorem inf_snd (p q : AlexandroffUnitization t) : (p ⊓ q).snd = p.snd ⊓ q.snd := by
  change (p - rawPosPart (p - q)).snd = min p.snd q.snd
  rcases lt_trichotomy (p.snd - q.snd) 0 with hneg | hzero | hpos
  · rw [sub_snd, rawPosPart_of_snd_neg (by simpa using hneg), sub_zero]
    exact (min_eq_left (by linarith)).symm
  · rw [sub_snd, rawPosPart_of_snd_zero (by simpa using hzero), sub_zero]
    exact (min_eq_left (by linarith)).symm
  · rw [sub_snd, rawPosPart_of_snd_pos (by simpa using hpos)]
    change p.snd - (p.snd - q.snd) = min p.snd q.snd
    rw [sub_sub_cancel, min_eq_right (by linarith)]

@[simp]
theorem abs_snd (p : AlexandroffUnitization t) : |p|.snd = |p.snd| := by
  by_cases hp : p.snd = 0
  · rw [abs_of_snd_zero hp, hp, abs_zero]
  · rw [abs_of_snd_ne_zero hp]

@[simp]
theorem inl_le_iff {x y : E} : inl t x ≤ inl t y ↔ x ≤ y := by
  rw [le_iff]
  simp

@[simp]
theorem inl_posPart (x : E) : (inl t x)⁺ = inl t x⁺ :=
  posPart_of_snd_zero rfl

@[simp]
theorem inl_sup (x y : E) : inl t (x ⊔ y) = inl t x ⊔ inl t y := by
  rw [sup_eq_add_posPart_sub, map_add, ← inl_posPart, map_sub, posPart_eq_rawPosPart]
  rfl

@[simp]
theorem inl_inf (x y : E) : inl t (x ⊓ y) = inl t x ⊓ inl t y := by
  have h := congrArg Neg.neg (inl_sup (t := t) (-x) (-y))
  simpa [← neg_inf, map_neg] using h

@[simp]
theorem inl_abs (x : E) : inl t |x| = |inl t x| :=
  (abs_of_snd_zero (inl_snd x)).symm

theorem inl_disjoint_iff {x y : E} : Disjoint x y ↔ Disjoint (inl t x) (inl t y) := by
  rw [_root_.VectorLattice.disjoint_iff, _root_.VectorLattice.disjoint_iff, ← inl_abs, ← inl_abs,
    ← inl_inf, ← map_zero (inl t)]
  exact inl_injective.eq_iff.symm

theorem unit_nonneg : 0 ≤ unit t := by
  rw [nonneg_iff]
  exact Or.inr ⟨zero_lt_one, by simp⟩

theorem unit_pos : 0 < unit t :=
  lt_of_le_of_ne unit_nonneg fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg snd h.symm)

theorem inl_trunc_eq_inf_unit {x : E} (hx : 0 ≤ x) : inl t (t x) = inl t x ⊓ unit t := by
  change inl t (t x) = inl t x - rawPosPart (inl t x - unit t)
  have hsnd : (inl t x - unit t).snd < 0 := by simp
  rw [rawPosPart_of_snd_neg hsnd]
  ext
  · simp [posPart_eq_self.mpr hx]
  · simp

theorem unit_weakUnit :
    ∀ p : AlexandroffUnitization t, 0 ≤ p → p ⊓ unit t = 0 → p = 0 := by
  intro p hp hinf
  have hsnd : p.snd = 0 := by
    have h := congrArg snd hinf
    rw [inf_snd, unit_snd, zero_snd] at h
    rcases nonneg_iff.mp hp with ⟨h0, _⟩ | ⟨hp0, _⟩
    · exact h0
    · exfalso
      exact (lt_min hp0 zero_lt_one).ne' h
  have hp_mem : 0 ≤ p.fst := by
    rcases nonneg_iff.mp hp with ⟨_, h0⟩ | ⟨hp0, _⟩
    · exact h0
    · exact (hp0.ne' hsnd).elim
  have hpeq : p = inl t p.fst := AlexandroffUnitization.ext rfl hsnd
  rw [hpeq, ← inl_trunc_eq_inf_unit hp_mem, ← map_zero (inl t)] at hinf
  have htx : t p.fst = 0 := inl_injective hinf
  have hx0 : p.fst = 0 := t.eq_zero_of_apply_eq_zero hp_mem htx
  ext <;> simp [hx0, hsnd]

variable (t) in
/-- Canonical unital truncation `p ↦ p ⊓ unit t` on `AlexandroffUnitization t`. -/
noncomputable def unitTruncation : Truncation (AlexandroffUnitization t) :=
  Truncation.unital (unit t) unit_nonneg unit_weakUnit

theorem isUnital_unitTruncation : (unitTruncation t).IsUnital :=
  Truncation.isUnital_unital (unit t) unit_nonneg unit_weakUnit

@[simp]
theorem unitTruncation_apply_of_nonneg {p : AlexandroffUnitization t} (hp : 0 ≤ p) :
    unitTruncation t p = p ⊓ unit t :=
  Truncation.unital_apply_of_nonneg (unit t) unit_nonneg unit_weakUnit hp

theorem inl_trunc_eq_unitTruncation {x : E} (hx : 0 ≤ x) :
    inl t (t x) = unitTruncation t (inl t x) := by
  rw [unitTruncation_apply_of_nonneg (inl_le_iff.mpr hx), inl_trunc_eq_inf_unit hx]

/-- **Boulabiar–Hafsi–Mounir structure theorem**: `x ∈ t.fixedPoints` iff `|inl t x| ≤ unit t`. -/
theorem mem_fixedPoints_iff_abs_inl_le_unit {x : E} :
    x ∈ t.fixedPoints ↔ |inl t x| ≤ unit t := by
  rw [← inl_abs, le_iff]
  simp only [unit_snd, inl_snd, sub_zero, zero_lt_one, inv_one, one_smul, unit_fst, inl_fst,
    zero_sub, negPart_neg, posPart_eq_self.mpr (abs_nonneg x), true_and,
    Truncation.mem_fixedPoints_iff, abs_abs]
  constructor
  · intro h
    exact Or.inr h
  · rintro (⟨h1, _⟩ | h)
    · exact False.elim (one_ne_zero h1)
    · exact h

/-- **Boulabiar–Hafsi–Mounir structure theorem**: `rangeInl t` is an order ideal of
`AlexandroffUnitization t`. -/
theorem isOrderIdeal_rangeInl : IsOrderIdeal (rangeInl t) := by
  intro p q hpq hq
  rw [mem_rangeInl_iff] at hq ⊢
  have hle : |p|.snd ≤ |q|.snd := sndHom_mono hpq
  rw [abs_snd, abs_snd, hq, abs_zero] at hle
  exact abs_nonpos_iff.mp hle

private lemma exists_unit_of_mem_disjointComplement_ne_zero {q : AlexandroffUnitization t}
    (hq0 : 0 ≤ q) (hqsnd : q.snd = 1)
    (hqD : q ∈ disjointComplement (rangeInl t : Set (AlexandroffUnitization t))) :
    ∃ u : E, 0 ≤ u ∧ (∀ x : E, 0 ≤ x → t x = x ⊓ u) ∧ q = unit t - inl t u := by
  have hq_fixed : q.fst⁻ ∈ t.fixedPoints := by
    rcases nonneg_iff.mp hq0 with ⟨h0, _⟩ | ⟨_, hfix⟩
    · exact False.elim (one_ne_zero (hqsnd ▸ h0))
    · simpa [hqsnd] using hfix
  have heq_inf : ∀ x : E, 0 ≤ x → t (q.fst - x)⁻ = (q.fst - x)⁺ - q.fst := fun x hx ↦ by
    have hdisj : Disjoint q (inl t x) := hqD (inl t x) ⟨x, rfl⟩
    have hinf : q ⊓ inl t x = 0 :=
      (disjoint_iff_of_nonneg hq0 (inl_le_iff.mpr hx)).mp hdisj
    have hsub_pos : 0 < (q - inl t x).snd := by simp [hqsnd]
    have hcalc : q - rawPosPart (q - inl t x) = 0 := hinf
    rw [rawPosPart_of_snd_pos hsub_pos] at hcalc
    have hfst := congrArg fst hcalc
    simp only [sub_fst, sub_snd, hqsnd, inl_snd, sub_zero, inv_one, one_smul, inl_fst,
      zero_fst] at hfst
    have h' : q.fst + t (q.fst - x)⁻ - (q.fst - x)⁺ = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hfst
    have h'' : q.fst + t (q.fst - x)⁻ = (q.fst - x)⁺ := sub_eq_zero.mp h'
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h'')
  have hpos_part_zero : q.fst⁺ = 0 := by
    have h1 := heq_inf q.fst⁺ (posPart_nonneg q.fst)
    have hdiff : q.fst - q.fst⁺ = -q.fst⁻ := by
      calc q.fst - q.fst⁺ = (q.fst⁺ - q.fst⁻) - q.fst⁺ := by rw [posPart_sub_negPart]
        _ = -q.fst⁻ := by abel
    rw [hdiff, posPart_neg, negPart_neg, negPart_eq_zero.mpr (negPart_nonneg q.fst),
      posPart_eq_self.mpr (negPart_nonneg q.fst),
      (t.mem_fixedPoints_iff_of_nonneg (negPart_nonneg q.fst)).mp hq_fixed] at h1
    have hsum : q.fst⁺ = q.fst + q.fst⁻ := by
      calc q.fst⁺ = (q.fst⁺ - q.fst⁻) + q.fst⁻ := by abel
        _ = q.fst + q.fst⁻ := by rw [posPart_sub_negPart]
    rw [hsum]
    calc q.fst + q.fst⁻ = q.fst + (0 - q.fst) := by rw [← h1]
      _ = 0 := by abel
  have hq_eq : q.fst = -q.fst⁻ := by
    calc q.fst = q.fst⁺ - q.fst⁻ := (posPart_sub_negPart q.fst).symm
      _ = 0 - q.fst⁻ := by rw [hpos_part_zero]
      _ = -q.fst⁻ := zero_sub _
  let u : E := q.fst⁻
  have hu0 : 0 ≤ u := negPart_nonneg q.fst
  have hu_fix : u ∈ t.fixedPoints := hq_fixed
  have hu_add : ∀ x : E, 0 ≤ x → t (u + x) = u := fun x hx ↦ by
    have h := heq_inf x hx
    have hux : q.fst - x = -(u + x) := by rw [hq_eq]; dsimp [u]; abel
    rw [hux, posPart_neg, negPart_neg, negPart_eq_zero.mpr (add_nonneg hu0 hx),
      posPart_eq_self.mpr (add_nonneg hu0 hx), zero_sub, hq_eq, neg_neg] at h
    exact h
  refine ⟨u, hu0, fun y hy ↦ le_antisymm ?_ ?_, AlexandroffUnitization.ext ?_ ?_⟩
  · refine le_inf (t.apply_le hy) ?_
    have hle : y ≤ u + (y - u)⁺ := by
      calc y = u + (y - u) := (add_sub_cancel u y).symm
        _ ≤ u + (y - u)⁺ := add_le_add le_rfl (le_posPart _)
    exact (t.mono hy hle).trans_eq (hu_add (y - u)⁺ (posPart_nonneg _))
  · have hfix : t u = u := (t.mem_fixedPoints_iff_of_nonneg hu0).mp hu_fix
    have hinf := t.inf_apply_le hy hu0
    rwa [hfix] at hinf
  · rw [sub_fst, unit_fst, inl_fst, zero_sub, hq_eq]
  · rw [sub_snd, unit_snd, inl_snd, sub_zero, hqsnd]

private lemma sub_inl_mem_disjointComplement_of_isUnital {u : E} (hu : 0 ≤ u)
    (htu : ∀ x : E, 0 ≤ x → t x = x ⊓ u) :
    unit t - inl t u ∈ disjointComplement (rangeInl t : Set (AlexandroffUnitization t)) := by
  have hnonneg : 0 ≤ unit t - inl t u := by
    rw [nonneg_iff]
    refine Or.inr ⟨by simp, ?_⟩
    have hfix : u ∈ t.fixedPoints := (t.mem_fixedPoints_iff_of_nonneg hu).mpr
      (by rw [htu u hu, inf_idem])
    simpa [negPart_neg, posPart_eq_self.mpr hu] using hfix
  intro y hy
  obtain ⟨z, rfl⟩ := hy
  rw [← disjoint_abs_right, ← inl_abs]
  rw [disjoint_iff_of_nonneg hnonneg (inl_le_iff.mpr (abs_nonneg z))]
  change (unit t - inl t u) - rawPosPart ((unit t - inl t u) - inl t |z|) = 0
  have hsnd : 0 < ((unit t - inl t u) - inl t |z|).snd := by simp
  rw [rawPosPart_of_snd_pos hsnd]
  have h0 : 0 ≤ u + |z| := add_nonneg hu (abs_nonneg z)
  have htux : t (u + |z|) = u := by
    rw [htu (u + |z|) h0]
    exact inf_eq_right.mpr (le_add_of_nonneg_right (abs_nonneg z))
  have hdiff : -u - |z| = -(u + |z|) := by abel
  ext
  · simp only [sub_fst, unit_fst, inl_fst, zero_sub, sub_snd, unit_snd, inl_snd, zero_fst]
    rw [show (1 : ℝ) - 0 - 0 = 1 by norm_num, inv_one, one_smul, one_smul, hdiff, posPart_neg,
      negPart_neg, negPart_eq_zero.mpr h0, posPart_eq_self.mpr h0, htux]
    abel
  · simp

/-- **Boulabiar–Hafsi–Mounir structure theorem**: if `t` is not unital, then the disjoint
complement of `rangeInl t` in `AlexandroffUnitization t` is `{0}`. -/
theorem disjointComplementSubmodule_rangeInl_eq_bot (hnt : ¬ t.IsUnital) :
    disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) = ⊥ := by
  refine le_antisymm (fun p hp ↦ (Submodule.mem_bot ℝ).mpr ?_) bot_le
  by_cases hsnd : p.snd = 0
  · have hmem : p ∈ rangeInl t := mem_rangeInl_iff.mpr hsnd
    exact disjoint_self_iff.mp (hp p hmem)
  · let q : AlexandroffUnitization t := |(p.snd)⁻¹ • p|
    have hqD : q ∈ disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) :=
      (isBand_disjointComplementSubmodule
        (rangeInl t : Set (AlexandroffUnitization t))).isOrderIdeal.abs_mem
        ((disjointComplementSubmodule
          (rangeInl t : Set (AlexandroffUnitization t))).smul_mem _ hp)
    have hqsnd : q.snd = 1 := by
      dsimp [q]
      rw [abs_snd, smul_snd, smul_eq_mul, inv_mul_cancel₀ hsnd, abs_one]
    obtain ⟨u, hu0, htu, _⟩ :=
      exists_unit_of_mem_disjointComplement_ne_zero (abs_nonneg _) hqsnd hqD
    exact (hnt ⟨u, hu0, htu⟩).elim

/-- **Boulabiar–Hafsi–Mounir structure theorem**: if `t` is unital with truncation unit `u`, then
the disjoint complement of `rangeInl t` in `AlexandroffUnitization t` is
`ℝ • (unit t - inl t u)`. -/
theorem disjointComplementSubmodule_rangeInl_eq_span {u : E} (hu : 0 ≤ u)
    (htu : ∀ x : E, 0 ≤ x → t x = x ⊓ u) :
    disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) =
      Submodule.span ℝ {unit t - inl t u} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (sub_inl_mem_disjointComplement_of_isUnital hu htu)))
  intro p hp
  have hsubD : p - p.snd • (unit t - inl t u) ∈
      disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) :=
    (disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t))).sub_mem hp
      ((disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t))).smul_mem
        p.snd (sub_inl_mem_disjointComplement_of_isUnital hu htu))
  have hsubI : p - p.snd • (unit t - inl t u) ∈ rangeInl t := by
    rw [mem_rangeInl_iff]
    simp
  have hzero : p - p.snd • (unit t - inl t u) = 0 := disjoint_self_iff.mp (hsubD _ hsubI)
  rw [sub_eq_zero.mp hzero]
  exact Submodule.smul_mem _ p.snd (Submodule.subset_span (Set.mem_singleton _))

/-- **Boulabiar–Hafsi–Mounir structure theorem**: `rangeInl t` is order-dense in
`AlexandroffUnitization t` if and only if `t` is not unital. -/
theorem isOrderDense_rangeInl_iff_not_isUnital :
    IsOrderDense (rangeInl t) ↔ ¬ t.IsUnital := by
  refine ⟨fun hdense ⟨u, hu0, htu⟩ ↦ ?_, fun hnt p hp ↦ ?_⟩
  · have hD : unit t - inl t u ∈
        disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) :=
      sub_inl_mem_disjointComplement_of_isUnital hu0 htu
    have hpos : 0 < unit t - inl t u := by
      refine lt_of_le_of_ne ?_ fun h0 ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (congrArg snd h0).symm)
      rw [nonneg_iff]
      refine Or.inr ⟨by simp, ?_⟩
      have hfix : u ∈ t.fixedPoints := (t.mem_fixedPoints_iff_of_nonneg hu0).mpr
        (by rw [htu u hu0, inf_idem])
      simpa [negPart_neg, posPart_eq_self.mpr hu0] using hfix
    obtain ⟨q, hqR, hq0, hqle⟩ := hdense hpos
    have hqD : q ∈ disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) :=
      (isBand_disjointComplementSubmodule _).isOrderIdeal.mem_of_nonneg_of_le hq0.le hqle hD
    exact hq0.ne' (disjoint_self_iff.mp (hqD q hqR))
  · have hpnot :
        p ∉ disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t)) := by
      rw [disjointComplementSubmodule_rangeInl_eq_bot hnt, Submodule.mem_bot]
      exact hp.ne'
    simp only [mem_disjointComplementSubmodule_iff, SetLike.mem_coe, not_forall] at hpnot
    obtain ⟨z, hzR, hndisj⟩ := hpnot
    let q : AlexandroffUnitization t := p ⊓ |z|
    have hq0 : 0 ≤ q := le_inf hp.le (abs_nonneg z)
    have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h0 ↦ hndisj <| by
      rw [_root_.VectorLattice.disjoint_iff, abs_of_nonneg hp.le]
      exact h0.symm
    have hqR : q ∈ rangeInl t :=
      isOrderIdeal_rangeInl.mem_of_nonneg_of_le hq0 inf_le_right (isOrderIdeal_rangeInl.abs_mem hzR)
    exact ⟨q, hqR, hqpos, inf_le_left⟩

/-- When `t` is unital with truncation unit `u`, `rangeInl t` is a projection band (hence a band)
in `AlexandroffUnitization t`. -/
theorem isProjectionBand_rangeInl_of_isUnital (ht : t.IsUnital) :
    IsProjectionBand (rangeInl t) := by
  obtain ⟨u, hu0, htu⟩ := ht
  refine isProjectionBand_of_decomp_nonneg fun p _ ↦ ?_
  refine ⟨inl t (p.fst + p.snd • u), ⟨p.fst + p.snd • u, rfl⟩,
    p.snd • (unit t - inl t u), ?_, ?_⟩
  · exact (disjointComplementSubmodule (rangeInl t : Set (AlexandroffUnitization t))).smul_mem
      p.snd (sub_inl_mem_disjointComplement_of_isUnital hu0 htu)
  · ext <;> simp

end OrderedStructure

section IsoProd
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] {t : Truncation E}

/-- Canonical `ℝ`-linear equivalence `(x, λ) ↦ (x + λ • u, λ)` from `AlexandroffUnitization t` to
`E × ℝ` parameterized by `u : E`. -/
@[expose] def linearEquivProd (u : E) : AlexandroffUnitization t ≃ₗ[ℝ] E × ℝ where
  toFun p := (p.fst + p.snd • u, p.snd)
  invFun q := ⟨q.1 - q.2 • u, q.2⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := by
    ext
    · simp [add_smul]; abel
    · simp
  map_smul' r p := by
    ext
    · simp [smul_add, smul_smul]
    · simp [smul_smul]

@[simp]
lemma linearEquivProd_apply (u : E) (p : AlexandroffUnitization t) :
    linearEquivProd (t := t) u p = (p.fst + p.snd • u, p.snd) := rfl

@[simp]
lemma linearEquivProd_symm_apply (u : E) (q : E × ℝ) :
    (linearEquivProd (t := t) u).symm q = ⟨q.1 - q.2 • u, q.2⟩ := rfl

theorem linearEquivProd_le_iff [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {u : E} (hu : 0 ≤ u) (htu : ∀ x : E, 0 ≤ x → t x = x ⊓ u)
    {p q : AlexandroffUnitization t} :
    p ≤ q ↔ linearEquivProd (t := t) u p ≤ linearEquivProd (t := t) u q := by
  have hnonneg : ∀ r : AlexandroffUnitization t,
      0 ≤ r ↔ (0 : E × ℝ) ≤ linearEquivProd (t := t) u r := fun r ↦ by
    rw [nonneg_iff]
    dsimp only [linearEquivProd_apply]
    change _ ↔ (0 : E) ≤ r.fst + r.snd • u ∧ (0 : ℝ) ≤ r.snd
    constructor
    · rintro (⟨hr0, hr1⟩ | ⟨hr0, hr1⟩)
      · exact ⟨by simpa [hr0] using hr1, hr0.symm.le⟩
      · have hfix : t (r.snd⁻¹ • r.fst⁻) = r.snd⁻¹ • r.fst⁻ :=
          (t.mem_fixedPoints_iff_of_nonneg
            (smul_nonneg (inv_nonneg.mpr hr0.le) (negPart_nonneg _))).mp hr1
        have hle : r.snd⁻¹ • r.fst⁻ ≤ u := by
          rw [← hfix, htu _ (smul_nonneg (inv_nonneg.mpr hr0.le) (negPart_nonneg _))]
          exact inf_le_right
        have hle' : r.fst⁻ ≤ r.snd • u := by
          have h := smul_le_smul_of_nonneg_left hle hr0.le
          rwa [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul] at h
        have hpos : 0 ≤ r.fst + r.snd • u := by
          calc (0 : E) ≤ r.fst⁺ + (r.snd • u - r.fst⁻) :=
              add_nonneg (posPart_nonneg r.fst) (sub_nonneg.mpr hle')
            _ = (r.fst⁺ - r.fst⁻) + r.snd • u := by abel
            _ = r.fst + r.snd • u := by rw [posPart_sub_negPart]
        exact ⟨hpos, hr0.le⟩
    · rintro ⟨h1, h2⟩
      rcases h2.eq_or_lt with h20 | h2pos
      · exact Or.inl ⟨h20.symm, by simpa [← h20] using h1⟩
      · refine Or.inr ⟨h2pos, ?_⟩
        have hneg : -r.fst ≤ r.snd • u := neg_le_iff_add_nonneg'.mpr h1
        have hle : r.fst⁻ ≤ r.snd • u := sup_le hneg (smul_nonneg h2pos.le hu)
        have hle' : r.snd⁻¹ • r.fst⁻ ≤ u := by
          have h := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr h2pos.le)
          rwa [smul_smul, inv_mul_cancel₀ h2pos.ne', one_smul] at h
        rw [t.mem_fixedPoints_iff_of_nonneg
          (smul_nonneg (inv_nonneg.mpr h2pos.le) (negPart_nonneg _)),
          htu _ (smul_nonneg (inv_nonneg.mpr h2pos.le) (negPart_nonneg _))]
        exact inf_eq_left.mpr hle'
  calc p ≤ q ↔ 0 ≤ q - p := sub_nonneg.symm
    _ ↔ (0 : E × ℝ) ≤ linearEquivProd (t := t) u (q - p) := hnonneg (q - p)
    _ ↔ linearEquivProd (t := t) u p ≤ linearEquivProd (t := t) u q := by
        rw [map_sub, sub_nonneg]

/-- When `t` is unital with truncation unit `u`, `AlexandroffUnitization t` is order-isomorphic
to `E × ℝ` via `(x, λ) ↦ (x + λ • u, λ)`. -/
@[expose] def isoProdOfIsUnital [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {u : E} (hu : 0 ≤ u) (htu : ∀ x : E, 0 ≤ x → t x = x ⊓ u) :
    AlexandroffUnitization t ≃o E × ℝ where
  toEquiv := (linearEquivProd (t := t) u).toEquiv
  map_rel_iff' := (linearEquivProd_le_iff hu htu).symm

@[simp]
lemma isoProdOfIsUnital_apply [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {u : E} (hu : 0 ≤ u) (htu : ∀ x : E, 0 ≤ x → t x = x ⊓ u)
    (p : AlexandroffUnitization t) :
    isoProdOfIsUnital hu htu p = (p.fst + p.snd • u, p.snd) := rfl

@[simp]
lemma isoProdOfIsUnital_symm_apply [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {u : E} (hu : 0 ≤ u) (htu : ∀ x : E, 0 ≤ x → t x = x ⊓ u)
    (q : E × ℝ) :
    (isoProdOfIsUnital hu htu).symm q = ⟨q.1 - q.2 • u, q.2⟩ := rfl

end IsoProd

end StructureTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: the unitization of `(ℝ, unitalReal)` has nontrivial disjoint complement
`ℝ • (1 - u)`. -/
theorem exists_mem_disjointComplement_unitization_real :
    ∃ p ∈ disjointComplementSubmodule (rangeInl Truncation.unitalReal :
      Set (AlexandroffUnitization Truncation.unitalReal)), p ≠ 0 := by
  refine ⟨unit Truncation.unitalReal - inl Truncation.unitalReal 1, ?_, ?_⟩
  · have hspan := disjointComplementSubmodule_rangeInl_eq_span
      (t := Truncation.unitalReal) zero_le_one fun x hx ↦
      Truncation.unital_apply_of_nonneg (1 : ℝ) zero_le_one _ hx
    rw [hspan]
    exact Submodule.subset_span (Set.mem_singleton _)
  · intro h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg snd h0)

/-- Positive witness: `rangeInl (Truncation.identity ℝ)` is order-dense in
`AlexandroffUnitization (Truncation.identity ℝ)` because `Truncation.identity ℝ` is non-unital. -/
theorem isOrderDense_rangeInl_identity_real :
    IsOrderDense (rangeInl (Truncation.identity ℝ)) := by
  rw [isOrderDense_rangeInl_iff_not_isUnital]
  rintro ⟨u, hu0, htu⟩
  have h := htu (u + 1) (add_nonneg hu0 zero_le_one)
  rw [Truncation.identity_apply_of_nonneg (add_nonneg hu0 zero_le_one)] at h
  have hle : u + 1 ≤ u := h.symm ▸ inf_le_right
  linarith

end Witnesses

end AlexandroffUnitization

end PaperLib.VectorLattice
