module

public import PaperLib.Dynamics.Surface.MeasuredFoliation
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Dynamics.CatMap
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Arnold's Cat Map Eigencoordinates, Eigenfoliations, and Lifted Transverse Measures

This module constructs the golden-ratio eigencoordinate covering projection, stable and unstable
linear eigenfoliations, quarter-turn symmetry, Arnold's cat map homeomorphism,
and lifted-path variation measured eigenfoliations on the flat two-torus
`UnitAddCircle × UnitAddCircle`:

1. `Dynamics.catEigenHomeomorph` and `Dynamics.catEigenCovering`: the golden-ratio eigencoordinate
   change `(u, v) ↦ (u - φ v, φ u + v)` (`φ = Real.goldenRatio`) and universal covering projection
   `π : ℝ × ℝ → UnitAddCircle × UnitAddCircle`.
2. `Dynamics.catQuarterTurn` and `Dynamics.catTorusHomeomorph`: the quarter-turn symmetry
   `(a, b) ↦ (-b, a)` and Arnold's cat map `(a, b) ↦ (2 a + b, a + b)` induced by the integer
   matrix `!![2, 1; 1, 1]`, satisfying `f_cat(π(x, y)) = π(φ⁻² x, φ² y)`.
3. `Dynamics.catStableFoliation` and `Dynamics.catUnstableFoliation`: minimal linear
   eigenfoliations invariant under `Dynamics.catTorusHomeomorph`.
4. `Dynamics.catStableMeasuredFoliation` and `Dynamics.catUnstableMeasuredFoliation`: lifted-path
   variation transverse measures `μ^s_cat, μ^u_cat` and measured eigenfoliations on
   `UnitAddCircle × UnitAddCircle`.

Topological transversality of the eigenfoliations is established in
`PaperLib.Dynamics.Surface.CatTransversality`, and the bundled generalized pseudo-Anosov
homeomorphism and eigencoordinate foliated rectangles are constructed in
`PaperLib.Dynamics.Surface.CatMapFoliation`.

## Main declarations

- `Dynamics.catEigenHomeomorph`, `Dynamics.catEigenCovering`, `Dynamics.catQuarterTurn`,
  `Dynamics.catTorusHomeomorph`: eigencoordinate homeomorphism, universal covering projection onto
  `UnitAddCircle × UnitAddCircle`, quarter-turn symmetry, and Arnold's cat map homeomorphism.
- `Dynamics.catStableFoliation`, `Dynamics.catUnstableFoliation`: stable and unstable minimal
  singular eigenfoliations on `UnitAddCircle × UnitAddCircle`.
- `Dynamics.catStableLiftVariations`, `Dynamics.catStableMeasure`,
  `Dynamics.catUnstableLiftVariations`, `Dynamics.catUnstableMeasure`,
  `Dynamics.catStableMeasuredFoliation`, `Dynamics.catUnstableMeasuredFoliation`: lifted-path
  variation transverse measure functionals and measured eigenfoliations on
  `UnitAddCircle × UnitAddCircle`.
-/

public section

namespace Dynamics

open scoped goldenRatio

section CoveringAndAutomorphism

private lemma lt_goldenRatio_dec : (161 : ℝ) / 100 < φ := by
  have hlo : (222 : ℝ) / 100 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.goldenRatio]; linarith

private lemma two_sub_goldenRatio_mul_add_one : (φ + 1) * (2 - φ) = 1 := by
  nlinarith [Real.goldenRatio_sq]

private lemma inv_goldenRatio_sq : (φ ^ 2)⁻¹ = 2 - φ :=
  inv_eq_of_mul_eq_one_right (by rw [Real.goldenRatio_sq]; exact two_sub_goldenRatio_mul_add_one)

/-- Linear eigencoordinate homeomorphism `(u, v) ↦ (u - φ v, φ u + v)` of `ℝ × ℝ`, where
`φ = Real.goldenRatio`. -/
@[expose]
noncomputable def catEigenHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun u := (u.1 - φ * u.2, φ * u.1 + u.2)
  invFun p := ((p.1 + φ * p.2) / (1 + φ ^ 2), (-φ * p.1 + p.2) / (1 + φ ^ 2))
  left_inv u := by
    have hpos : (1 : ℝ) + φ ^ 2 ≠ 0 := by positivity
    ext <;> dsimp <;> field_simp [hpos] <;> ring
  right_inv p := by
    have hpos : (1 : ℝ) + φ ^ 2 ≠ 0 := by positivity
    ext <;> dsimp <;> field_simp [hpos] <;> ring
  continuous_toFun :=
    (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk
      ((continuous_const.mul continuous_fst).add continuous_snd)
  continuous_invFun :=
    (((continuous_fst.add (continuous_const.mul continuous_snd)).div_const _)).prodMk
      ((((continuous_const.mul continuous_fst).add continuous_snd).div_const _))

/-- Pointwise evaluation of `catEigenHomeomorph`. -/
@[simp, grind =] theorem catEigenHomeomorph_apply (u : ℝ × ℝ) :
    catEigenHomeomorph u = (u.1 - φ * u.2, φ * u.1 + u.2) := rfl

/-- Pointwise evaluation of the inverse of `catEigenHomeomorph`. -/
@[simp, grind =] theorem catEigenHomeomorph_symm_apply (p : ℝ × ℝ) :
    catEigenHomeomorph.symm p =
      ((p.1 + φ * p.2) / (1 + φ ^ 2), (-φ * p.1 + p.2) / (1 + φ ^ 2)) := rfl

/-- Universal covering projection `π : ℝ × ℝ → UnitAddCircle × UnitAddCircle` from golden-ratio
eigencoordinates `(x, y)` to standard torus coordinates `(u mod 1, v mod 1)` satisfying
`(x, y) = (u - φ v, φ u + v)`. -/
@[expose]
noncomputable def catEigenCovering (p : ℝ × ℝ) : UnitAddCircle × UnitAddCircle :=
  let u := catEigenHomeomorph.symm p
  ((u.1 : UnitAddCircle), (u.2 : UnitAddCircle))

/-- Definitional equation for `catEigenCovering`. -/
theorem catEigenCovering_def (p : ℝ × ℝ) :
    catEigenCovering p = (((catEigenHomeomorph.symm p).1 : UnitAddCircle),
      ((catEigenHomeomorph.symm p).2 : UnitAddCircle)) := rfl

/-- Evaluating `catEigenCovering` on `(u - φ v, φ u + v)` recovers `((u : UnitAddCircle), v)`. -/
theorem catEigenCovering_catEigenHomeomorph (u : ℝ × ℝ) :
    catEigenCovering (catEigenHomeomorph u) = ((u.1 : UnitAddCircle), (u.2 : UnitAddCircle)) := by
  rw [catEigenCovering_def, Homeomorph.symm_apply_apply]

/-- Continuity of `catEigenCovering`. -/
theorem continuous_catEigenCovering : Continuous catEigenCovering :=
  ((continuous_quotient_mk'.comp continuous_fst).prodMk
    (continuous_quotient_mk'.comp continuous_snd)).comp catEigenHomeomorph.symm.continuous

/-- `catEigenCovering` is an open map onto `UnitAddCircle × UnitAddCircle`. -/
theorem isOpenMap_catEigenCovering : IsOpenMap catEigenCovering := by
  have hq : IsOpenMap (QuotientAddGroup.mk : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  exact (IsOpenMap.prodMap hq hq).comp catEigenHomeomorph.symm.isOpenMap

/-- Additivity of `catEigenCovering : ℝ × ℝ → UnitAddCircle × UnitAddCircle`. -/
theorem catEigenCovering_add (p q : ℝ × ℝ) :
    catEigenCovering (p + q) = catEigenCovering p + catEigenCovering q := by
  have h1 : (catEigenHomeomorph.symm (p + q)).1 =
      (catEigenHomeomorph.symm p).1 + (catEigenHomeomorph.symm q).1 := by
    simp only [catEigenHomeomorph_symm_apply, Prod.fst_add, Prod.snd_add]; ring
  have h2 : (catEigenHomeomorph.symm (p + q)).2 =
      (catEigenHomeomorph.symm p).2 + (catEigenHomeomorph.symm q).2 := by
    simp only [catEigenHomeomorph_symm_apply, Prod.fst_add, Prod.snd_add]; ring
  rw [catEigenCovering_def, catEigenCovering_def, catEigenCovering_def, h1, h2]
  exact Prod.ext (QuotientAddGroup.mk_add (N := AddSubgroup.zmultiples (1 : ℝ)) _ _)
    (QuotientAddGroup.mk_add (N := AddSubgroup.zmultiples (1 : ℝ)) _ _)

/-- `catEigenCovering` maps `0` to `0`. -/
@[simp, grind =] theorem catEigenCovering_zero : catEigenCovering 0 = 0 := by
  have h0 : catEigenHomeomorph.symm 0 = 0 := by ext <;> simp
  rw [catEigenCovering_def, h0]
  exact Prod.ext rfl rfl

/-- `catEigenCovering` maps `(0, 0)` to `0`. -/
@[simp, grind =] theorem catEigenCovering_zero_zero : catEigenCovering (0, 0) = 0 :=
  catEigenCovering_zero

/-- `catEigenCovering` preserves negation. -/
theorem catEigenCovering_neg (p : ℝ × ℝ) : catEigenCovering (-p) = -catEigenCovering p :=
  eq_neg_of_add_eq_zero_left (by rw [← catEigenCovering_add, neg_add_cancel, catEigenCovering_zero])

/-- `catEigenCovering` preserves subtraction. -/
theorem catEigenCovering_sub (p q : ℝ × ℝ) :
    catEigenCovering (p - q) = catEigenCovering p - catEigenCovering q := by
  rw [sub_eq_add_neg, catEigenCovering_add, catEigenCovering_neg, ← sub_eq_add_neg]

/-- Surjectivity of `catEigenCovering`. -/
theorem surjective_catEigenCovering : Function.Surjective catEigenCovering := by
  rintro ⟨a, b⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨catEigenHomeomorph (u, v), catEigenCovering_catEigenHomeomorph (u, v)⟩

/-- Deck-transformation characterization of `catEigenCovering`: `π(p) = π(q)` if and only if
`q - p = (m - φ n, φ m + n)` for some `(m, n) ∈ ℤ × ℤ`. -/
theorem catEigenCovering_eq_iff (p q : ℝ × ℝ) :
    catEigenCovering p = catEigenCovering q ↔
      ∃ m n : ℤ, q.1 - p.1 = m - φ * n ∧ q.2 - p.2 = φ * m + n := by
  rw [catEigenCovering_def, catEigenCovering_def]
  change (QuotientAddGroup.mk (catEigenHomeomorph.symm p).1,
      QuotientAddGroup.mk (catEigenHomeomorph.symm p).2) =
    (QuotientAddGroup.mk (catEigenHomeomorph.symm q).1,
      QuotientAddGroup.mk (catEigenHomeomorph.symm q).2) ↔ _
  simp only [Prod.mk.injEq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, zsmul_one]
  have hpos : (1 : ℝ) + φ ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    simp only [catEigenHomeomorph_symm_apply] at hm hn
    have hm' : (q.1 + φ * q.2) - (p.1 + φ * p.2) = m * (1 + φ ^ 2) := by
      have hm0 := congr_arg (· * (1 + φ ^ 2)) hm
      rw [add_mul, neg_mul, div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at hm0; linarith
    have hn' : (-φ * q.1 + q.2) - (-φ * p.1 + p.2) = n * (1 + φ ^ 2) := by
      have hn0 := congr_arg (· * (1 + φ ^ 2)) hn
      rw [add_mul, neg_mul, div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at hn0; linarith
    refine ⟨m, n, ?_, ?_⟩
    · have hid : (q.1 - p.1) * (1 + φ ^ 2) =
          ((q.1 + φ * q.2) - (p.1 + φ * p.2)) -
          φ * ((-φ * q.1 + q.2) - (-φ * p.1 + p.2)) := by ring
      rw [hm', hn'] at hid
      exact mul_right_cancel₀ hpos (hid.trans (by ring))
    · have hid : (q.2 - p.2) * (1 + φ ^ 2) =
          φ * ((q.1 + φ * q.2) - (p.1 + φ * p.2)) +
          ((-φ * q.1 + q.2) - (-φ * p.1 + p.2)) := by ring
      rw [hm', hn'] at hid
      exact mul_right_cancel₀ hpos (hid.trans (by ring))
  · rintro ⟨m, n, h1, h2⟩
    have hq1 : q.1 = p.1 + (m - φ * n) := by linarith
    have hq2 : q.2 = p.2 + (φ * m + n) := by linarith
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩ <;> simp only [catEigenHomeomorph_symm_apply] <;>
      field_simp [hpos] <;> rw [hq1, hq2] <;> ring

/-- On any subset `A ⊆ ℝ × ℝ` of `ℓ^∞`-diameter at most `1`, `catEigenCovering` is injective. -/
theorem injOn_catEigenCovering_of_sub_le_one {A : Set (ℝ × ℝ)}
    (hA : ∀ p ∈ A, ∀ q ∈ A, |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1) :
    Set.InjOn catEigenCovering A := by
  intro p hp q hq heq
  obtain ⟨m, n, hx, hy⟩ := (catEigenCovering_eq_iff p q).mp heq
  obtain ⟨hdx, hdy⟩ := hA p hp q hq
  have hsq1 : (q.1 - p.1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hdx]
  have hsq2 : (q.2 - p.2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hdy]
  have hnorm : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (1 + φ ^ 2) := by rw [hx, hy]; ring
  have hmn_lt : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < 1 := by
    nlinarith [hnorm, hsq1, hsq2, Real.goldenRatio_sq, lt_goldenRatio_dec]
  have hm0 : m = 0 := by
    have : m * m < 1 := by exact_mod_cast (by nlinarith [sq_nonneg (n : ℝ)] : (m : ℝ) * m < 1)
    nlinarith
  have hn0 : n = 0 := by
    have : n * n < 1 := by exact_mod_cast (by nlinarith [sq_nonneg (m : ℝ)] : (n : ℝ) * n < 1)
    nlinarith
  subst hm0 hn0
  ext <;> push_cast at hx hy <;> linarith

/-- Quarter-turn homeomorphism `(a, b) ↦ (-b, a)` on `UnitAddCircle × UnitAddCircle`, intertwining
the stable and unstable eigenfoliations and transverse measures. -/
@[expose]
def catQuarterTurn : (UnitAddCircle × UnitAddCircle) ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := continuous_snd.neg.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk continuous_fst.neg

/-- Pointwise evaluation of `catQuarterTurn`. -/
@[simp, grind =] theorem catQuarterTurn_apply (z : UnitAddCircle × UnitAddCircle) :
    catQuarterTurn z = (-z.2, z.1) := rfl

/-- Pointwise evaluation of the inverse of `catQuarterTurn`. -/
@[simp, grind =] theorem catQuarterTurn_symm_apply (z : UnitAddCircle × UnitAddCircle) :
    catQuarterTurn.symm z = (z.2, -z.1) := rfl

/-- Additivity of `catQuarterTurn` on `UnitAddCircle × UnitAddCircle`. -/
theorem catQuarterTurn_add (z w : UnitAddCircle × UnitAddCircle) :
    catQuarterTurn (z + w) = catQuarterTurn z + catQuarterTurn w :=
  Prod.ext (neg_add z.2 w.2) rfl

/-- `catEigenCovering` intertwines planar quarter-turn `(x, y) ↦ (-y, x)` with `catQuarterTurn`. -/
theorem catEigenCovering_quarterTurn (p : ℝ × ℝ) :
    catEigenCovering (-p.2, p.1) = catQuarterTurn (catEigenCovering p) := by
  have h1 : (-p.2 + φ * p.1) / (1 + φ ^ 2) = -((-φ * p.1 + p.2) / (1 + φ ^ 2)) := by ring
  have h2 : (-φ * -p.2 + p.1) / (1 + φ ^ 2) = (p.1 + φ * p.2) / (1 + φ ^ 2) := by ring
  rw [catEigenCovering_def, catEigenCovering_def, catQuarterTurn_apply]
  simp only [catEigenHomeomorph_symm_apply, h1, h2]
  exact Prod.ext (QuotientAddGroup.mk_neg (N := AddSubgroup.zmultiples (1 : ℝ)) _) rfl

/-- Arnold's cat map `(a, b) ↦ (2 a + b, a + b)` on `UnitAddCircle × UnitAddCircle`. -/
@[expose]
def catTorusHomeomorph : (UnitAddCircle × UnitAddCircle) ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun z := (2 • z.1 + z.2, z.1 + z.2)
  invFun z := (z.1 - z.2, -z.1 + 2 • z.2)
  left_inv z := by ext <;> dsimp <;> abel
  right_inv z := by ext <;> dsimp <;> abel
  continuous_toFun :=
    ((continuous_nsmul 2).comp continuous_fst |>.add continuous_snd).prodMk
      (continuous_fst.add continuous_snd)
  continuous_invFun :=
    (continuous_fst.sub continuous_snd).prodMk
      (continuous_fst.neg.add ((continuous_nsmul 2).comp continuous_snd))

/-- Pointwise evaluation of `catTorusHomeomorph`. -/
@[simp, grind =] theorem catTorusHomeomorph_apply (z : UnitAddCircle × UnitAddCircle) :
    catTorusHomeomorph z = (2 • z.1 + z.2, z.1 + z.2) := rfl

/-- Pointwise evaluation of the inverse of `catTorusHomeomorph`. -/
@[simp, grind =] theorem catTorusHomeomorph_symm_apply (z : UnitAddCircle × UnitAddCircle) :
    catTorusHomeomorph.symm z = (z.1 - z.2, -z.1 + 2 • z.2) := rfl

/-- Compatibility of `catTorusHomeomorph` with the integer matrix `TauCeti.catMap = !![2, 1; 1, 1]`
acting by integer scalar multiplication on `UnitAddCircle × UnitAddCircle`. -/
theorem catTorusHomeomorph_eq_tauCeti_catMap (z : UnitAddCircle × UnitAddCircle) :
    catTorusHomeomorph z =
      (TauCeti.catMap 0 0 • z.1 + TauCeti.catMap 0 1 • z.2,
        TauCeti.catMap 1 0 • z.1 + TauCeti.catMap 1 1 • z.2) := by
  have h00 : TauCeti.catMap 0 0 = 2 := by rw [TauCeti.catMap_def]; rfl
  have h01 : TauCeti.catMap 0 1 = 1 := by rw [TauCeti.catMap_def]; rfl
  have h10 : TauCeti.catMap 1 0 = 1 := by rw [TauCeti.catMap_def]; rfl
  have h11 : TauCeti.catMap 1 1 = 1 := by rw [TauCeti.catMap_def]; rfl
  rw [catTorusHomeomorph_apply, h00, h01, h10, h11, one_zsmul, one_zsmul]
  exact Prod.ext (congr_arg (· + z.2) (natCast_zsmul z.1 2).symm) rfl

/-- Additivity of `catTorusHomeomorph` on `UnitAddCircle × UnitAddCircle`. -/
theorem catTorusHomeomorph_add (z w : UnitAddCircle × UnitAddCircle) :
    catTorusHomeomorph (z + w) = catTorusHomeomorph z + catTorusHomeomorph w := by
  ext <;> dsimp <;> abel

/-- Eigencoordinate diagonalization of Arnold's cat map:
`f_cat(π(x, y)) = π((φ ^ 2)⁻¹ * x, φ ^ 2 * y)`. -/
theorem catTorusHomeomorph_catEigenCovering (p : ℝ × ℝ) :
    catTorusHomeomorph (catEigenCovering p) =
      catEigenCovering ((φ ^ 2)⁻¹ * p.1, φ ^ 2 * p.2) := by
  rw [inv_goldenRatio_sq, Real.goldenRatio_sq]
  have hmul : φ * (φ + 1) = 2 * φ + 1 := by nlinarith [Real.goldenRatio_sq]
  have hphi2 : φ * (2 - φ) = φ - 1 := by nlinarith [Real.goldenRatio_sq]
  let u := catEigenHomeomorph.symm p
  have h1 : 2 * u.1 + u.2 = ((2 - φ) * p.1 + φ * ((φ + 1) * p.2)) / (1 + φ ^ 2) := by
    simp only [u, catEigenHomeomorph_symm_apply]
    rw [mul_div_assoc', ← add_div]
    congr 1
    calc 2 * (p.1 + φ * p.2) + (-φ * p.1 + p.2)
        = (2 - φ) * p.1 + (2 * φ + 1) * p.2 := by ring
      _ = (2 - φ) * p.1 + (φ * (φ + 1)) * p.2 := by rw [hmul]
      _ = (2 - φ) * p.1 + φ * ((φ + 1) * p.2) := by ring
  have h2 : u.1 + u.2 = (-φ * ((2 - φ) * p.1) + (φ + 1) * p.2) / (1 + φ ^ 2) := by
    simp only [u, catEigenHomeomorph_symm_apply]
    rw [← add_div]
    congr 1
    calc p.1 + φ * p.2 + (-φ * p.1 + p.2)
        = -(φ - 1) * p.1 + (φ + 1) * p.2 := by ring
      _ = -(φ * (2 - φ)) * p.1 + (φ + 1) * p.2 := by rw [hphi2]
      _ = -φ * ((2 - φ) * p.1) + (φ + 1) * p.2 := by ring
  rw [catTorusHomeomorph_apply, catEigenCovering_def, catEigenCovering_def]
  change (2 • (QuotientAddGroup.mk u.1 : UnitAddCircle) + QuotientAddGroup.mk u.2,
      (QuotientAddGroup.mk u.1 : UnitAddCircle) + QuotientAddGroup.mk u.2) =
    (QuotientAddGroup.mk ((catEigenHomeomorph.symm ((2 - φ) * p.1, (φ + 1) * p.2)).1),
      QuotientAddGroup.mk ((catEigenHomeomorph.symm ((2 - φ) * p.1, (φ + 1) * p.2)).2))
  simp only [catEigenHomeomorph_symm_apply]
  refine Prod.ext ?_ ?_
  · rw [two_nsmul, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← two_mul, h1]
  · rw [← QuotientAddGroup.mk_add, h2]

/-- Inverse eigencoordinate diagonalization: `f_cat(π(φ ^ 2 * x, (φ ^ 2)⁻¹ * y)) = π(x, y)`. -/
theorem catTorusHomeomorph_catEigenCovering_inv (p : ℝ × ℝ) :
    catTorusHomeomorph (catEigenCovering (φ ^ 2 * p.1, (φ ^ 2)⁻¹ * p.2)) = catEigenCovering p := by
  have hpos : φ ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  rw [catTorusHomeomorph_catEigenCovering]
  congr 1
  exact Prod.ext (inv_mul_cancel_left₀ hpos p.1) (mul_inv_cancel_left₀ hpos p.2)

end CoveringAndAutomorphism

section Eigenfoliations

/-- Stable (horizontal-eigendirection) singular foliation on `UnitAddCircle × UnitAddCircle` for
Arnold's cat map, with leaves `{z + π(u, 0) | u ∈ ℝ}`, empty singular set, and constant prong
multiplicity `2`. -/
@[expose]
noncomputable def catStableFoliation : SingularFoliation (UnitAddCircle × UnitAddCircle) where
  leaf z := {w | ∃ u : ℝ, w = z + catEigenCovering (u, 0)}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self z := ⟨0, by simp⟩
  leaf_eq_of_mem {x y} := by
    rintro ⟨u, rfl⟩
    ext w
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨u', h⟩ ↦ ⟨u + u', by
        rw [h, add_assoc, ← catEigenCovering_add]; congr 2; ext <;> simp⟩,
      fun ⟨u', h⟩ ↦ ⟨u' - u, by
        rw [h, add_assoc, ← catEigenCovering_add]; congr 2; ext <;> simp⟩⟩
  isPathConnected_leaf z := by
    have hrng : Set.range (fun u : ℝ ↦ z + catEigenCovering (u, 0)) =
        {w | ∃ u : ℝ, w = z + catEigenCovering (u, 0)} :=
      Set.ext fun _ ↦ ⟨fun ⟨u, h⟩ ↦ ⟨u, h.symm⟩, fun ⟨u, h⟩ ↦ ⟨u, h.symm⟩⟩
    exact hrng ▸ isPathConnected_range (continuous_const.add
      (continuous_catEigenCovering.comp (continuous_id.prodMk continuous_const)))
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `catStableFoliation` through `z`. -/
@[simp, grind =] theorem catStableFoliation_leaf (z : UnitAddCircle × UnitAddCircle) :
    catStableFoliation.leaf z = {w | ∃ u : ℝ, w = z + catEigenCovering (u, 0)} := rfl

/-- `catStableFoliation` has empty singular set. -/
@[simp, grind =] theorem catStableFoliation_singularities :
    catStableFoliation.singularities = ∅ := rfl

/-- Every point of `UnitAddCircle × UnitAddCircle` has prong multiplicity `2` in
`catStableFoliation`. -/
@[simp, grind =] theorem catStableFoliation_prongs (z : UnitAddCircle × UnitAddCircle) :
    catStableFoliation.prongs z = 2 := rfl

/-- Unstable (vertical-eigendirection) singular foliation on `UnitAddCircle × UnitAddCircle` for
Arnold's cat map, with leaves `{z + π(0, v) | v ∈ ℝ}`, empty singular set, and constant prong
multiplicity `2`. -/
@[expose]
noncomputable def catUnstableFoliation : SingularFoliation (UnitAddCircle × UnitAddCircle) where
  leaf z := {w | ∃ v : ℝ, w = z + catEigenCovering (0, v)}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self z := ⟨0, by simp⟩
  leaf_eq_of_mem {x y} := by
    rintro ⟨v, rfl⟩
    ext w
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨v', h⟩ ↦ ⟨v + v', by
        rw [h, add_assoc, ← catEigenCovering_add]; congr 2; ext <;> simp⟩,
      fun ⟨v', h⟩ ↦ ⟨v' - v, by
        rw [h, add_assoc, ← catEigenCovering_add]; congr 2; ext <;> simp⟩⟩
  isPathConnected_leaf z := by
    have hrng : Set.range (fun v : ℝ ↦ z + catEigenCovering (0, v)) =
        {w | ∃ v : ℝ, w = z + catEigenCovering (0, v)} :=
      Set.ext fun _ ↦ ⟨fun ⟨v, h⟩ ↦ ⟨v, h.symm⟩, fun ⟨v, h⟩ ↦ ⟨v, h.symm⟩⟩
    exact hrng ▸ isPathConnected_range (continuous_const.add
      (continuous_catEigenCovering.comp (continuous_const.prodMk continuous_id)))
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `catUnstableFoliation` through `z`. -/
@[simp, grind =] theorem catUnstableFoliation_leaf (z : UnitAddCircle × UnitAddCircle) :
    catUnstableFoliation.leaf z = {w | ∃ v : ℝ, w = z + catEigenCovering (0, v)} := rfl

/-- `catUnstableFoliation` has empty singular set. -/
@[simp, grind =] theorem catUnstableFoliation_singularities :
    catUnstableFoliation.singularities = ∅ := rfl

/-- Every point of `UnitAddCircle × UnitAddCircle` has prong multiplicity `2` in
`catUnstableFoliation`. -/
@[simp, grind =] theorem catUnstableFoliation_prongs (z : UnitAddCircle × UnitAddCircle) :
    catUnstableFoliation.prongs z = 2 := rfl

/-- `catQuarterTurn` pushes `catStableFoliation` forward to `catUnstableFoliation`. -/
theorem map_catQuarterTurn_catStableFoliation :
    catStableFoliation.map catQuarterTurn = catUnstableFoliation := by
  refine SingularFoliation.ext_of_leaf_prongs (fun z ↦ Set.ext fun w ↦ ?_) fun _ ↦ rfl
  simp only [SingularFoliation.map_leaf, catStableFoliation_leaf, catUnstableFoliation_leaf,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨u, ?_⟩
    rw [catQuarterTurn_add, catQuarterTurn.apply_symm_apply, ← catEigenCovering_quarterTurn]; simp
  · rintro ⟨v, rfl⟩
    refine ⟨catQuarterTurn.symm z + catEigenCovering (v, 0), ⟨v, rfl⟩, ?_⟩
    rw [catQuarterTurn_add, catQuarterTurn.apply_symm_apply, ← catEigenCovering_quarterTurn]; simp

/-- `catStableFoliation` coincides with the Kronecker foliation of irrational slope `-φ`. -/
theorem catStableFoliation_eq_kroneckerFoliation :
    catStableFoliation = kroneckerFoliation (-φ) := by
  have hpos : (1 : ℝ) + φ ^ 2 ≠ 0 := by positivity
  refine SingularFoliation.ext_of_leaf_prongs (fun z ↦ Set.ext fun w ↦ ?_) fun _ ↦ rfl
  simp only [catStableFoliation_leaf, mem_kroneckerFoliation_leaf_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u / (1 + φ ^ 2), ?_⟩
    rw [catEigenCovering_def]
    simp only [catEigenHomeomorph_symm_apply, mul_zero, add_zero]
    exact Prod.ext rfl (congr_arg (z.2 + ·) (congr_arg QuotientAddGroup.mk (by ring)))
  · rintro ⟨t, rfl⟩
    refine ⟨t * (1 + φ ^ 2), ?_⟩
    rw [catEigenCovering_def]
    simp only [catEigenHomeomorph_symm_apply, mul_zero, add_zero, mul_div_cancel_right₀ t hpos]
    exact Prod.ext rfl (congr_arg (z.2 + ·) (congr_arg QuotientAddGroup.mk (by field_simp [hpos])))

/-- `catStableFoliation` is minimal on `UnitAddCircle × UnitAddCircle`. -/
theorem isMinimal_catStableFoliation : catStableFoliation.IsMinimal := by
  rw [catStableFoliation_eq_kroneckerFoliation]
  exact isMinimal_kroneckerFoliation Real.goldenRatio_irrational.neg

/-- `catUnstableFoliation` is minimal on `UnitAddCircle × UnitAddCircle`. -/
theorem isMinimal_catUnstableFoliation : catUnstableFoliation.IsMinimal := by
  rw [← map_catQuarterTurn_catStableFoliation]
  exact (catStableFoliation.isMinimal_map_iff catQuarterTurn).mpr isMinimal_catStableFoliation

/-- `catStableFoliation` is invariant under `catTorusHomeomorph`. -/
theorem map_catTorusHomeomorph_catStableFoliation :
    catStableFoliation.map catTorusHomeomorph = catStableFoliation := by
  refine SingularFoliation.ext_of_leaf_prongs (fun z ↦ Set.ext fun w ↦ ?_) fun _ ↦ rfl
  simp only [SingularFoliation.map_leaf, catStableFoliation_leaf, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨(φ ^ 2)⁻¹ * u, ?_⟩
    rw [catTorusHomeomorph_add, catTorusHomeomorph.apply_symm_apply,
      catTorusHomeomorph_catEigenCovering]; simp
  · rintro ⟨u, rfl⟩
    refine ⟨catTorusHomeomorph.symm z + catEigenCovering (φ ^ 2 * u, 0), ⟨φ ^ 2 * u, rfl⟩, ?_⟩
    have hinv := catTorusHomeomorph_catEigenCovering_inv (u, 0)
    simp only [mul_zero] at hinv
    rw [catTorusHomeomorph_add, catTorusHomeomorph.apply_symm_apply, hinv]

/-- `catUnstableFoliation` is invariant under `catTorusHomeomorph`. -/
theorem map_catTorusHomeomorph_catUnstableFoliation :
    catUnstableFoliation.map catTorusHomeomorph = catUnstableFoliation := by
  refine SingularFoliation.ext_of_leaf_prongs (fun z ↦ Set.ext fun w ↦ ?_) fun _ ↦ rfl
  simp only [SingularFoliation.map_leaf, catUnstableFoliation_leaf, Set.mem_image,
    Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨φ ^ 2 * v, ?_⟩
    rw [catTorusHomeomorph_add, catTorusHomeomorph.apply_symm_apply,
      catTorusHomeomorph_catEigenCovering]; simp
  · rintro ⟨v, rfl⟩
    refine ⟨catTorusHomeomorph.symm z + catEigenCovering (0, (φ ^ 2)⁻¹ * v),
      ⟨(φ ^ 2)⁻¹ * v, rfl⟩, ?_⟩
    have hinv := catTorusHomeomorph_catEigenCovering_inv (0, v)
    simp only [mul_zero] at hinv
    rw [catTorusHomeomorph_add, catTorusHomeomorph.apply_symm_apply, hinv]

end Eigenfoliations

section LiftedVariationsAndMeasures

/-- Eigencoordinate vertical variations `|(Γ 1).2 - (Γ 0).2|` of continuous lifted paths
`Γ : C(unitInterval, ℝ × ℝ)` projecting into `J ⊆ UnitAddCircle × UnitAddCircle`. -/
@[expose]
def catStableLiftVariations (J : Set (UnitAddCircle × UnitAddCircle)) : Set ℝ :=
  {r | ∃ Γ : C(unitInterval, ℝ × ℝ), Set.range Γ ⊆ catEigenCovering ⁻¹' J ∧
    r = |(Γ 1).2 - (Γ 0).2|}

/-- Definitional equation for `catStableLiftVariations`. -/
theorem catStableLiftVariations_def (J : Set (UnitAddCircle × UnitAddCircle)) :
    catStableLiftVariations J = {r | ∃ Γ : C(unitInterval, ℝ × ℝ),
      Set.range Γ ⊆ catEigenCovering ⁻¹' J ∧ r = |(Γ 1).2 - (Γ 0).2|} := rfl

/-- Stable transverse measure functional `μ^s_cat(J) := sSup (catStableLiftVariations J)` on
`UnitAddCircle × UnitAddCircle`. -/
@[expose]
noncomputable def catStableMeasure (J : Set (UnitAddCircle × UnitAddCircle)) : ℝ :=
  sSup (catStableLiftVariations J)

/-- Definitional equation for `catStableMeasure`. -/
theorem catStableMeasure_def (J : Set (UnitAddCircle × UnitAddCircle)) :
    catStableMeasure J = sSup (catStableLiftVariations J) := rfl

/-- Eigencoordinate horizontal variations `|(Γ 1).1 - (Γ 0).1|` of continuous lifted paths
`Γ : C(unitInterval, ℝ × ℝ)` projecting into `J ⊆ UnitAddCircle × UnitAddCircle`. -/
@[expose]
def catUnstableLiftVariations (J : Set (UnitAddCircle × UnitAddCircle)) : Set ℝ :=
  {r | ∃ Γ : C(unitInterval, ℝ × ℝ), Set.range Γ ⊆ catEigenCovering ⁻¹' J ∧
    r = |(Γ 1).1 - (Γ 0).1|}

/-- Definitional equation for `catUnstableLiftVariations`. -/
theorem catUnstableLiftVariations_def (J : Set (UnitAddCircle × UnitAddCircle)) :
    catUnstableLiftVariations J = {r | ∃ Γ : C(unitInterval, ℝ × ℝ),
      Set.range Γ ⊆ catEigenCovering ⁻¹' J ∧ r = |(Γ 1).1 - (Γ 0).1|} := rfl

/-- Unstable transverse measure functional `μ^u_cat(J) := sSup (catUnstableLiftVariations J)` on
`UnitAddCircle × UnitAddCircle`. -/
@[expose]
noncomputable def catUnstableMeasure (J : Set (UnitAddCircle × UnitAddCircle)) : ℝ :=
  sSup (catUnstableLiftVariations J)

/-- Definitional equation for `catUnstableMeasure`. -/
theorem catUnstableMeasure_def (J : Set (UnitAddCircle × UnitAddCircle)) :
    catUnstableMeasure J = sSup (catUnstableLiftVariations J) := rfl

/-- `catQuarterTurn` intertwines `catStableLiftVariations` and `catUnstableLiftVariations`. -/
theorem catStableLiftVariations_quarterTurn (J : Set (UnitAddCircle × UnitAddCircle)) :
    catStableLiftVariations (catQuarterTurn ⁻¹' J) = catUnstableLiftVariations J := by
  let rot : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p ↦ (-p.2, p.1), continuous_snd.neg.prodMk continuous_fst⟩
  let rotInv : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p ↦ (p.2, -p.1), continuous_snd.prodMk continuous_fst.neg⟩
  ext r
  simp only [catStableLiftVariations_def, catUnstableLiftVariations_def, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨Γ, hΓ, rfl⟩
    refine ⟨rot.comp Γ, ?_, by dsimp [rot]; rw [← neg_sub', abs_neg]⟩
    rintro _ ⟨t, rfl⟩
    have ht : catQuarterTurn (catEigenCovering (Γ t)) ∈ J := hΓ ⟨t, rfl⟩
    rwa [← catEigenCovering_quarterTurn] at ht
  · rintro ⟨Γ, hΓ, rfl⟩
    refine ⟨rotInv.comp Γ, ?_, by dsimp [rotInv]; rw [← neg_sub', abs_neg]⟩
    rintro _ ⟨t, rfl⟩
    have ht : catEigenCovering (Γ t) ∈ J := hΓ ⟨t, rfl⟩
    have hproj : catQuarterTurn (catEigenCovering ((rotInv.comp Γ) t)) =
        catEigenCovering (Γ t) := by
      rw [← catEigenCovering_quarterTurn]; dsimp [rotInv]; simp
    simpa only [Set.mem_preimage, hproj] using ht

private lemma catLattice_countable :
    ({x : ℝ | ∃ m n : ℤ, x = m - φ * n ∨ x = φ * m + n}).Countable := by
  have h1 : (Set.range fun mn : ℤ × ℤ ↦ (mn.1 : ℝ) - φ * mn.2).Countable := Set.countable_range _
  have h2 : (Set.range fun mn : ℤ × ℤ ↦ φ * mn.1 + mn.2).Countable := Set.countable_range _
  refine (h1.union h2).mono ?_
  rintro x ⟨m, n, rfl | rfl⟩
  · exact Or.inl ⟨(m, n), rfl⟩
  · exact Or.inr ⟨(m, n), rfl⟩

private lemma subsingleton_of_continuous_mem_countable_shift {S : Set ℝ} (hS : S.Countable)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hmem : ∀ x₁ x₂ : X, f x₁ - f x₂ ∈ S) (x₁ x₂ : X) : f x₁ = f x₂ :=
  (hS.image (fun v ↦ v + f x₂)).isTotallyDisconnected (f '' Set.univ)
    (by rintro _ ⟨x, _, rfl⟩; exact ⟨f x - f x₂, hmem x x₂, sub_add_cancel _ _⟩)
    (isPreconnected_univ.image f hf.continuousOn) ⟨x₁, trivial, rfl⟩ ⟨x₂, trivial, rfl⟩

/-- Path lifting along `catEigenCovering` on `unitInterval`. -/
theorem exists_catEigenCovering_lift_path
    (γ : C(unitInterval, UnitAddCircle × UnitAddCircle)) (p₀ : ℝ × ℝ)
    (hp₀ : catEigenCovering p₀ = γ 0) :
    ∃ Γ : C(unitInterval, ℝ × ℝ), Γ 0 = p₀ ∧ ∀ t, catEigenCovering (Γ t) = γ t := by
  have hcov : IsCoveringMap (QuotientAddGroup.mk : ℝ → UnitAddCircle) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let u₀ := catEigenHomeomorph.symm p₀
  have hu₁ : ((ContinuousMap.fst : C(UnitAddCircle × UnitAddCircle, UnitAddCircle)).comp γ) 0 =
      QuotientAddGroup.mk u₀.1 := (congr_arg Prod.fst hp₀).symm
  have hu₂ : ((ContinuousMap.snd : C(UnitAddCircle × UnitAddCircle, UnitAddCircle)).comp γ) 0 =
      QuotientAddGroup.mk u₀.2 := (congr_arg Prod.snd hp₀).symm
  obtain ⟨γ₁, hγ₁_eq, hγ₁_0⟩ := hcov.exists_path_lifts _ u₀.1 hu₁
  obtain ⟨γ₂, hγ₂_eq, hγ₂_0⟩ := hcov.exists_path_lifts _ u₀.2 hu₂
  let e : C(ℝ × ℝ, ℝ × ℝ) := ⟨catEigenHomeomorph, catEigenHomeomorph.continuous⟩
  refine ⟨e.comp (γ₁.prodMk γ₂), ?_, fun t ↦ ?_⟩
  · change catEigenHomeomorph (γ₁ 0, γ₂ 0) = p₀
    rw [hγ₁_0, hγ₂_0]
    exact catEigenHomeomorph.apply_symm_apply p₀
  · change catEigenCovering (catEigenHomeomorph (γ₁ t, γ₂ t)) = γ t
    rw [catEigenCovering_catEigenHomeomorph]
    exact Prod.ext (congr_fun hγ₁_eq t) (congr_fun hγ₂_eq t)

private lemma exists_catEigenCovering_lift_homotopy
    (H : C(unitInterval × unitInterval, UnitAddCircle × UnitAddCircle))
    (f₀ : C(unitInterval, ℝ × ℝ)) (hf₀ : ∀ s, catEigenCovering (f₀ s) = H (0, s)) :
    ∃ Η : C(unitInterval × unitInterval, ℝ × ℝ),
      (∀ s, Η (0, s) = f₀ s) ∧ ∀ ts, catEigenCovering (Η ts) = H ts := by
  have hcov : IsCoveringMap (QuotientAddGroup.mk : ℝ → UnitAddCircle) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let eSymm : C(ℝ × ℝ, ℝ × ℝ) := ⟨catEigenHomeomorph.symm, catEigenHomeomorph.symm.continuous⟩
  let g₀ : C(unitInterval, ℝ × ℝ) := eSymm.comp f₀
  have hg₁ : ∀ s : unitInterval,
      ((ContinuousMap.fst : C(UnitAddCircle × UnitAddCircle, UnitAddCircle)).comp H) (0, s) =
        QuotientAddGroup.mk ((ContinuousMap.fst.comp g₀) s) :=
    fun s ↦ (congr_arg Prod.fst (hf₀ s)).symm
  have hg₂ : ∀ s : unitInterval,
      ((ContinuousMap.snd : C(UnitAddCircle × UnitAddCircle, UnitAddCircle)).comp H) (0, s) =
        QuotientAddGroup.mk ((ContinuousMap.snd.comp g₀) s) :=
    fun s ↦ (congr_arg Prod.snd (hf₀ s)).symm
  let Η₁ := hcov.liftHomotopy _ (ContinuousMap.fst.comp g₀) hg₁
  let Η₂ := hcov.liftHomotopy _ (ContinuousMap.snd.comp g₀) hg₂
  let e : C(ℝ × ℝ, ℝ × ℝ) := ⟨catEigenHomeomorph, catEigenHomeomorph.continuous⟩
  refine ⟨e.comp (Η₁.prodMk Η₂), fun s ↦ ?_, fun ts ↦ ?_⟩
  · have h1 : Η₁ (0, s) = (catEigenHomeomorph.symm (f₀ s)).1 :=
      hcov.liftHomotopy_zero _ (ContinuousMap.fst.comp g₀) hg₁ s
    have h2 : Η₂ (0, s) = (catEigenHomeomorph.symm (f₀ s)).2 :=
      hcov.liftHomotopy_zero _ (ContinuousMap.snd.comp g₀) hg₂ s
    change catEigenHomeomorph (Η₁ (0, s), Η₂ (0, s)) = f₀ s
    rw [h1, h2]
    exact catEigenHomeomorph.apply_symm_apply (f₀ s)
  · have h1 := congr_fun (hcov.liftHomotopy_lifts _ (ContinuousMap.fst.comp g₀) hg₁) ts
    have h2 := congr_fun (hcov.liftHomotopy_lifts _ (ContinuousMap.snd.comp g₀) hg₂) ts
    change catEigenCovering (catEigenHomeomorph (Η₁ ts, Η₂ ts)) = H ts
    rw [catEigenCovering_catEigenHomeomorph]
    exact Prod.ext h1 h2

private lemma catEigenCovering_lift_sub_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Γ₁ Γ₂ : C(X, ℝ × ℝ)} (hproj : ∀ t : X, catEigenCovering (Γ₁ t) = catEigenCovering (Γ₂ t))
    (t₀ t : X) : Γ₂ t - Γ₁ t = Γ₂ t₀ - Γ₁ t₀ := by
  let S : Set ℝ := {x : ℝ | ∃ m n : ℤ, x = m - φ * n ∨ x = φ * m + n}
  have hmem : ∀ t₁ t₂ : X, catEigenCovering (Γ₁ t₁ + (Γ₂ t₂ - Γ₁ t₂)) = catEigenCovering (Γ₂ t₁) :=
    fun t₁ t₂ ↦ by rw [catEigenCovering_add, catEigenCovering_sub, hproj t₁, hproj t₂]; abel
  have hmem1 : ∀ t₁ t₂ : X, ((Γ₂ t₁ - Γ₁ t₁).1 - (Γ₂ t₂ - Γ₁ t₂).1) ∈ S := fun t₁ t₂ ↦ by
    obtain ⟨m, n, hx, _⟩ := (catEigenCovering_eq_iff _ _).mp (hmem t₁ t₂)
    exact ⟨m, n, Or.inl (by dsimp at hx ⊢; linarith)⟩
  have hmem2 : ∀ t₁ t₂ : X, ((Γ₂ t₁ - Γ₁ t₁).2 - (Γ₂ t₂ - Γ₁ t₂).2) ∈ S := fun t₁ t₂ ↦ by
    obtain ⟨m, n, _, hy⟩ := (catEigenCovering_eq_iff _ _).mp (hmem t₁ t₂)
    exact ⟨m, n, Or.inr (by dsimp at hy ⊢; linarith)⟩
  exact Prod.ext
    (subsingleton_of_continuous_mem_countable_shift catLattice_countable
      (continuous_fst.comp (Γ₂.continuous.sub Γ₁.continuous)) hmem1 t t₀)
    (subsingleton_of_continuous_mem_countable_shift catLattice_countable
      (continuous_snd.comp (Γ₂.continuous.sub Γ₁.continuous)) hmem2 t t₀)

/-- On any preconnected parameter space `X`, any continuous lift `Γ : C(X, ℝ × ℝ)` into a single
leaf of `catStableFoliation` has constant second eigencoordinate. -/
theorem snd_const_of_mem_catStableLeaf {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Γ : C(X, ℝ × ℝ)} {z : UnitAddCircle × UnitAddCircle}
    (hΓ : ∀ t : X, catEigenCovering (Γ t) ∈ catStableFoliation.leaf z) (t₀ t : X) :
    (Γ t).2 = (Γ t₀).2 := by
  refine subsingleton_of_continuous_mem_countable_shift catLattice_countable
    (continuous_snd.comp Γ.continuous) (fun t₁ t₂ ↦ ?_) t t₀
  obtain ⟨u₁, hu₁⟩ := hΓ t₁; obtain ⟨u₂, hu₂⟩ := hΓ t₂
  have heq : catEigenCovering (Γ t₂ + (u₁ - u₂, 0)) = catEigenCovering (Γ t₁) := by
    rw [catEigenCovering_add, hu₁, hu₂, add_assoc, ← catEigenCovering_add]
    congr 2; ext <;> dsimp <;> ring
  obtain ⟨m, n, _, hy⟩ := (catEigenCovering_eq_iff _ _).mp heq
  exact ⟨m, n, Or.inr (by dsimp at hy ⊢; linarith)⟩

/-- Every subset `J` of a single stable leaf has `catStableMeasure J = 0`. -/
theorem catStableMeasure_eq_zero_of_subset_leaf {J : Set (UnitAddCircle × UnitAddCircle)}
    {z : UnitAddCircle × UnitAddCircle} (hJ : J ⊆ catStableFoliation.leaf z) :
    catStableMeasure J = 0 := by
  rw [catStableMeasure_def]
  refine le_antisymm (Real.sSup_nonpos fun _ ⟨Γ, hΓ, hr⟩ ↦ ?_)
    (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _)
  have hc := snd_const_of_mem_catStableLeaf (fun t ↦ hJ (hΓ ⟨t, rfl⟩)) 0 1
  simp [hr, hc]

/-- Every subset `J` of a single unstable leaf has `catUnstableMeasure J = 0`. -/
theorem catUnstableMeasure_eq_zero_of_subset_leaf {J : Set (UnitAddCircle × UnitAddCircle)}
    {z : UnitAddCircle × UnitAddCircle} (hJ : J ⊆ catUnstableFoliation.leaf z) :
    catUnstableMeasure J = 0 := by
  rw [catUnstableMeasure_def, ← catStableLiftVariations_quarterTurn, ← catStableMeasure_def]
  refine catStableMeasure_eq_zero_of_subset_leaf (z := catQuarterTurn.symm z) fun w hw ↦ ?_
  have hw' : catQuarterTurn w ∈ catUnstableFoliation.leaf z := hJ hw
  rw [← map_catQuarterTurn_catStableFoliation] at hw'
  rcases hw' with ⟨y, hy, hy_eq⟩
  rwa [catQuarterTurn.injective hy_eq] at hy

private lemma abs_sub_le_end_of_continuous_injective {g : unitInterval → ℝ} (hg : Continuous g)
    (hinj : Function.Injective g) (s₀ s₁ : unitInterval) :
    |g s₁ - g s₀| ≤ |g 1 - g 0| := by
  let gr : ℝ → ℝ := fun t ↦ g (Set.projIcc 0 1 zero_le_one t)
  have hgr_arc : IsTopologicalArc gr (gr '' Set.Icc 0 1) :=
    ⟨(hg.comp continuous_projIcc).continuousOn, fun a ha b hb hab ↦ by
      have heq := congr_arg Subtype.val (hinj hab)
      rwa [Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb] at heq, rfl⟩
  have himg : gr '' Set.Icc 0 1 = Set.uIcc (g 0) (g 1) := by
    simpa [gr, Set.projIcc_left, Set.projIcc_right] using hgr_arc.real_image_eq_uIcc
  have hs₀ : g s₀ ∈ Set.uIcc (g 0) (g 1) :=
    himg ▸ ⟨s₀.1, s₀.2, by simp [gr, Set.projIcc_of_mem zero_le_one s₀.2]⟩
  have hs₁ : g s₁ ∈ Set.uIcc (g 0) (g 1) :=
    himg ▸ ⟨s₁.1, s₁.2, by simp [gr, Set.projIcc_of_mem zero_le_one s₁.2]⟩
  rcases le_total (g 0) (g 1) with h | h
  · rw [Set.uIcc_of_le h] at hs₀ hs₁
    exact abs_le.mpr ⟨by linarith [abs_of_nonneg (sub_nonneg.mpr h), hs₀.2, hs₁.1],
      by linarith [abs_of_nonneg (sub_nonneg.mpr h), hs₀.1, hs₁.2]⟩
  · rw [Set.uIcc_of_ge h] at hs₀ hs₁
    exact abs_le.mpr ⟨by linarith [abs_of_nonpos (sub_nonpos.mpr h), hs₀.2, hs₁.1],
      by linarith [abs_of_nonpos (sub_nonpos.mpr h), hs₀.1, hs₁.2]⟩

/-- For any curve `γ : ℝ → UnitAddCircle × UnitAddCircle` injective on `[0, 1]` with a continuous
lift `Γ : C(unitInterval, ℝ × ℝ)` whose second coordinate `t ↦ (Γ t).2` is injective,
`catStableMeasure (γ '' Set.Icc 0 1) = |(Γ 1).2 - (Γ 0).2|`. -/
theorem catStableMeasure_image_eq_of_injective_snd {γ : ℝ → UnitAddCircle × UnitAddCircle}
    (hinj : Set.InjOn γ (Set.Icc 0 1)) {Γ : C(unitInterval, ℝ × ℝ)}
    (hΓ : ∀ t : unitInterval, catEigenCovering (Γ t) = γ t.1)
    (hinj_snd : Function.Injective (fun t : unitInterval ↦ (Γ t).2)) :
    catStableMeasure (γ '' Set.Icc 0 1) = |(Γ 1).2 - (Γ 0).2| := by
  let f_to : unitInterval → γ '' Set.Icc 0 1 := fun t ↦ ⟨γ t.1, t.1, t.2, rfl⟩
  let eqv : unitInterval ≃ γ '' Set.Icc 0 1 :=
    { toFun := f_to
      invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
      left_inv := fun t ↦ Subtype.ext
        (hinj (f_to t).2.choose_spec.1 t.2 (f_to t).2.choose_spec.2)
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec.2 }
  have hcont_to : Continuous eqv :=
    ((continuous_catEigenCovering.comp Γ.continuous).congr hΓ).subtype_mk fun t ↦ ⟨t.1, t.2, rfl⟩
  let homeo : unitInterval ≃ₜ γ '' Set.Icc 0 1 := hcont_to.homeoOfEquivCompactToT2
  have h_le : ∀ r ∈ catStableLiftVariations (γ '' Set.Icc 0 1), r ≤ |(Γ 1).2 - (Γ 0).2| := by
    rintro _ ⟨Η, hΗ, rfl⟩
    let σ : C(unitInterval, unitInterval) :=
      ⟨fun s ↦ homeo.symm ⟨catEigenCovering (Η s), hΗ ⟨s, rfl⟩⟩,
        homeo.symm.continuous.comp
          ((continuous_catEigenCovering.comp Η.continuous).subtype_mk fun s ↦ hΗ ⟨s, rfl⟩)⟩
    have hproj : ∀ s, catEigenCovering ((Γ.comp σ) s) = catEigenCovering (Η s) := fun s ↦
      (hΓ (σ s)).trans (congr_arg Subtype.val
        (homeo.apply_symm_apply ⟨catEigenCovering (Η s), hΗ ⟨s, rfl⟩⟩))
    have hdiff1 := congr_arg Prod.snd (catEigenCovering_lift_sub_const hproj 0 1)
    dsimp at hdiff1
    have heq_sub : (Η 1).2 - (Η 0).2 = (Γ (σ 1)).2 - (Γ (σ 0)).2 := by linarith
    rw [heq_sub]
    exact abs_sub_le_end_of_continuous_injective
      (continuous_snd.comp Γ.continuous) hinj_snd (σ 0) (σ 1)
  have hmem_self : |(Γ 1).2 - (Γ 0).2| ∈ catStableLiftVariations (γ '' Set.Icc 0 1) :=
    ⟨Γ, by rintro _ ⟨t, rfl⟩; exact ⟨t.1, t.2, (hΓ t).symm⟩, rfl⟩
  rw [catStableMeasure_def]
  exact le_antisymm (csSup_le ⟨_, hmem_self⟩ h_le) (le_csSup ⟨_, h_le⟩ hmem_self)

private lemma injective_snd_of_isTransverseArc_catStable {γ : ℝ → UnitAddCircle × UnitAddCircle}
    (hγ : catStableFoliation.IsTransverseArc γ) {Γ : C(unitInterval, ℝ × ℝ)}
    (hΓ : ∀ t : unitInterval, catEigenCovering (Γ t) = γ t.1) :
    Function.Injective (fun t : unitInterval ↦ (Γ t).2) := by
  let gr : ℝ → ℝ := fun s ↦ (Γ (Set.projIcc 0 1 zero_le_one s)).2
  have hgr_cont : ContinuousOn gr (Set.Icc 0 1) :=
    (continuous_snd.comp (Γ.continuous.comp continuous_projIcc)).continuousOn
  have hgr_inj : Set.InjOn gr (Set.Icc 0 1) := by
    refine injOn_Icc_of_locally_injOn hgr_cont fun t ht ↦ ?_
    obtain ⟨U, hU, δ, hδ, hsub, hinj⟩ := hγ.local_plaque_injOn ht
    let tI : unitInterval := ⟨t, ht⟩
    have hmemU : catEigenCovering (Γ tI) ∈ U := by
      rw [hΓ tI]; exact hsub ⟨t, ⟨ht, ⟨by linarith, by linarith⟩⟩, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_catEigenCovering)
      (Γ tI) hmemU
    obtain ⟨δ', hδ', hmap⟩ := Metric.continuousAt_iff.mp
      (Γ.continuous.comp continuous_projIcc).continuousAt ε hε
    refine ⟨min δ δ', lt_min hδ hδ', fun s₁ hs₁ s₂ hs₂ heq ↦ hinj
      ⟨hs₁.1, ⟨by linarith [hs₁.2.1, min_le_left δ δ'], by linarith [hs₁.2.2, min_le_left δ δ']⟩⟩
      ⟨hs₂.1, ⟨by linarith [hs₂.2.1, min_le_left δ δ'], by linarith [hs₂.2.2, min_le_left δ δ']⟩⟩
      ?_⟩
    let p₁ := Γ (Set.projIcc 0 1 zero_le_one s₁)
    let p₂ := Γ (Set.projIcc 0 1 zero_le_one s₂)
    have hp2_eq : p₁.2 = p₂.2 := heq
    have hb₁ : p₁ ∈ Metric.ball (Γ tI) ε := by
      have hd : dist s₁ t < δ' := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs₁.2.1, min_le_right δ δ'], by linarith [hs₁.2.2, min_le_right δ δ']⟩
      have hpt : Set.projIcc 0 1 zero_le_one t = tI := Set.projIcc_of_mem zero_le_one ht
      simpa [p₁, hpt] using hmap hd
    have hb₂ : p₂ ∈ Metric.ball (Γ tI) ε := by
      have hd : dist s₂ t < δ' := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs₂.2.1, min_le_right δ δ'], by linarith [hs₂.2.2, min_le_right δ δ']⟩
      have hpt : Set.projIcc 0 1 zero_le_one t = tI := Set.projIcc_of_mem zero_le_one ht
      simpa [p₂, hpt] using hmap hd
    have hγ₁ : catEigenCovering p₁ = γ s₁ := by
      simpa [p₁, Set.projIcc_of_mem zero_le_one hs₁.1] using hΓ ⟨s₁, hs₁.1⟩
    have hγ₂ : catEigenCovering p₂ = γ s₂ := by
      simpa [p₂, Set.projIcc_of_mem zero_le_one hs₂.1] using hΓ ⟨s₂, hs₂.1⟩
    let seg : ℝ → UnitAddCircle × UnitAddCircle :=
      fun u ↦ catEigenCovering ((1 - u) * p₂.1 + u * p₁.1, p₂.2)
    have hseg_pre : IsPreconnected (seg '' Set.Icc 0 1) := isPreconnected_Icc.image seg
      (continuous_catEigenCovering.comp
        ((((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).prodMk continuous_const)).continuousOn
    have hseg_sub : seg '' Set.Icc 0 1 ⊆ catStableFoliation.leaf (γ s₂) ∩ U := by
      rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨⟨u * (p₁.1 - p₂.1), ?_⟩, hball ?_⟩
      · dsimp [seg]
        rw [← hγ₂, ← catEigenCovering_add]
        congr 1; ext <;> dsimp <;> ring
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hb₁ hb₂ ⊢
        refine ⟨?_, hb₂.2⟩
        rw [abs_lt] at hb₁ hb₂ ⊢; dsimp
        rcases eq_or_lt_of_le hu0 with rfl | hu0_pos
        · exact ⟨by simpa using hb₂.1.1, by simpa using hb₂.1.2⟩
        · exact ⟨by nlinarith [mul_lt_mul_of_pos_left hb₁.1.1 hu0_pos,
            mul_le_mul_of_nonneg_left hb₂.1.1.le (sub_nonneg.mpr hu1)],
          by nlinarith [mul_lt_mul_of_pos_left hb₁.1.2 hu0_pos,
            mul_le_mul_of_nonneg_left hb₂.1.2.le (sub_nonneg.mpr hu1)]⟩
    have h0_mem : seg 0 = γ s₂ := by dsimp [seg]; simp [hγ₂]
    have h1_mem : seg 1 = γ s₁ := by dsimp [seg]; simp [← hp2_eq, hγ₁]
    have hlf : catStableFoliation.leaf (γ s₁) = catStableFoliation.leaf (γ s₂) :=
      catStableFoliation.leaf_eq_of_mem (h1_mem ▸ (hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩).1)
    have hmem : γ s₁ ∈ catStableFoliation.plaqueComponent U (γ s₂) := by
      rw [catStableFoliation.plaqueComponent_def]
      exact hseg_pre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, h0_mem⟩ hseg_sub
        ⟨1, ⟨zero_le_one, le_rfl⟩, h1_mem⟩
    simp only [catStableFoliation.plaqueComponent_def, hlf] at hmem ⊢
    exact (connectedComponentIn_eq hmem).symm
  intro t₁ t₂ heq
  apply Subtype.ext
  refine hgr_inj t₁.2 t₂.2 ?_
  simpa [gr, Set.projIcc_of_mem zero_le_one t₁.2, Set.projIcc_of_mem zero_le_one t₂.2] using heq

/-- Stable measured eigenfoliation `(F^s_cat, μ^s_cat)` on `UnitAddCircle × UnitAddCircle` for
Arnold's cat map. -/
@[expose]
noncomputable def catStableMeasuredFoliation :
    MeasuredFoliation (UnitAddCircle × UnitAddCircle) where
  toSingularFoliation := catStableFoliation
  measure := catStableMeasure
  measure_nonneg J := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  measure_empty :=
    catStableMeasure_eq_zero_of_subset_leaf (Set.empty_subset (catStableFoliation.leaf 0))
  measure_singleton z :=
    catStableMeasure_eq_zero_of_subset_leaf
      (Set.singleton_subset_iff.mpr (catStableFoliation.mem_leaf_self z))
  measure_transverse_pos {γ} hγ := by
    let γc : C(unitInterval, UnitAddCircle × UnitAddCircle) :=
      ⟨fun t ↦ γ t.1, hγ.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    obtain ⟨p₀, hp₀⟩ := surjective_catEigenCovering (γc 0)
    obtain ⟨Γ, _, hΓ⟩ := exists_catEigenCovering_lift_path γc p₀ hp₀
    have hinj := injective_snd_of_isTransverseArc_catStable hγ hΓ
    rw [catStableMeasure_image_eq_of_injective_snd hγ.injOn hΓ hinj]
    exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ one_ne_zero (congr_arg Subtype.val (hinj heq)))
  measure_splitArc {γ t} hγ ht := by
    let γc : C(unitInterval, UnitAddCircle × UnitAddCircle) :=
      ⟨fun s ↦ γ s.1, hγ.continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
    obtain ⟨p₀, hp₀⟩ := surjective_catEigenCovering (γc 0)
    obtain ⟨Γ, _, hΓ⟩ := exists_catEigenCovering_lift_path γc p₀ hp₀
    have hinj := injective_snd_of_isTransverseArc_catStable hγ hΓ
    let tI : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
    let αL : C(unitInterval, unitInterval) :=
      ⟨fun s ↦ ⟨t * s.1, mul_nonneg ht.1.le s.2.1, by nlinarith [ht.1.le, ht.2.le, s.2.1, s.2.2]⟩,
        (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
    let αR : C(unitInterval, unitInterval) :=
      ⟨fun s ↦ ⟨t + (1 - t) * s.1, by nlinarith [ht.1.le, ht.2.le, s.2.1],
        by nlinarith [ht.1.le, ht.2.le, s.2.2]⟩,
        (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩
    have hγL := hγ.splitArcLeft ht
    have hγR := hγ.splitArcRight ht
    have hΓL : ∀ s : unitInterval, catEigenCovering ((Γ.comp αL) s) = splitArcLeft t γ s.1 :=
      fun s ↦ hΓ (αL s)
    have hΓR : ∀ s : unitInterval, catEigenCovering ((Γ.comp αR) s) = splitArcRight t γ s.1 :=
      fun s ↦ hΓ (αR s)
    rw [catStableMeasure_image_eq_of_injective_snd hγ.injOn hΓ hinj,
      catStableMeasure_image_eq_of_injective_snd hγL.injOn hΓL
        (injective_snd_of_isTransverseArc_catStable hγL hΓL),
      catStableMeasure_image_eq_of_injective_snd hγR.injOn hΓR
        (injective_snd_of_isTransverseArc_catStable hγR hΓR)]
    have hαL0 : αL 0 = 0 := Subtype.ext (mul_zero t)
    have hαL1 : αL 1 = tI := Subtype.ext (mul_one t)
    have hαR0 : αR 0 = tI := Subtype.ext (by dsimp [αR, tI]; ring)
    have hαR1 : αR 1 = 1 := Subtype.ext (by dsimp [αR]; ring)
    simp only [ContinuousMap.comp_apply, hαL0, hαL1, hαR0, hαR1]
    let gr : ℝ → ℝ := fun u ↦ (Γ (Set.projIcc 0 1 zero_le_one u)).2
    have hgr_arc : IsTopologicalArc gr (gr '' Set.Icc 0 1) :=
      ⟨(continuous_snd.comp (Γ.continuous.comp continuous_projIcc)).continuousOn,
        fun a ha b hb hab ↦ by
          have heq := congr_arg Subtype.val (hinj hab)
          rwa [Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb] at heq, rfl⟩
    have hmem : (Γ tI).2 ∈ Set.uIcc (Γ 0).2 (Γ 1).2 := by
      have himg : gr '' Set.Icc 0 1 = Set.uIcc (Γ 0).2 (Γ 1).2 := by
        simpa [gr, Set.projIcc_left, Set.projIcc_right] using hgr_arc.real_image_eq_uIcc
      exact himg ▸ ⟨t, ⟨ht.1.le, ht.2.le⟩,
        by simp [gr, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩, tI]⟩
    rcases le_total (Γ 0).2 (Γ 1).2 with hle | hge
    · rw [Set.uIcc_of_le hle] at hmem
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hmem.1),
        abs_of_nonneg (sub_nonneg.mpr hmem.2)]; ring
    · rw [Set.uIcc_of_ge hge] at hmem
      rw [abs_of_nonpos (sub_nonpos.mpr hge), abs_of_nonpos (sub_nonpos.mpr hmem.2),
        abs_of_nonpos (sub_nonpos.mpr hmem.1)]; ring
  measure_leafIsotopic {α β} hiso := by
    rcases hiso with ⟨H, hH⟩
    have hα := hH.isTransverseArc_left
    have hβ := hH.isTransverseArc_right
    let Hc : C(unitInterval × unitInterval, UnitAddCircle × UnitAddCircle) :=
      ⟨fun ts ↦ H (ts.2.1, ts.1.1),
        hH.continuousOn.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst)) fun ts ↦ ⟨ts.2.2, ts.1.2⟩⟩
    let αc : C(unitInterval, UnitAddCircle × UnitAddCircle) :=
      ⟨fun s ↦ α s.1, hα.continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
    obtain ⟨p₀, hp₀⟩ := surjective_catEigenCovering (αc 0)
    obtain ⟨Γα, _, hΓα⟩ := exists_catEigenCovering_lift_path αc p₀ hp₀
    obtain ⟨Η, hΗ0, hΗ⟩ := exists_catEigenCovering_lift_homotopy Hc Γα
      fun s ↦ (hΓα s).trans (hH.apply_zero s.2).symm
    let Γβ : C(unitInterval, ℝ × ℝ) :=
      ⟨fun s ↦ Η (1, s), Η.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hΓβ : ∀ s : unitInterval, catEigenCovering (Γβ s) = β s.1 :=
      fun s ↦ (hΗ (1, s)).trans (hH.apply_one s.2)
    have hend0 : (Η (1, 0)).2 = (Η (0, 0)).2 :=
      snd_const_of_mem_catStableLeaf
        (Γ := ⟨fun t ↦ Η (t, 0), Η.continuous.comp (continuous_id.prodMk continuous_const)⟩)
        (fun t ↦ by dsimp; rw [hΗ (t, 0)]; exact hH.zero_mem_leaf t.2) 0 1
    have hend1 : (Η (1, 1)).2 = (Η (0, 1)).2 :=
      snd_const_of_mem_catStableLeaf
        (Γ := ⟨fun t ↦ Η (t, 1), Η.continuous.comp (continuous_id.prodMk continuous_const)⟩)
        (fun t ↦ by dsimp; rw [hΗ (t, 1)]; exact hH.one_mem_leaf t.2) 0 1
    rw [catStableMeasure_image_eq_of_injective_snd hα.injOn hΓα
        (injective_snd_of_isTransverseArc_catStable hα hΓα),
      catStableMeasure_image_eq_of_injective_snd hβ.injOn hΓβ
        (injective_snd_of_isTransverseArc_catStable hβ hΓβ)]
    dsimp [Γβ]
    rw [hend0, hend1, hΗ0 0, hΗ0 1]

/-- The underlying singular foliation of `catStableMeasuredFoliation` is `catStableFoliation`. -/
@[simp, grind =] theorem catStableMeasuredFoliation_toSingularFoliation :
    catStableMeasuredFoliation.toSingularFoliation = catStableFoliation := rfl

/-- The transverse measure of `catStableMeasuredFoliation` on `J` is `catStableMeasure J`. -/
@[simp, grind =] theorem catStableMeasuredFoliation_measure
    (J : Set (UnitAddCircle × UnitAddCircle)) :
    catStableMeasuredFoliation.measure J = catStableMeasure J := rfl

/-- Unstable measured eigenfoliation `(F^u_cat, μ^u_cat)` on `UnitAddCircle × UnitAddCircle` for
Arnold's cat map. -/
@[expose]
noncomputable def catUnstableMeasuredFoliation :
    MeasuredFoliation (UnitAddCircle × UnitAddCircle) where
  toSingularFoliation := catUnstableFoliation
  measure := catUnstableMeasure
  measure_nonneg J := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  measure_empty :=
    catUnstableMeasure_eq_zero_of_subset_leaf (Set.empty_subset (catUnstableFoliation.leaf 0))
  measure_singleton z :=
    catUnstableMeasure_eq_zero_of_subset_leaf
      (Set.singleton_subset_iff.mpr (catUnstableFoliation.mem_leaf_self z))
  measure_transverse_pos {γ} hγ := by
    have hmap : (catStableMeasuredFoliation.map catQuarterTurn).measure (γ '' Set.Icc 0 1) =
        catUnstableMeasure (γ '' Set.Icc 0 1) := by
      rw [MeasuredFoliation.map_measure, catStableMeasuredFoliation_measure,
        catStableMeasure_def, catStableLiftVariations_quarterTurn, ← catUnstableMeasure_def]
    rw [← hmap]
    refine (catStableMeasuredFoliation.map catQuarterTurn).measure_transverse_pos ?_
    rwa [MeasuredFoliation.map_toSingularFoliation, catStableMeasuredFoliation_toSingularFoliation,
      map_catQuarterTurn_catStableFoliation]
  measure_splitArc {γ t} hγ ht := by
    have hmap (K : Set (UnitAddCircle × UnitAddCircle)) :
        catUnstableMeasure K = (catStableMeasuredFoliation.map catQuarterTurn).measure K := by
      rw [MeasuredFoliation.map_measure, catStableMeasuredFoliation_measure,
        catStableMeasure_def, catStableLiftVariations_quarterTurn, ← catUnstableMeasure_def]
    rw [hmap, hmap, hmap]
    refine (catStableMeasuredFoliation.map catQuarterTurn).measure_splitArc ?_ ht
    rwa [MeasuredFoliation.map_toSingularFoliation, catStableMeasuredFoliation_toSingularFoliation,
      map_catQuarterTurn_catStableFoliation]
  measure_leafIsotopic {α β} hiso := by
    have hmap (K : Set (UnitAddCircle × UnitAddCircle)) :
        catUnstableMeasure K = (catStableMeasuredFoliation.map catQuarterTurn).measure K := by
      rw [MeasuredFoliation.map_measure, catStableMeasuredFoliation_measure,
        catStableMeasure_def, catStableLiftVariations_quarterTurn, ← catUnstableMeasure_def]
    rw [hmap, hmap]
    refine (catStableMeasuredFoliation.map catQuarterTurn).measure_leafIsotopic ?_
    rwa [MeasuredFoliation.map_toSingularFoliation, catStableMeasuredFoliation_toSingularFoliation,
      map_catQuarterTurn_catStableFoliation]

/-- The underlying singular foliation of `catUnstableMeasuredFoliation` is
`catUnstableFoliation`. -/
@[simp, grind =] theorem catUnstableMeasuredFoliation_toSingularFoliation :
    catUnstableMeasuredFoliation.toSingularFoliation = catUnstableFoliation := rfl

/-- The transverse measure of `catUnstableMeasuredFoliation` on `J` is `catUnstableMeasure J`. -/
@[simp, grind =] theorem catUnstableMeasuredFoliation_measure
    (J : Set (UnitAddCircle × UnitAddCircle)) :
    catUnstableMeasuredFoliation.measure J = catUnstableMeasure J := rfl

/-- `catQuarterTurn` pushes `catStableMeasuredFoliation` forward to
`catUnstableMeasuredFoliation`. -/
theorem map_catQuarterTurn_catStableMeasuredFoliation :
    catStableMeasuredFoliation.map catQuarterTurn = catUnstableMeasuredFoliation :=
  MeasuredFoliation.ext map_catQuarterTurn_catStableFoliation <| funext fun J ↦ by
    rw [MeasuredFoliation.map_measure, catStableMeasuredFoliation_measure,
      catUnstableMeasuredFoliation_measure, catStableMeasure_def, catUnstableMeasure_def,
      catStableLiftVariations_quarterTurn]

/-- Non-vacuity of `MeasuredFoliation (UnitAddCircle × UnitAddCircle)` witnessed by
`catStableMeasuredFoliation` and its double scaling. -/
scoped instance instNontrivialMeasuredFoliationUnitAddTorus :
    Nontrivial (MeasuredFoliation (UnitAddCircle × UnitAddCircle)) := by
  refine ⟨catStableMeasuredFoliation, catStableMeasuredFoliation.scale 2 zero_lt_two, fun heq ↦ ?_⟩
  let γ : ℝ → UnitAddCircle × UnitAddCircle := fun t ↦ catEigenCovering (0, t / 2)
  have hγ_inj : Set.InjOn γ (Set.Icc 0 1) := by
    intro s₁ ⟨hs₁0, hs₁1⟩ s₂ ⟨hs₂0, hs₂1⟩ h
    have hcov : Set.InjOn catEigenCovering ((fun t : ℝ ↦ ((0 : ℝ), t / 2)) '' Set.Icc 0 1) := by
      refine injOn_catEigenCovering_of_sub_le_one ?_
      rintro _ ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ _ ⟨t₂, ⟨ht₂0, ht₂1⟩, rfl⟩
      exact ⟨by simp, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hp := hcov ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩ ⟨s₂, ⟨hs₂0, hs₂1⟩, rfl⟩ h
    dsimp at hp
    linarith [congr_arg Prod.snd hp]
  let Γ : C(unitInterval, ℝ × ℝ) := ⟨fun t ↦ (0, t.1 / 2),
    continuous_const.prodMk (continuous_subtype_val.div_const 2)⟩
  have hm := catStableMeasure_image_eq_of_injective_snd hγ_inj (Γ := Γ) (fun _ ↦ rfl)
    (fun t₁ t₂ h ↦ Subtype.ext (by dsimp [Γ] at h; linarith))
  have h1 := congr_arg (fun M ↦ M.measure (γ '' Set.Icc 0 1)) heq
  simp only [MeasuredFoliation.scale_measure, catStableMeasuredFoliation_measure, hm, Γ,
    ContinuousMap.coe_mk] at h1
  norm_num at h1

end LiftedVariationsAndMeasures

end Dynamics
