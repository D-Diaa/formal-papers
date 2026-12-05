module

public import PaperLib.AlgebraicGeometry.Stability.AbelianSlope
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Harder–Narasimhan Uniqueness, Bridgeland Mass, Quadratic Support, and Marginal Walls

Full triangulated uniqueness of Harder–Narasimhan towers for a Bridgeland slicing, Bridgeland's
mass functional and heart collinearity semistability criterion, the Kontsevich–Soibelman quadratic
form equivalence for the norm support property, closedness and nowhere-denseness of determinant and
marginal stability walls, bounded-mass finiteness of active discrete lattice classes, and the
extended metric space `BridgelandStabilitySpace`.

## Main declarations

- `CategoryTheory.Triangulated.Slicing.tower_length_eq`,
  `CategoryTheory.Triangulated.Slicing.tower_phase_eq`,
  `CategoryTheory.Triangulated.Slicing.tower_grade_nonempty_iso`,
  `CategoryTheory.Triangulated.Slicing.tower_obj_nonempty_iso`: full triangulated uniqueness of
  Harder–Narasimhan tower lengths, phases, graded semistable pieces, and filtration vertices.
- `CategoryTheory.Triangulated.BridgelandPreStability.mass`,
  `CategoryTheory.Triangulated.BridgelandPreStability.mass_eq_sum_tower`,
  `CategoryTheory.Triangulated.BridgelandPreStability.norm_charge_le_mass`,
  `CategoryTheory.Triangulated.BridgelandPreStability.mass_eq_norm_charge_iff_slice`:
  Bridgeland mass functional, triangle inequality, shift invariance, and heart collinearity
  semistability equivalence.
- `CategoryTheory.Triangulated.BridgelandPreStability.IsKSQuadraticSupport`,
  `CategoryTheory.Triangulated.BridgelandPreStability.hasSupportProperty_iff_exists_ksQuadratic`,
  `CategoryTheory.Triangulated.determinantWall`, `CategoryTheory.Triangulated.marginalWall`,
  `CategoryTheory.Triangulated.mem_marginalWall_iff_bridgelandPhase_eq`,
  `CategoryTheory.Triangulated.isClosed_determinantWall`,
  `CategoryTheory.Triangulated.interior_determinantWall_eq_empty`,
  `CategoryTheory.Triangulated.isNowhereDense_determinantWall`,
  `CategoryTheory.Triangulated.isNowhereDense_marginalWall`,
  `CategoryTheory.Triangulated.finite_active_bounded_mass`,
  `CategoryTheory.Triangulated.BridgelandStabilitySpace`: Kontsevich–Soibelman quadratic support
  equivalence, nowhere-dense walls of marginal stability, bounded-mass discrete lattice finiteness,
  and the extended metric space structure on `BridgelandStabilitySpace`.
-/

@[expose] public section

open scoped ENNReal

namespace Complex
/-- Strict triangle inequality on `ℍ`: two points of `Complex.MemSemiClosedUpperHalfPlane` with
distinct Bridgeland phases satisfy `‖z + w‖ < ‖z‖ + ‖w‖`. -/
theorem norm_add_lt_of_bridgelandPhase_ne {z w : ℂ} (hz : z.MemSemiClosedUpperHalfPlane)
    (hw : w.MemSemiClosedUpperHalfPlane) (hne : z.bridgelandPhase ≠ w.bridgelandPhase) :
    ‖z + w‖ < ‖z‖ + ‖w‖ := by
  refine lt_of_le_of_ne (norm_add_le z w) fun heq ↦ hne ?_
  rcases Complex.norm_add_eq_iff.mp heq with rfl | rfl | harg
  exacts [(hz.ne_zero rfl).elim, (hw.ne_zero rfl).elim,
    by rw [bridgelandPhase_def, bridgelandPhase_def, harg]]
end Complex

namespace CategoryTheory.Triangulated
open Category Limits Preadditive Pretriangulated ZeroObject
universe w v u

/-! ### Full triangulated uniqueness of Harder–Narasimhan towers -/

section TowerUniqueness
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
private noncomputable def singleTower {slice : ℝ → ObjectProperty D} {E : D} {φ : ℝ}
    (hφ : slice φ E) (hE : ¬ IsZero E) : HarderNarasimhanTower slice E :=
  { length := 1, obj := fun i ↦ if i.1 = 0 then 0 else E, grade := fun _ ↦ E, phase := fun _ ↦ φ,
    isZero_zero := Limits.isZero_zero D, isoLast := Iso.refl E, grade_mem := fun _ ↦ hφ,
    phase_strictAnti := fun _ _ hij ↦ by omega, not_isZero_grade := fun _ ↦ hE, mor₁ := fun _ ↦ 0,
    mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E, mor₃ := fun _ ↦ 0,
    distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E }

private def prefixTowerAux {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (k : ℕ) (hk : k ≤ T.length) :
    HarderNarasimhanTower slice (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) :=
  { length := k, obj := fun j ↦ T.obj (Fin.castLE (Nat.succ_le_succ hk) j),
    grade := fun j ↦ T.grade (Fin.castLE hk j), phase := fun j ↦ T.phase (Fin.castLE hk j),
    isZero_zero := T.isZero_zero, isoLast := Iso.refl _,
    phase_strictAnti := fun _ _ hij ↦ T.phase_strictAnti (Fin.mk_lt_mk.mpr hij),
    grade_mem := fun j ↦ T.grade_mem (Fin.castLE hk j),
    not_isZero_grade := fun j ↦ T.not_isZero_grade (Fin.castLE hk j),
    mor₁ := fun j ↦ T.mor₁ (Fin.castLE hk j), mor₂ := fun j ↦ T.mor₂ (Fin.castLE hk j),
    mor₃ := fun j ↦ T.mor₃ (Fin.castLE hk j),
    distinguished := fun j ↦ T.distinguished (Fin.castLE hk j) }

private noncomputable def shiftTowerAux (P : Slicing D) {E : D}
    (T : HarderNarasimhanTower P.slice E) (n : ℤ) : HarderNarasimhanTower P.slice (E⟦n⟧) :=
  { length := T.length, obj := fun i ↦ (T.obj i)⟦n⟧, grade := fun i ↦ (T.grade i)⟦n⟧,
    phase := fun i ↦ T.phase i + n,
    isZero_zero := (CategoryTheory.shiftFunctor D n).map_isZero T.isZero_zero,
    isoLast := (CategoryTheory.shiftFunctor D n).mapIso T.isoLast,
    phase_strictAnti := fun _ _ hij ↦ by dsimp; linarith [T.phase_strictAnti hij],
    grade_mem := fun i ↦ (P.slice_shift n (T.phase i) (T.grade i)).mpr (T.grade_mem i),
    not_isZero_grade := fun i hZ ↦
      T.not_isZero_grade i (((CategoryTheory.shiftFunctor D (-n)).map_isZero hZ).of_iso
        ((shiftEquiv D n).unitIso.app (T.grade i))),
    mor₁ := fun i ↦ n.negOnePow • (T.mor₁ i)⟦n⟧',
    mor₂ := fun i ↦ n.negOnePow • (T.mor₂ i)⟦n⟧',
    mor₃ := fun i ↦
      n.negOnePow • (T.mor₃ i)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (T.obj i.castSucc),
    distinguished := fun i ↦ Triangle.shift_distinguished _ (T.distinguished i) n }

private lemma terminal_triangle_distinguished {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (hm : 0 < T.length) :
    let idx : Fin T.length := ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
    let hsucc : T.obj idx.succ = T.obj (Fin.last T.length) :=
      congr_arg T.obj (Fin.ext (by dsimp [idx]; omega))
    Triangle.mk (T.mor₁ idx ≫ eqToHom hsucc ≫ T.isoLast.hom)
      (T.isoLast.inv ≫ eqToHom hsucc.symm ≫ T.mor₂ idx) (T.mor₃ idx) ∈ distTriang D := by
  intro idx hsucc
  exact isomorphic_distinguished _ (T.distinguished idx) _
    (Triangle.isoMk _ _ (Iso.refl _) (T.isoLast.symm ≪≫ eqToIso hsucc.symm) (Iso.refl _)
      (by simp [assoc]) (by simp [assoc]) (by simp))
section IsTriangulated
variable [IsTriangulated D]
private lemma tower_uniqueness_all (P : Slicing D) :
    ∀ (m : ℕ) {E : D} (T₁ T₂ : HarderNarasimhanTower P.slice E), T₁.length = m →
      ∃ hlen : T₁.length = T₂.length,
        (∀ i : Fin T₁.length, T₁.phase i = T₂.phase (i.cast hlen)) ∧
        (∀ i : Fin T₁.length, Nonempty (T₁.grade i ≅ T₂.grade (i.cast hlen))) ∧
        (∀ k : Fin (T₁.length + 1),
          Nonempty (T₁.obj k ≅ T₂.obj (k.cast (congrArg (· + 1) hlen)))) := by
  intro m; induction m with
  | zero =>
    intro E T₁ T₂ hm
    have hE0 : IsZero E := by
      by_contra hE; exact (hm ▸ (P.tower_length_pos_iff T₁).mpr hE).false
    have hm₂ : T₂.length = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦ (P.tower_length_pos_iff T₂).mp hp hE0
    have hlen : T₁.length = T₂.length := hm.trans hm₂.symm
    refine ⟨hlen, fun i ↦ Fin.elim0 (i.cast hm), fun i ↦ Fin.elim0 (i.cast hm), fun k ↦ ?_⟩
    rw [show k.cast (congrArg (· + 1) hlen) = 0 from Fin.ext (by dsimp; omega),
      show k = 0 from Fin.ext (by omega)]
    exact ⟨T₁.isZero_zero.iso T₂.isZero_zero⟩
  | succ m' ih =>
    intro E T₁ T₂ hm
    have hm₁ : 0 < T₁.length := by omega
    have hE : ¬ IsZero E := (P.tower_length_pos_iff T₁).mp hm₁
    have hm₂ : 0 < T₂.length := (P.tower_length_pos_iff T₂).mpr hE
    let idx₁ : Fin T₁.length := ⟨T₁.length - 1, Nat.sub_lt hm₁ zero_lt_one⟩
    let idx₂ : Fin T₂.length := ⟨T₂.length - 1, Nat.sub_lt hm₂ zero_lt_one⟩
    have hbot : T₁.phase idx₁ = T₂.phase idx₂ := P.botPhase_eq T₁ T₂ hE
    let ψ : ℝ := T₁.phase idx₁
    let pre₁ := prefixTowerAux T₁ (T₁.length - 1) (Nat.sub_le _ _)
    let pre₂ := prefixTowerAux T₂ (T₂.length - 1) (Nat.sub_le _ _)
    have hle₁ : (P.tStructure ψ).IsLE (T₁.obj idx₁.castSucc) 0 := by
      refine ⟨?_⟩; rw [P.tStructure_le, Int.cast_zero, sub_zero]
      exact ⟨pre₁, fun j ↦ T₁.phase_strictAnti (Fin.mk_lt_mk.mpr j.2)⟩
    have hle₂ : (P.tStructure ψ).IsLE (T₂.obj idx₂.castSucc) 0 := by
      refine ⟨?_⟩; rw [P.tStructure_le, Int.cast_zero, sub_zero]
      refine ⟨pre₂, fun j ↦ ?_⟩
      dsimp [pre₂, prefixTowerAux, ψ]; rw [hbot]
      exact T₂.phase_strictAnti (Fin.mk_lt_mk.mpr j.2)
    have hge₁ : (P.tStructure ψ).IsGE (T₁.grade idx₁) 1 := by
      refine ⟨?_⟩; rw [P.tStructure_ge, Int.cast_one, add_sub_cancel_right]
      exact P.slice_le_sliceIic le_rfl _ (T₁.grade_mem idx₁)
    have hge₂ : (P.tStructure ψ).IsGE (T₂.grade idx₂) 1 := by
      refine ⟨?_⟩; rw [P.tStructure_ge, Int.cast_one, add_sub_cancel_right]
      exact P.slice_le_sliceIic hbot.ge _ (T₂.grade_mem idx₂)
    obtain ⟨eΔ, _⟩ := (P.tStructure ψ).triangle_iso_exists
      (terminal_triangle_distinguished T₁ hm₁) (terminal_triangle_distinguished T₂ hm₂)
      (Iso.refl E) 0 1 hle₁ hge₁ hle₂ hge₂
    let pre₁' : HarderNarasimhanTower P.slice (T₂.obj idx₂.castSucc) :=
      { pre₁ with isoLast := pre₁.isoLast ≪≫ Triangle.π₁.mapIso eΔ }
    obtain ⟨hlenP, hphP, hgrP, hobjP⟩ :=
      ih pre₁' pre₂ (by dsimp [pre₁', pre₁, prefixTowerAux]; omega)
    have hlen : T₁.length = T₂.length := by
      dsimp [pre₁', pre₁, pre₂, prefixTowerAux] at hlenP; omega
    refine ⟨hlen, fun i ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
    · by_cases hi : i.1 < T₁.length - 1
      · exact (congr_arg T₁.phase (Fin.ext rfl)).trans
          ((hphP ⟨i.1, hi⟩).trans (congr_arg T₂.phase (Fin.ext rfl)))
      · rw [show i.cast hlen = idx₂ from Fin.ext (by dsimp [idx₂]; omega),
            show i = idx₁ from Fin.ext (by dsimp [idx₁]; omega), hbot]
    · by_cases hi : i.1 < T₁.length - 1
      · obtain ⟨e⟩ := hgrP ⟨i.1, hi⟩
        exact ⟨eqToIso (congr_arg T₁.grade (Fin.ext rfl)) ≪≫ e ≪≫
          eqToIso (congr_arg T₂.grade (Fin.ext rfl))⟩
      · rw [show i.cast hlen = idx₂ from Fin.ext (by dsimp [idx₂]; omega),
            show i = idx₁ from Fin.ext (by dsimp [idx₁]; omega)]
        exact ⟨Triangle.π₃.mapIso eΔ⟩
    · by_cases hk : k.1 ≤ T₁.length - 1
      · obtain ⟨e⟩ := hobjP ⟨k.1, Nat.lt_succ_of_le hk⟩
        exact ⟨eqToIso (congr_arg T₁.obj (Fin.ext rfl)) ≪≫ e ≪≫
          eqToIso (congr_arg T₂.obj (Fin.ext rfl))⟩
      · rw [show k.cast (congrArg (· + 1) hlen) = Fin.last T₂.length from Fin.ext (by dsimp; omega),
            show k = Fin.last T₁.length from Fin.ext (by dsimp; omega)]
        exact ⟨T₁.isoLast ≪≫ T₂.isoLast.symm⟩
namespace Slicing
/-- Any two Harder–Narasimhan towers of `E` with respect to a slicing `P` on a triangulated
category `D` have the same length. -/
theorem tower_length_eq (P : Slicing D) {E : D}
    (T₁ T₂ : HarderNarasimhanTower P.slice E) : T₁.length = T₂.length :=
  (tower_uniqueness_all P T₁.length T₁ T₂ rfl).choose

/-- Any two Harder–Narasimhan towers of `E` with respect to a slicing `P` on a triangulated
category `D` have identical semistable phase sequences. -/
theorem tower_phase_eq (P : Slicing D) {E : D}
    (T₁ T₂ : HarderNarasimhanTower P.slice E) (i : Fin T₁.length) :
    T₁.phase i = T₂.phase (i.cast (P.tower_length_eq T₁ T₂)) :=
  (tower_uniqueness_all P T₁.length T₁ T₂ rfl).choose_spec.1 i

/-- Any two Harder–Narasimhan towers of `E` with respect to a slicing `P` on a triangulated
category `D` have isomorphic semistable graded pieces at every index. -/
theorem tower_grade_nonempty_iso (P : Slicing D) {E : D}
    (T₁ T₂ : HarderNarasimhanTower P.slice E) (i : Fin T₁.length) :
    Nonempty (T₁.grade i ≅ T₂.grade (i.cast (P.tower_length_eq T₁ T₂))) :=
  (tower_uniqueness_all P T₁.length T₁ T₂ rfl).choose_spec.2.1 i

/-- Any two Harder–Narasimhan towers of `E` with respect to a slicing `P` on a triangulated
category `D` have isomorphic filtration objects at every vertex. -/
theorem tower_obj_nonempty_iso (P : Slicing D) {E : D}
    (T₁ T₂ : HarderNarasimhanTower P.slice E) (k : Fin (T₁.length + 1)) :
    Nonempty (T₁.obj k ≅ T₂.obj (k.cast (congrArg (· + 1) (P.tower_length_eq T₁ T₂)))) :=
  (tower_uniqueness_all P T₁.length T₁ T₂ rfl).choose_spec.2.2 k
end Slicing
end IsTriangulated
end TowerUniqueness

/-! ### Bridgeland mass functional and collinearity semistability criterion -/

section MassAndCollinearity
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]
namespace BridgelandPreStability
/-- Bridgeland's mass `σ.mass E = ∑ i, ‖σ.charge [A_i]‖` of an object `E : D` with respect to a
pre-stability condition `σ`. -/
noncomputable def mass (σ : BridgelandPreStability D) (E : D) : ℝ :=
  let T := (σ.slicing.exists_harderNarasimhan E).some
  ∑ i : Fin T.length, ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖

/-- Definitional expansion of `BridgelandPreStability.mass`. -/
theorem mass_def (σ : BridgelandPreStability D) (E : D) :
    σ.mass E = let T := (σ.slicing.exists_harderNarasimhan E).some
      ∑ i : Fin T.length, ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ := rfl

private lemma norm_charge_pos_of_slice (σ : BridgelandPreStability D) {φ : ℝ} {E : D}
    (hslice : σ.slicing.slice φ E) (hE : ¬ IsZero E) :
    0 < ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ := by
  obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hE
  have hexp : (Real.pi * (φ : ℂ) * Complex.I) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hZ, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hm]
  exact hm

/-- `σ.mass E` is always nonnegative. -/
theorem mass_nonneg (σ : BridgelandPreStability D) (E : D) : 0 ≤ σ.mass E :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `σ.mass E = 0` if and only if `E` is a zero object. -/
@[simp, grind =] theorem mass_eq_zero_iff (σ : BridgelandPreStability D) {E : D} :
    σ.mass E = 0 ↔ IsZero E := by
  rw [mass_def]
  let T := (σ.slicing.exists_harderNarasimhan E).some
  change (∑ i : Fin T.length, ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖) = 0 ↔ IsZero E
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  refine ⟨fun h0 ↦ ?_, fun hE i _ ↦
    (((σ.slicing.tower_length_pos_iff T).mp (Nat.zero_lt_of_lt i.2)) hE).elim⟩
  by_contra hE
  have hm : 0 < T.length := (σ.slicing.tower_length_pos_iff T).mpr hE
  exact (σ.norm_charge_pos_of_slice (T.grade_mem ⟨0, hm⟩) (T.not_isZero_grade ⟨0, hm⟩)).ne'
    (h0 ⟨0, hm⟩ (Finset.mem_univ _))

/-- `0 < σ.mass E` if and only if `E` is nonzero. -/
theorem mass_pos_iff (σ : BridgelandPreStability D) {E : D} :
    0 < σ.mass E ↔ ¬ IsZero E :=
  (σ.mass_nonneg E).lt_iff_ne.trans (not_iff_not.mpr (eq_comm.trans σ.mass_eq_zero_iff))

/-- Triangle inequality bounding the central charge norm by the Bridgeland mass. -/
theorem norm_charge_le_mass (σ : BridgelandPreStability D) (E : D) :
    ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ ≤ σ.mass E := by
  rw [mass_def]
  let T := (σ.slicing.exists_harderNarasimhan E).some
  rw [CategoryTheory.Triangulated.BridgelandPreStability.triangulatedK0_of_tower T, map_sum]
  exact norm_sum_le _ _
section TriangulatedMass
variable [IsTriangulated D]
/-- Intrinsic tower independence of `σ.mass`: every Harder–Narasimhan tower of `E` computes
`σ.mass E`. -/
theorem mass_eq_sum_tower (σ : BridgelandPreStability D) {E : D}
    (T : HarderNarasimhanTower σ.slicing.slice E) :
    σ.mass E = ∑ i : Fin T.length, ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ := by
  rw [mass_def]
  let T₀ := (σ.slicing.exists_harderNarasimhan E).some
  have hlen : T₀.length = T.length := σ.slicing.tower_length_eq T₀ T
  refine Finset.sum_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (Fin.cast_injective hlen) h)
    (fun j _ ↦ ⟨j.cast hlen.symm, Finset.mem_univ _, by simp⟩) fun i _ ↦ ?_
  obtain ⟨e⟩ := σ.slicing.tower_grade_nonempty_iso T₀ T i
  rw [TauCeti.TriangulatedK0.of_congr e]

/-- Isomorphic objects have equal Bridgeland mass. -/
theorem mass_congr (σ : BridgelandPreStability D) {E E' : D} (e : E ≅ E') :
    σ.mass E = σ.mass E' := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  exact (σ.mass_eq_sum_tower T).trans
    (σ.mass_eq_sum_tower { T with isoLast := T.isoLast ≪≫ e }).symm

/-- Shift invariance of the Bridgeland mass: `σ.mass (E⟦n⟧) = σ.mass E` for all `n : ℤ`. -/
@[simp, grind =] theorem mass_shift (σ : BridgelandPreStability D) (n : ℤ) (E : D) :
    σ.mass (E⟦n⟧) = σ.mass E := by
  let T := (σ.slicing.exists_harderNarasimhan E).some
  rw [σ.mass_eq_sum_tower (shiftTowerAux σ.slicing T n), σ.mass_eq_sum_tower T]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := congr_arg (fun x ↦ ‖σ.charge x‖) (TauCeti.TriangulatedK0.of_shift n (T.grade i))
  have h2 : ‖(n.negOnePow : ℤ) • σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ =
      ‖σ.charge (TauCeti.TriangulatedK0.of (T.grade i))‖ := by
    rw [zsmul_eq_mul, Int.cast_negOnePow, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul]
  exact h1.trans ((congr_arg norm (map_zsmul σ.charge _ _)).trans h2)

/-- Every semistable object `E ∈ σ.slicing.slice φ` satisfies `σ.mass E = ‖σ.charge [E]‖`. -/
theorem mass_eq_norm_charge_of_slice (σ : BridgelandPreStability D) {φ : ℝ} {E : D}
    (hslice : σ.slicing.slice φ E) :
    σ.mass E = ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ := by
  by_cases hE : IsZero E
  · rw [σ.mass_eq_zero_iff.mpr hE, TauCeti.TriangulatedK0.of_eq_zero_of_isZero hE, map_zero,
      norm_zero]
  · rw [σ.mass_eq_sum_tower (singleTower hslice hE)]
    change (∑ _ : Fin 1, ‖σ.charge (TauCeti.TriangulatedK0.of E)‖) = _
    simp

private lemma sum_upperHalfPlane_phase_le :
    ∀ (m : ℕ) (z : Fin m → ℂ), (∀ i, (z i).MemSemiClosedUpperHalfPlane) →
      (StrictAnti fun i ↦ (z i).bridgelandPhase) → ∀ (hm : 0 < m),
        (∑ i, z i).MemSemiClosedUpperHalfPlane ∧
          (∑ i, z i).bridgelandPhase ≤ (z ⟨0, hm⟩).bridgelandPhase := by
  intro m; induction m with
  | zero => intro _ _ _ hm; omega
  | succ n ih =>
    intro z hz hanti hm; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by simpa using hz 0, by simp⟩
    · obtain ⟨hsum', hle'⟩ := ih (fun j ↦ z j.succ) (fun j ↦ hz j.succ)
        (fun i j hij ↦ hanti (Fin.succ_lt_succ_iff.mpr hij)) hn
      have hlt_sum : (z 0 + ∑ j : Fin n, z j.succ).bridgelandPhase < (z 0).bridgelandPhase := by
        rw [add_comm]; exact (Complex.bridgelandPhase_add_lt_iff hsum' (hz 0)).mpr
          (hle'.trans_lt (hanti (Fin.mk_lt_mk.mpr zero_lt_one)))
      rw [Fin.sum_univ_succ]; exact ⟨(hz 0).add hsum', hlt_sum.le⟩

/-- Collinearity semistability converse: if a nonzero object `E ∈ σ.slicing.sliceIoc 0 1` satisfies
`σ.mass E = ‖σ.charge [E]‖`, then `E` is semistable of phase `(σ.charge [E]).bridgelandPhase`. -/
theorem slice_of_mass_eq_norm_charge (σ : BridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) (hE : ¬ IsZero E)
    (hmass : σ.mass E = ‖σ.charge (TauCeti.TriangulatedK0.of E)‖) :
    σ.slicing.slice (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase E := by
  rw [Slicing.mem_sliceIoc_iff, Slicing.mem_sliceIoi_iff, Slicing.mem_sliceIic_iff] at hIoc
  rcases hIoc with ⟨⟨T, hT₁⟩, ⟨T₂, hT₂⟩⟩
  have hm : 0 < T.length := (σ.slicing.tower_length_pos_iff T).mpr hE
  have hm₂ : 0 < T₂.length := (σ.slicing.tower_length_pos_iff T₂).mpr hE
  have htop : T.phase ⟨0, hm⟩ = T₂.phase ⟨0, hm₂⟩ := σ.slicing.topPhase_eq T T₂ hE
  have hT : ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1 := fun i ↦
    ⟨hT₁ i, (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans
      (htop.le.trans (hT₂ ⟨0, hm₂⟩))⟩
  have heq := (σ.mass_eq_sum_tower T).symm.trans hmass
  let z : Fin T.length → ℂ := fun i ↦ σ.charge (TauCeti.TriangulatedK0.of (T.grade i))
  have hz : ∀ i, (z i).MemSemiClosedUpperHalfPlane := fun i ↦
    σ.charge_mem_upperHalfPlane_of_slice (hT i) (T.grade_mem i) (T.not_isZero_grade i)
  have hph : ∀ i, (z i).bridgelandPhase = T.phase i := fun i ↦
    σ.bridgelandPhase_charge_of_slice (hT i) (T.grade_mem i) (T.not_isZero_grade i)
  have hsumZ : σ.charge (TauCeti.TriangulatedK0.of E) = ∑ i, z i := by
    rw [CategoryTheory.Triangulated.BridgelandPreStability.triangulatedK0_of_tower T, map_sum]
  have hlen1 : T.length = 1 := by
    rcases T with ⟨len, obj, grade, phase, hz0, isoL, hanti, gmem, gnz, m1, m2, m3, hdist⟩
    dsimp at hm z hz hph hsumZ heq ⊢
    rcases len with _ | n
    · omega
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · exfalso
        let w : ℂ := ∑ j : Fin n, z j.succ
        obtain ⟨hwH, hw_le⟩ := sum_upperHalfPlane_phase_le n (fun j ↦ z j.succ)
          (fun j ↦ hz j.succ)
          (fun i j hij ↦ by
            change (z j.succ).bridgelandPhase < (z i.succ).bridgelandPhase
            rw [hph j.succ, hph i.succ]; exact hanti (Fin.succ_lt_succ_iff.mpr hij)) hn
        have hw_lt : w.bridgelandPhase < (z 0).bridgelandPhase :=
          hw_le.trans_lt (by rw [hph, hph]; exact hanti (Fin.mk_lt_mk.mpr zero_lt_one))
        have hlt1 := Complex.norm_add_lt_of_bridgelandPhase_ne (hz 0) hwH hw_lt.ne'
        have hle2 : ‖w‖ ≤ ∑ j : Fin n, ‖z j.succ‖ := norm_sum_le _ _
        rw [hsumZ, Fin.sum_univ_succ, Fin.sum_univ_succ] at heq; linarith
  have hIso₀ : IsIso (T.mor₂ ⟨0, hm⟩) :=
    (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
  let e : T.grade ⟨0, hm⟩ ≅ E := (asIso (T.mor₂ ⟨0, hm⟩)).symm ≪≫
    eqToIso (congr_arg T.obj (Fin.ext hlen1.symm : ⟨1, _⟩ = Fin.last T.length)) ≪≫ T.isoLast
  have hslice0 : σ.slicing.slice (T.phase ⟨0, hm⟩) E :=
    (σ.slicing.slice (T.phase ⟨0, hm⟩)).prop_of_iso e (T.grade_mem ⟨0, hm⟩)
  rwa [σ.bridgelandPhase_charge_of_slice (hT ⟨0, hm⟩) hslice0 hE]

/-- Exact collinearity semistability criterion on the heart `σ.slicing.sliceIoc 0 1`: for nonzero
`E ∈ σ.slicing.sliceIoc 0 1`, `σ.mass E = ‖σ.charge [E]‖` if and only if `E` is semistable of
phase `(σ.charge [E]).bridgelandPhase`. -/
theorem mass_eq_norm_charge_iff_slice (σ : BridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) (hE : ¬ IsZero E) :
    σ.mass E = ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ ↔
      σ.slicing.slice (σ.charge (TauCeti.TriangulatedK0.of E)).bridgelandPhase E :=
  ⟨σ.slice_of_mass_eq_norm_charge hIoc hE, σ.mass_eq_norm_charge_of_slice⟩
end TriangulatedMass
end BridgelandPreStability
end MassAndCollinearity

/-! ### Kontsevich–Soibelman quadratic support, marginal walls, and `BridgelandStabilitySpace` -/

section KSQuadraticSupport
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]
namespace BridgelandPreStability
/-- A real quadratic form `Q : QuadraticForm ℝ V` satisfies the Kontsevich–Soibelman quadratic
support condition for `(σ, v, Z_R)` if `Q` is strictly negative on nonzero vectors in `ker Z_R`
and nonnegative on `v [E]` for all semistable objects `E ∈ σ.slicing.slice φ`. -/
def IsKSQuadraticSupport (σ : BridgelandPreStability D) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : TauCeti.TriangulatedK0 D →+ V) (Z_R : V →ₗ[ℝ] ℂ) (Q : QuadraticForm ℝ V) : Prop :=
  (∀ x : V, x ≠ 0 → Z_R x = 0 → Q x < 0) ∧
    (∀ (φ : ℝ) ⦃E : D⦄, σ.slicing.slice φ E → 0 ≤ Q (v (TauCeti.TriangulatedK0.of E)))

/-- Definitional expansion of `BridgelandPreStability.IsKSQuadraticSupport`. -/
theorem isKSQuadraticSupport_def (σ : BridgelandPreStability D) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (v : TauCeti.TriangulatedK0 D →+ V) (Z_R : V →ₗ[ℝ] ℂ) (Q : QuadraticForm ℝ V) :
    σ.IsKSQuadraticSupport v Z_R Q =
      ((∀ x : V, x ≠ 0 → Z_R x = 0 → Q x < 0) ∧
        (∀ (φ : ℝ) ⦃E : D⦄, σ.slicing.slice φ E → 0 ≤ Q (v (TauCeti.TriangulatedK0.of E)))) :=
  rfl

/-- Characterization of `BridgelandPreStability.IsKSQuadraticSupport`. -/
@[grind =] theorem isKSQuadraticSupport_iff {σ : BridgelandPreStability D} {V : Type*}
    [AddCommGroup V] [Module ℝ V] {v : TauCeti.TriangulatedK0 D →+ V} {Z_R : V →ₗ[ℝ] ℂ}
    {Q : QuadraticForm ℝ V} :
    σ.IsKSQuadraticSupport v Z_R Q ↔
      (∀ x : V, x ≠ 0 → Z_R x = 0 → Q x < 0) ∧
        (∀ (φ : ℝ) ⦃E : D⦄, σ.slicing.slice φ E → 0 ≤ Q (v (TauCeti.TriangulatedK0.of E))) :=
  Iff.rfl
end BridgelandPreStability
end KSQuadraticSupport
section FiniteDimSupportAndLattice
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private lemma mem_sphere_nonneg_of_smul {Q : QuadraticForm ℝ V} {x : V} (hx0 : x ≠ 0)
    (hx : 0 ≤ Q x) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 ∩ {y : V | 0 ≤ Q y} := by
  refine ⟨by simp [norm_smul, (norm_pos_iff.mpr hx0).ne'], ?_⟩
  change 0 ≤ Q (‖x‖⁻¹ • x); rw [QuadraticMap.map_smul, smul_eq_mul]
  exact mul_nonneg (mul_self_nonneg _) hx
section FiniteDim
variable [FiniteDimensional ℝ V]
private lemma continuous_quadraticForm (Q : QuadraticForm ℝ V) : Continuous Q := by
  let b := Module.finBasis ℝ V
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := QuadraticMap.associatedHom ℝ Q
  have hQ : (Q : V → ℝ) = fun x ↦ ∑ i, b.equivFun x i * (B (b i)) x := by
    ext x; rw [← QuadraticMap.associated_eq_self_apply ℝ Q x]; nth_rw 1 [← b.sum_equivFun x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
  rw [hQ]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp b.equivFun.toLinearMap.continuous_of_finiteDimensional).mul
      (B (b i)).continuous_of_finiteDimensional

private lemma exists_norm_le_of_neg_on_ker (Z_R : V →ₗ[ℝ] ℂ) (Q : QuadraticForm ℝ V)
    (hker : ∀ x : V, x ≠ 0 → Z_R x = 0 → Q x < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : V, 0 ≤ Q x → ‖x‖ ≤ C * ‖Z_R x‖ := by
  let K : Set V := Metric.sphere 0 1 ∩ {x : V | 0 ≤ Q x}
  have hKcomp : IsCompact K := (isCompact_sphere (0 : V) 1).inter_right
    (isClosed_le continuous_const (continuous_quadraticForm Q))
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0; · simp [hx0]
    have hm : ‖x‖⁻¹ • x ∈ K := mem_sphere_nonneg_of_smul hx0 hx
    rw [hK0] at hm; exact hm.elim
  · obtain ⟨x₀, hx₀K, hx₀min⟩ := hKcomp.exists_isMinOn hKne
      Z_R.continuous_of_finiteDimensional.norm.continuousOn
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ by have := hx₀K.1; simp [h0] at this
    have hε : 0 < ‖Z_R x₀‖ := norm_pos_iff.mpr fun hZ ↦ (hker x₀ hx₀0 hZ).not_ge hx₀K.2
    refine ⟨‖Z_R x₀‖⁻¹, inv_pos.mpr hε, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0; · simp [hx0]
    have hle : ‖Z_R x₀‖ ≤ ‖Z_R (‖x‖⁻¹ • x)‖ := hx₀min (mem_sphere_nonneg_of_smul hx0 hx)
    rw [Z_R.map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, ← div_eq_inv_mul,
      le_div_iff₀ (norm_pos_iff.mpr hx0)] at hle
    exact (le_inv_mul_iff₀ hε).mpr (by linarith)

private lemma exists_ks_quadratic_of_bound (Z_R : V →ₗ[ℝ] ℂ) (C : ℝ) :
    ∃ Q : QuadraticForm ℝ V,
      (∀ x : V, x ≠ 0 → Z_R x = 0 → Q x < 0) ∧
      (∀ x : V, ‖x‖ ≤ C * ‖Z_R x‖ → 0 ≤ Q x) := by
  let b := Module.finBasis ℝ V
  let qEuc : QuadraticForm ℝ V := ∑ i, QuadraticMap.linMulLin (b.coord i) (b.coord i)
  have hEuc_pos : ∀ x : V, x ≠ 0 → 0 < qEuc x := fun x hx ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i, b.equivFun x i ≠ 0 := Function.ne_iff.mp
      fun h0 ↦ hx (b.equivFun.injective (h0.trans (map_zero b.equivFun).symm))
    rw [show qEuc x = ∑ i, b.coord i x * b.coord i x by simp [qEuc]]
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let L : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  let B : ℝ := ∑ i, ‖L i‖ ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  have hEuc_le : ∀ x : V, qEuc x ≤ B * ‖x‖ ^ 2 := fun x ↦ by
    rw [show qEuc x = ∑ i, (L i x) ^ 2 by simp [qEuc, L, sq]]
    calc ∑ i, (L i x) ^ 2 ≤ ∑ i, (‖L i‖ * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h1 : |L i x| ≤ ‖L i‖ * ‖x‖ := by simpa using (L i).le_opNorm x
          nlinarith [abs_nonneg (L i x), le_abs_self (L i x), neg_le_of_abs_le h1]
      _ = (∑ i, ‖L i‖ ^ 2) * ‖x‖ ^ 2 := by simp_rw [mul_pow]; rw [← Finset.sum_mul]
      _ ≤ B * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)
  let qZ : QuadraticForm ℝ V :=
    QuadraticMap.linMulLin (Complex.reLm.comp Z_R) (Complex.reLm.comp Z_R) +
      QuadraticMap.linMulLin (Complex.imLm.comp Z_R) (Complex.imLm.comp Z_R)
  have hqZ : ∀ x : V, qZ x = ‖Z_R x‖ ^ 2 := fun x ↦ by
    change (Z_R x).re * (Z_R x).re + (Z_R x).im * (Z_R x).im = ‖Z_R x‖ ^ 2
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  refine ⟨(B * C ^ 2) • qZ - qEuc, fun x hx hZ0 ↦ ?_, fun x hbound ↦ ?_⟩
  · change (B * C ^ 2) * qZ x - qEuc x < 0
    rw [hqZ x, hZ0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, neg_lt_zero]
    exact hEuc_pos x hx
  · change 0 ≤ (B * C ^ 2) * qZ x - qEuc x
    rw [hqZ x, sub_nonneg]
    have hsq : ‖x‖ ^ 2 ≤ (C * ‖Z_R x‖) ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg (Z_R x)]
    exact (hEuc_le x).trans ((mul_le_mul_of_nonneg_left hsq hB_pos.le).trans_eq (by ring))

/-- Kontsevich–Soibelman quadratic support equivalence: over a finite-dimensional real normed space
`V`, a Bridgeland pre-stability condition `σ` whose charge factors as `σ.charge x = Z_R (v x)`
satisfies `σ.HasSupportProperty v` if and only if there exists a real quadratic form
`Q : QuadraticForm ℝ V` satisfying `σ.IsKSQuadraticSupport v Z_R Q`. -/
theorem BridgelandPreStability.hasSupportProperty_iff_exists_ksQuadratic
    {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    [EssentiallySmall.{w} D] (σ : BridgelandPreStability D)
    (v : TauCeti.TriangulatedK0 D →+ V) (Z_R : V →ₗ[ℝ] ℂ)
    (hZ : ∀ x, σ.charge x = Z_R (v x)) :
    σ.HasSupportProperty v ↔ ∃ Q : QuadraticForm ℝ V, σ.IsKSQuadraticSupport v Z_R Q := by
  rw [BridgelandPreStability.hasSupportProperty_iff]
  refine ⟨fun ⟨C, _, hsupp⟩ ↦ ?_, fun ⟨Q, hker, hsemi⟩ ↦ ?_⟩
  · obtain ⟨Q, hker, hQbound⟩ := exists_ks_quadratic_of_bound Z_R C
    refine ⟨Q, hker, fun φ E hslice ↦ ?_⟩
    by_cases hE : IsZero E
    · rw [TauCeti.TriangulatedK0.of_eq_zero_of_isZero hE, map_zero, map_zero]
    · exact hQbound _ (by rw [← hZ]; exact hsupp φ hslice hE)
  · obtain ⟨C, hC, hbound⟩ := exists_norm_le_of_neg_on_ker Z_R Q hker
    exact ⟨C, hC, fun φ E hslice _ ↦ by rw [hZ]; exact hbound _ (hsemi φ hslice)⟩

/-- Bounded-mass lattice finiteness: if `Γ` is a discrete additive subgroup of a finite-dimensional
real normed space `V` and `Q : QuadraticForm ℝ V` is strictly negative on nonzero vectors in
`ker Z_R`, then for every `M : ℝ` only finitely many classes `γ ∈ Γ` satisfy `0 ≤ Q γ` and
`‖Z_R γ‖ ≤ M`. -/
theorem finite_active_bounded_mass (Z_R : V →ₗ[ℝ] ℂ) (Q : QuadraticForm ℝ V)
    (hker : ∀ x : V, x ≠ 0 → Z_R x = 0 → Q x < 0) (Γ : AddSubgroup V) [DiscreteTopology Γ]
    (M : ℝ) : {γ : V | γ ∈ Γ ∧ 0 ≤ Q γ ∧ ‖Z_R γ‖ ≤ M}.Finite := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_of_neg_on_ker Z_R Q hker
  let R := max (C * M) 0
  have hpre : IsCompact (((↑) : Γ → V) ⁻¹' Metric.closedBall 0 R) :=
    AddSubgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall (0 : V) R)
  refine (hpre.finite_of_discrete.image ((↑) : Γ → V)).subset fun γ ⟨hΓ, hQ, hZ⟩ ↦
    ⟨⟨γ, hΓ⟩, ?_, rfl⟩
  change dist γ 0 ≤ R; rw [dist_zero_right]
  exact (hbound γ hQ).trans ((mul_le_mul_of_nonneg_left hZ hC.le).trans (le_max_left _ _))
end FiniteDim
end FiniteDimSupportAndLattice
section MarginalWalls
variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
variable (V) in
/-- The determinant wall `{Z ∈ V →L[ℝ] ℂ | Im(Z x) Re(Z y) = Im(Z y) Re(Z x)}` of `x, y : V`. -/
def determinantWall (x y : V) : Set (V →L[ℝ] ℂ) :=
  {Z | (Z x).im * (Z y).re = (Z y).im * (Z x).re}

/-- Definitional expansion of `CategoryTheory.Triangulated.determinantWall`. -/
theorem determinantWall_def (x y : V) :
    determinantWall V x y = {Z : V →L[ℝ] ℂ | (Z x).im * (Z y).re = (Z y).im * (Z x).re} := rfl

/-- Membership characterization for `determinantWall`. -/
@[simp, grind =] theorem mem_determinantWall_iff {x y : V} {Z : V →L[ℝ] ℂ} :
    Z ∈ determinantWall V x y ↔ (Z x).im * (Z y).re = (Z y).im * (Z x).re := Iff.rfl

variable (V) in
/-- The wall of marginal stability `W(x, y) = determinantWall V x y ∩ {Z | Z x ≠ 0 ∧ Z y ≠ 0}`. -/
def marginalWall (x y : V) : Set (V →L[ℝ] ℂ) :=
  determinantWall V x y ∩ {Z | Z x ≠ 0 ∧ Z y ≠ 0}

/-- Definitional expansion of `CategoryTheory.Triangulated.marginalWall`. -/
theorem marginalWall_def (x y : V) :
    marginalWall V x y = determinantWall V x y ∩ {Z | Z x ≠ 0 ∧ Z y ≠ 0} := rfl

/-- Membership characterization for `marginalWall`. -/
@[simp, grind =] theorem mem_marginalWall_iff {x y : V} {Z : V →L[ℝ] ℂ} :
    Z ∈ marginalWall V x y ↔
      (Z x).im * (Z y).re = (Z y).im * (Z x).re ∧ Z x ≠ 0 ∧ Z y ≠ 0 := Iff.rfl

/-- Phase alignment on `ℍ`: when `Z x` and `Z y` lie in `Complex.MemSemiClosedUpperHalfPlane`,
`Z` lies on `marginalWall V x y` if and only if `(Z x).bridgelandPhase = (Z y).bridgelandPhase`. -/
theorem mem_marginalWall_iff_bridgelandPhase_eq {x y : V} {Z : V →L[ℝ] ℂ}
    (hx : (Z x).MemSemiClosedUpperHalfPlane) (hy : (Z y).MemSemiClosedUpperHalfPlane) :
    Z ∈ marginalWall V x y ↔ (Z x).bridgelandPhase = (Z y).bridgelandPhase := by
  rw [mem_marginalWall_iff, Complex.bridgelandPhase_eq_iff hx hy,
    and_iff_left ⟨hx.ne_zero, hy.ne_zero⟩]

/-- Every determinant wall `determinantWall V x y` is closed in the operator-norm topology on
`V →L[ℝ] ℂ`. -/
theorem isClosed_determinantWall (x y : V) : IsClosed (determinantWall V x y) :=
  isClosed_eq
    ((Complex.continuous_im.comp (ContinuousLinearMap.apply ℝ ℂ x).continuous).mul
      (Complex.continuous_re.comp (ContinuousLinearMap.apply ℝ ℂ y).continuous))
    ((Complex.continuous_im.comp (ContinuousLinearMap.apply ℝ ℂ y).continuous).mul
      (Complex.continuous_re.comp (ContinuousLinearMap.apply ℝ ℂ x).continuous))
end MarginalWalls
section NowhereDenseWalls
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- When `x, y : V` are `ℝ`-linearly independent in a normed space `V`, `determinantWall V x y` has
empty interior in `V →L[ℝ] ℂ`. -/
theorem interior_determinantWall_eq_empty {x y : V} (hli : LinearIndependent ℝ ![x, y]) :
    interior (determinantWall V x y) = ∅ := by
  let S := Submodule.span ℝ (Set.range ![x, y])
  let bS : Module.Basis (Fin 2) ℝ S := Module.Basis.span hli
  have : FiniteDimensional ℝ S := bS.finiteDimensional_of_finite
  obtain ⟨α, hα_ext, _⟩ := exists_extension_norm_eq S (bS.coord 0).toContinuousLinearMap
  obtain ⟨β, hβ_ext, _⟩ := exists_extension_norm_eq S (bS.coord 1).toContinuousLinearMap
  have h0_val : ((bS 0 : S) : V) = x := congr_arg Subtype.val (Module.Basis.span_apply hli 0)
  have h1_val : ((bS 1 : S) : V) = y := congr_arg Subtype.val (Module.Basis.span_apply hli 1)
  have hαx : α x = 1 := by rw [← h0_val, hα_ext (bS 0)]; change bS.coord 0 (bS 0) = 1; simp
  have hαy : α y = 0 := by rw [← h1_val, hα_ext (bS 1)]; change bS.coord 0 (bS 1) = 0; simp
  have hβx : β x = 0 := by rw [← h0_val, hβ_ext (bS 0)]; change bS.coord 1 (bS 0) = 0; simp
  have hβy : β y = 1 := by rw [← h1_val, hβ_ext (bS 1)]; change bS.coord 1 (bS 1) = 1; simp
  let L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp α + (Complex.I • Complex.ofRealCLM).comp β
  have hLx : L x = 1 := by simp [L, hαx, hβx]
  have hLy : L y = Complex.I := by simp [L, hαy, hβy]
  ext Z₀; simp only [Set.mem_empty_iff_false, iff_false]; intro hZ₀
  have hZ₀_mem : Z₀ ∈ determinantWall V x y := interior_subset hZ₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hZ₀
  obtain ⟨ε, hε, hball⟩ := hZ₀
  let δ : ℝ := ε / (2 * (‖L‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hnorm : ∀ t : ℝ, |t| ≤ δ → Z₀ + t • L ∈ determinantWall V x y := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |t| * ‖L‖ ≤ δ * ‖L‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg L)
    have h2 : δ * ‖L‖ < δ * (‖L‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    have h3 : δ * (‖L‖ + 1) = ε / 2 := by
      dsimp [δ]; have : ‖L‖ + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hp_pos := hnorm δ (abs_of_pos hδ).le
  have hp_neg := hnorm (-δ) (by rw [abs_neg, abs_of_pos hδ])
  rw [mem_determinantWall_iff] at hZ₀_mem
  have hexp : ∀ t : ℝ, Z₀ + t • L ∈ determinantWall V x y →
      (Z₀ x).im * (Z₀ y).re = ((Z₀ y).im + t) * ((Z₀ x).re + t) := fun t ht ↦ by
    rw [mem_determinantWall_iff] at ht; simpa [hLx, hLy] using ht
  nlinarith [hexp δ hp_pos, hexp (-δ) hp_neg, mul_pos hδ hδ]

/-- When `x, y : V` are `ℝ`-linearly independent, `determinantWall V x y` is nowhere dense. -/
theorem isNowhereDense_determinantWall {x y : V} (hli : LinearIndependent ℝ ![x, y]) :
    IsNowhereDense (determinantWall V x y) :=
  ((isClosed_determinantWall x y).isNowhereDense_iff).mpr (interior_determinantWall_eq_empty hli)

/-- When `x, y : V` are `ℝ`-linearly independent, the wall of marginal stability
`marginalWall V x y` is nowhere dense in `V →L[ℝ] ℂ`. -/
theorem isNowhereDense_marginalWall {x y : V} (hli : LinearIndependent ℝ ![x, y]) :
    IsNowhereDense (marginalWall V x y) :=
  (isNowhereDense_determinantWall hli).mono Set.inter_subset_left
end NowhereDenseWalls
section StabilitySpace
variable (D : Type u) [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]
  {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  (v : TauCeti.TriangulatedK0 D →+ V)
/-- Bridgeland's stability space `Stab_v(D)`: pairs `(linearCharge, slicing)` where
`linearCharge : V →L[ℝ] ℂ` is a continuous `ℝ`-linear central charge functional on `V`,
`(linearCharge ∘ v, slicing)` is a Bridgeland pre-stability condition on `D`, and the norm support
property holds with respect to `v`. -/
@[ext]
structure BridgelandStabilitySpace where
  /-- Continuous `ℝ`-linear central charge functional `Z_R : V →L[ℝ] ℂ`. -/
  linearCharge : V →L[ℝ] ℂ
  /-- Underlying Bridgeland slicing `P` on `D`. -/
  slicing : Slicing D
  /-- Polar phase compatibility of `(linearCharge ∘ v, slicing)` on nonzero semistable objects. -/
  exists_pos_charge_eq (φ : ℝ) ⦃E : D⦄ :
    slicing.slice φ E → ¬ IsZero E → ∃ m : ℝ, 0 < m ∧
      linearCharge (v (TauCeti.TriangulatedK0.of E)) =
        (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)
  /-- Norm support property of `(linearCharge ∘ v, slicing)` with respect to `v`. -/
  hasSupportProperty :
    (BridgelandPreStability.mk (linearCharge.toLinearMap.toAddMonoidHom.comp v) slicing
      exists_pos_charge_eq).HasSupportProperty v
namespace BridgelandStabilitySpace
variable {D v}
/-- Underlying `BridgelandPreStability D` of a stability condition in `BridgelandStabilitySpace`. -/
noncomputable def toPreStability (σ : BridgelandStabilitySpace D v) : BridgelandPreStability D :=
  ⟨σ.linearCharge.toLinearMap.toAddMonoidHom.comp v, σ.slicing, σ.exists_pos_charge_eq⟩

/-- Definitional expansion of `BridgelandStabilitySpace.toPreStability`. -/
theorem toPreStability_def (σ : BridgelandStabilitySpace D v) :
    σ.toPreStability =
      ⟨σ.linearCharge.toLinearMap.toAddMonoidHom.comp v, σ.slicing, σ.exists_pos_charge_eq⟩ := rfl

/-- The underlying slicing of `σ.toPreStability` is `σ.slicing`. -/
@[simp, grind =] theorem toPreStability_slicing (σ : BridgelandStabilitySpace D v) :
    σ.toPreStability.slicing = σ.slicing := rfl

/-- The central charge of `σ.toPreStability` evaluates as `σ.linearCharge ∘ v`. -/
@[simp, grind =] theorem toPreStability_charge_apply (σ : BridgelandStabilitySpace D v)
    (x : TauCeti.TriangulatedK0 D) :
    σ.toPreStability.charge x = σ.linearCharge (v x) := rfl

/-- Extended metric space structure on `BridgelandStabilitySpace D v` with distance
`edist σ τ = σ.slicing.edist τ.slicing + ENNReal.ofReal ‖σ.linearCharge - τ.linearCharge‖`. -/
noncomputable instance instEMetricSpace : EMetricSpace (BridgelandStabilitySpace D v) :=
  let d (σ τ : BridgelandStabilitySpace D v) : ℝ≥0∞ :=
    σ.slicing.edist τ.slicing + ENNReal.ofReal ‖σ.linearCharge - τ.linearCharge‖
  have hd_self (σ : BridgelandStabilitySpace D v) : d σ σ = 0 := by
    dsimp [d]; rw [σ.slicing.edist_self, sub_self, norm_zero, ENNReal.ofReal_zero, zero_add]
  have hd_comm (σ τ : BridgelandStabilitySpace D v) : d σ τ = d τ σ := by
    dsimp [d]; rw [σ.slicing.edist_comm, norm_sub_rev]
  have hd_tri (σ τ ρ : BridgelandStabilitySpace D v) : d σ ρ ≤ d σ τ + d τ ρ := by
    dsimp [d]
    have hnorm : ENNReal.ofReal ‖σ.linearCharge - ρ.linearCharge‖ ≤
        ENNReal.ofReal ‖σ.linearCharge - τ.linearCharge‖ +
          ENNReal.ofReal ‖τ.linearCharge - ρ.linearCharge‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    exact (add_le_add (σ.slicing.edist_triangle τ.slicing ρ.slicing) hnorm).trans_eq
      (add_add_add_comm _ _ _ _)
  { edist := d
    edist_self := hd_self
    edist_comm := hd_comm
    edist_triangle := hd_tri
    toUniformSpace := uniformSpaceOfEDist d hd_self hd_comm hd_tri
    uniformity_edist := rfl
    eq_of_edist_eq_zero := fun {σ τ} h ↦ by
      dsimp [d] at h; rw [add_eq_zero] at h
      refine BridgelandStabilitySpace.ext ?_ (Slicing.edist_eq_zero_iff.mp h.1)
      have hle : ‖σ.linearCharge - τ.linearCharge‖ ≤ 0 := ENNReal.ofReal_eq_zero.mp h.2
      refine sub_eq_zero.mp ?_; ext x
      exact norm_le_zero_iff.mp (((σ.linearCharge - τ.linearCharge).le_opNorm x).trans
        (mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg x))) }

/-- Explicit formula for the extended metric `edist` on `BridgelandStabilitySpace D v`. -/
theorem edist_def (σ τ : BridgelandStabilitySpace D v) :
    edist σ τ = σ.slicing.edist τ.slicing + ENNReal.ofReal ‖σ.linearCharge - τ.linearCharge‖ := rfl
end BridgelandStabilitySpace
end StabilitySpace

/-! ### Authentic nontrivial witnesses -/

section ConcreteWitnesses
attribute [local instance] HasDerivedCategory.standard
/-- Canonical `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatWall :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Three-dimensional Euclidean charge lattice homomorphism on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` embedding `Re(Z)` and `Im(Z)` into the first two
coordinates of `EuclideanSpace ℝ (Fin 3)` with a nontrivial third kernel coordinate. -/
noncomputable def boundedDerivedRatEuclideanMap :
    TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) →+
      EuclideanSpace ℝ (Fin 3) where
  toFun x := (boundedDerivedRatPreStability.charge x).re • EuclideanSpace.single 0 1 +
    (boundedDerivedRatPreStability.charge x).im • EuclideanSpace.single 1 1
  map_zero' := by simp
  map_add' x y := by rw [map_add, Complex.add_re, Complex.add_im, add_smul, add_smul]; abel

/-- Continuous `ℝ`-linear central charge functional `(u₀, u₁, u₂) ↦ u₀ + i u₁` on
`EuclideanSpace ℝ (Fin 3)` with nontrivial kernel spanned by `e₂`. -/
noncomputable def boundedDerivedRatEuclideanCharge : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj 1)

private lemma boundedDerivedRatEuclideanCharge_comp
    (x : TauCeti.TriangulatedK0 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))) :
    boundedDerivedRatEuclideanCharge (boundedDerivedRatEuclideanMap x) =
      boundedDerivedRatPreStability.charge x := by
  simp [boundedDerivedRatEuclideanCharge, boundedDerivedRatEuclideanMap, mul_comm Complex.I,
    Complex.re_add_im]

/-- Concrete point of `BridgelandStabilitySpace` on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
over `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def boundedDerivedRatStabilityPoint :
    BridgelandStabilitySpace (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))
      boundedDerivedRatEuclideanMap where
  linearCharge := boundedDerivedRatEuclideanCharge
  slicing := boundedDerivedRatPreStability.slicing
  exists_pos_charge_eq φ E hslice hE := by
    rw [boundedDerivedRatEuclideanCharge_comp]
    exact boundedDerivedRatPreStability.exists_pos_charge_eq φ hslice hE
  hasSupportProperty := by
    rw [BridgelandPreStability.hasSupportProperty_iff]
    refine ⟨2, zero_lt_two, fun _ E _ _ ↦ ?_⟩
    change ‖boundedDerivedRatEuclideanMap (TauCeti.TriangulatedK0.of E)‖ ≤
      2 * ‖boundedDerivedRatEuclideanCharge
        (boundedDerivedRatEuclideanMap (TauCeti.TriangulatedK0.of E))‖
    rw [boundedDerivedRatEuclideanCharge_comp]
    let z := boundedDerivedRatPreStability.charge (TauCeti.TriangulatedK0.of E)
    calc ‖z.re • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            z.im • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖
        ≤ ‖z.re • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ +
            ‖z.im • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [norm_smul]
      _ ≤ 2 * ‖z‖ := by linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

/-- Lorentzian Kontsevich–Soibelman quadratic form `Q(u) = u₀² + u₁² - u₂²` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorentzKSQuadraticForm : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  let p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  let p₂ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap
  QuadraticMap.linMulLin p₀ p₀ + QuadraticMap.linMulLin p₁ p₁ - QuadraticMap.linMulLin p₂ p₂

/-- Strict mass triangle inequality witness `‖σ.charge [E]‖ < σ.mass E` on `ℚ[0] ⊞ ℚ[0]⟦1⟧` in
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`, where the Euler-characteristic central charge
vanishes (`‖σ.charge [E]‖ = 0`) while `σ.mass E > 0`. -/
theorem strict_norm_charge_lt_mass_witness :
    let E : DerivedCategory.Bounded (FGModuleCat.{0} ℚ) :=
      boundedDerivedRatLineObj ⊞ (boundedDerivedRatLineObj⟦(1 : ℤ)⟧)
    ‖boundedDerivedRatPreStability.charge (TauCeti.TriangulatedK0.of E)‖ <
      boundedDerivedRatPreStability.mass E := by
  let E : DerivedCategory.Bounded (FGModuleCat.{0} ℚ) :=
    boundedDerivedRatLineObj ⊞ (boundedDerivedRatLineObj⟦(1 : ℤ)⟧)
  have hK0 : TauCeti.TriangulatedK0.of E = 0 := by
    have hΔ := TauCeti.TriangulatedK0.of_distTriang
      (C := DerivedCategory.Bounded (FGModuleCat.{0} ℚ))
      (binaryBiproductTriangle_distinguished boundedDerivedRatLineObj
        (boundedDerivedRatLineObj⟦(1 : ℤ)⟧))
    change TauCeti.TriangulatedK0.of E =
      TauCeti.TriangulatedK0.of boundedDerivedRatLineObj +
        TauCeti.TriangulatedK0.of (boundedDerivedRatLineObj⟦(1 : ℤ)⟧) at hΔ
    rw [hΔ, TauCeti.TriangulatedK0.of_shift (1 : ℤ) boundedDerivedRatLineObj]; simp
  have hnz : ¬ IsZero E := fun hZ ↦ hasSupportProperty_boundedDerivedRatPreStability.1
    (IsZero.of_mono (biprod.inl : boundedDerivedRatLineObj ⟶ E) hZ)
  change ‖boundedDerivedRatPreStability.charge (TauCeti.TriangulatedK0.of E)‖ <
    boundedDerivedRatPreStability.mass E
  rw [hK0, map_zero, norm_zero]
  exact boundedDerivedRatPreStability.mass_pos_iff.mpr hnz

/-- Positive and negative Kontsevich–Soibelman quadratic support witnesses on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` over `EuclideanSpace ℝ (Fin 3)` with nontrivial
kernel `ker Z_R = ℝ e₂`, contrasting `Q(u) = u₀² + u₁² - u₂²` with `-Q`. -/
theorem ksQuadraticSupport_witnesses :
    (∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧ boundedDerivedRatEuclideanCharge u = 0) ∧
      boundedDerivedRatPreStability.IsKSQuadraticSupport boundedDerivedRatEuclideanMap
        boundedDerivedRatEuclideanCharge.toLinearMap lorentzKSQuadraticForm ∧
      ¬ boundedDerivedRatPreStability.IsKSQuadraticSupport boundedDerivedRatEuclideanMap
        boundedDerivedRatEuclideanCharge.toLinearMap (-lorentzKSQuadraticForm) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0; norm_num [e₂] at this
  have he₂_ker : boundedDerivedRatEuclideanCharge e₂ = 0 := by
    simp [boundedDerivedRatEuclideanCharge, e₂]
  refine ⟨⟨e₂, he₂_ne, he₂_ker⟩, ⟨fun u hu hZ ↦ ?_, fun _ E _ ↦ ?_⟩, fun hneg ↦ ?_⟩
  · have hu0 : u 0 = 0 := by
      simpa [boundedDerivedRatEuclideanCharge] using congr_arg Complex.re hZ
    have hu1 : u 1 = 0 := by
      simpa [boundedDerivedRatEuclideanCharge] using congr_arg Complex.im hZ
    have hu2 : u 2 ≠ 0 := fun hu2 ↦ hu (by ext i; fin_cases i <;> assumption)
    change u 0 * u 0 + u 1 * u 1 - u 2 * u 2 < 0
    rw [hu0, hu1]; nlinarith [mul_self_pos.mpr hu2]
  · let vE := boundedDerivedRatEuclideanMap (TauCeti.TriangulatedK0.of E)
    have hvE2 : vE 2 = 0 := by simp [vE, boundedDerivedRatEuclideanMap]
    change 0 ≤ vE 0 * vE 0 + vE 1 * vE 1 - vE 2 * vE 2
    rw [hvE2]; nlinarith [mul_self_nonneg (vE 0), mul_self_nonneg (vE 1)]
  · have hlt := hneg.1 e₂ he₂_ne he₂_ker
    have hval : (-lorentzKSQuadraticForm) e₂ = 1 := by simp [lorentzKSQuadraticForm, e₂]
    linarith

/-- Authentic central-charge witnesses on `EuclideanSpace ℝ (Fin 2)` exhibiting linear independence
of the standard basis vectors, a central charge on `marginalWall` (phase-aligned in `ℍ`), and a
central charge off `determinantWall` (and hence off `marginalWall`). -/
theorem marginalWall_euclideanPlane_witnesses :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    LinearIndependent ℝ ![e₀, e₁] ∧
      (∃ Zon : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
        (Zon e₀).MemSemiClosedUpperHalfPlane ∧ (Zon e₁).MemSemiClosedUpperHalfPlane ∧
          Zon ∈ marginalWall (EuclideanSpace ℝ (Fin 2)) e₀ e₁) ∧
      (∃ Zoff : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
        (Zoff e₀).MemSemiClosedUpperHalfPlane ∧ (Zoff e₁).MemSemiClosedUpperHalfPlane ∧
          Zoff ∉ determinantWall (EuclideanSpace ℝ (Fin 2)) e₀ e₁ ∧
          Zoff ∉ marginalWall (EuclideanSpace ℝ (Fin 2)) e₀ e₁) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hli : LinearIndependent ℝ ![e₀, e₁] := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have heq : (![e₀, e₁] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = b := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, e₁, b, EuclideanSpace.basisFun_apply]
    exact heq ▸ b.linearIndependent
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let Zon : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp (p₀ + p₁)
  let Zoff : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (-Complex.ofRealCLM).comp p₀ + (Complex.I • Complex.ofRealCLM).comp p₁
  have hon0 : Zon e₀ = Complex.I := by simp [Zon, p₀, p₁, e₀]
  have hon1 : Zon e₁ = Complex.I := by simp [Zon, p₀, p₁, e₁]
  have hoff0 : Zoff e₀ = -1 := by simp [Zoff, p₀, p₁, e₀]
  have hoff1 : Zoff e₁ = Complex.I := by simp [Zoff, p₀, p₁, e₁]
  refine ⟨hli, ⟨Zon, ?_, ?_, ?_⟩, ⟨Zoff, ?_, ?_, ?_, ?_⟩⟩
  · rw [hon0]; exact Complex.memSemiClosedUpperHalfPlane_I
  · rw [hon1]; exact Complex.memSemiClosedUpperHalfPlane_I
  · rw [mem_marginalWall_iff, hon0, hon1]; simp
  · rw [hoff0]; exact Complex.memSemiClosedUpperHalfPlane_neg_one
  · rw [hoff1]; exact Complex.memSemiClosedUpperHalfPlane_I
  · rw [mem_determinantWall_iff, hoff0, hoff1]; norm_num
  · rw [mem_marginalWall_iff, hoff0, hoff1]; norm_num
end ConcreteWitnesses
end CategoryTheory.Triangulated
