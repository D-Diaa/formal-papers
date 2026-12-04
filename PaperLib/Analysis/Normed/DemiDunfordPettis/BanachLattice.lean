module

public import PaperLib.Analysis.Normed.DemiDunfordPettis.Basic
public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov

import PaperLib.Analysis.Normed.BanachLattice.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weakly Demi Dunford–Pettis Operators on Banach Lattices and `C(K, ℝ)`

This module develops the Banach-lattice theory of weakly demi Dunford–Pettis operators and
proves the Dunford–Pettis property for spaces of continuous functions on compact metric spaces,
proved under standard Lean axioms:

1. **Central and disjointness-preserving operators**:
   - `PaperLib.VectorLattice.IsCentralOperator`: linear endomorphisms `T : E →ₗ[ℝ] E` satisfying
     `|T x| ≤ c • |x|` for some `c > 0`, with operator norm bound
     `PaperLib.VectorLattice.IsCentralOperator.opNorm_le` and proof that every operator in
     `[0, Id_E]` is central (`PaperLib.VectorLattice.isCentralOperator_of_nonneg_le_id`).
   - `PaperLib.VectorLattice.IsDisjointnessPreserving`: linear maps preserving disjointness
     (`|x| ⊓ |y| = 0`), proved for all vector lattice homomorphisms
     (`PaperLib.VectorLattice.IsLatticeHom.isDisjointnessPreserving`), together with the converse
     for positive disjointness-preserving maps
     (`PaperLib.VectorLattice.isLatticeHom_of_isPositiveLinearMap_of_isDisjointnessPreserving`).
2. **Domination theorems for weakly demi Dunford–Pettis operators**:
   - `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_of_nonneg_le_id`: if
     `0 ≤ S x ≤ T x ≤ x` for all `0 ≤ x` and `T` is weakly demi Dunford–Pettis, then `S` is weakly
     demi Dunford–Pettis.
   - `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_of_le_add_id`: shifted interval
     domination `R x ≤ S x ≤ T x ≤ x + R x` when `R` is Dunford–Pettis and `T` is weakly demi
     Dunford–Pettis.
   - `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_of_id_le_of_isLatticeHom`: if
     `x ≤ S x ≤ T x` for all `0 ≤ x`, `T` is a vector lattice homomorphism, and `S` is weakly demi
     Dunford–Pettis, then `T` is weakly demi Dunford–Pettis.
3. **Dunford–Pettis property of `C(K, ℝ)`**:
   - `PaperLib.MeasureTheory.RadonSignedMeasure.tendsto_totalVariation_of_pairwise_disjoint`:
     uniform vanishing of total variation on pairwise disjoint measurable sets for weakly null
     sequences of finite signed measures.
   - `PaperLib.ContinuousMap.hasDunfordPettisProperty`: for any compact metric space `K`,
     `C(K, ℝ)` has the Dunford–Pettis property.

## Main definitions

- `PaperLib.VectorLattice.IsCentralOperator`
- `PaperLib.VectorLattice.IsDisjointnessPreserving`

## Main results

- `PaperLib.VectorLattice.isCentralOperator_iff`,
  `PaperLib.VectorLattice.IsCentralOperator.opNorm_le`,
  `PaperLib.VectorLattice.isCentralOperator_of_nonneg_le_id`
- `PaperLib.VectorLattice.isDisjointnessPreserving_iff`,
  `PaperLib.VectorLattice.IsLatticeHom.isDisjointnessPreserving`,
  `PaperLib.VectorLattice.isLatticeHom_of_isPositiveLinearMap_of_isDisjointnessPreserving`
- `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_of_nonneg_le_id`,
  `PaperLib.ContinuousLinearMap.le_add_id_iff_nonneg_le_id`,
  `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_of_le_add_id`,
  `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_of_id_le_of_isLatticeHom`
- `PaperLib.MeasureTheory.RadonSignedMeasure.tendsto_totalVariation_of_pairwise_disjoint`,
  `PaperLib.ContinuousMap.hasDunfordPettisProperty`

## References

- C. D. Aliprantis and O. Burkinshaw, *Dunford-Pettis Operators on Banach Lattices*,
  Trans. Amer. Math. Soc., 1982, `doi:10.1090/s0002-9947-1982-0670929-1`.
- P. G. Dodds and D. H. Fremlin, *Compact operators in Banach lattices*, Israel J. Math., 1979,
  `doi:10.1007/bf02760610`.
- A. Kamińska and M. Mastyło, *The Schur and (weak) Dunford-Pettis properties in Banach
  lattices*, J. Aust. Math. Soc., 2002, `doi:10.1017/s144678870000882x`.
- P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991,
  `doi:10.1007/978-3-642-76724-1`.
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974,
  `doi:10.1007/978-3-642-65970-6`.
-/

public section

namespace PaperLib

open Filter _root_.MeasureTheory Metric _root_.NormedSpace Set Topology
open scoped ENNReal NNReal

/-! ### Central Operators, Disjointness-Preserving Maps, and Lattice Homomorphisms -/

namespace VectorLattice

section LatticeOperators

/-- A real linear operator `T : E →ₗ[ℝ] E` on a lattice-ordered real vector space is *central*
if there exists `c > 0` such that `|T x| ≤ c • |x|` for every `x : E`. -/
def IsCentralOperator {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : E, |T x| ≤ c • |x|

/-- Order-modulus characterization of `IsCentralOperator`. -/
@[grind =]
theorem isCentralOperator_iff {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) :
    IsCentralOperator T ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : E, |T x| ≤ c • |x| :=
  Iff.rfl

/-- If `|T x| ≤ c • |x|` for all `x` in a normed Riesz space, then `‖T‖ ≤ c`. -/
theorem IsCentralOperator.opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {T : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ x : E, |T x| ≤ c • |x|) : ‖T‖ ≤ c := by
  refine _root_.ContinuousLinearMap.opNorm_le_bound T hc fun x ↦ ?_
  have hnonneg : 0 ≤ c • |x| := smul_nonneg hc (abs_nonneg x)
  have h1 : ‖T x‖ ≤ ‖c • |x|‖ := HasSolidNorm.solid ((hT x).trans_eq (abs_of_nonneg hnonneg).symm)
  simpa only [norm_smul, Real.norm_of_nonneg hc, norm_abs_eq_norm] using h1

/-- Any real linear endomorphism `T` satisfying `0 ≤ T x ≤ x` for all `0 ≤ x` is central. -/
theorem isCentralOperator_of_nonneg_le_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {T : E →ₗ[ℝ] E}
    (hpos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (hle : ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ x) :
    IsCentralOperator T := by
  refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
  have hmono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢
    simpa only [map_sub] using hpos hab
  rw [one_smul]
  refine sup_le ((hmono (le_abs_self x)).trans (hle (abs_nonneg x))) ?_
  have hneg : -T x = T (-x) := (map_neg T x).symm
  rw [hneg]
  exact (hmono (neg_le_abs x)).trans (hle (abs_nonneg x))

/-- A map `T : F` between lattice-ordered additive groups is *disjointness-preserving* if
`|x| ⊓ |y| = 0` implies `|T x| ⊓ |T y| = 0`. -/
def IsDisjointnessPreserving {F E G : Type*} [FunLike F E G]
    [AddCommGroup E] [Lattice E] [AddCommGroup G] [Lattice G] (T : F) : Prop :=
  ∀ ⦃x y : E⦄, |x| ⊓ |y| = 0 → |T x| ⊓ |T y| = 0

/-- Lattice-disjointness characterization of `IsDisjointnessPreserving`. -/
@[grind =]
theorem isDisjointnessPreserving_iff {F E G : Type*} [FunLike F E G]
    [AddCommGroup E] [Lattice E] [AddCommGroup G] [Lattice G] (T : F) :
    IsDisjointnessPreserving T ↔ ∀ ⦃x y : E⦄, |x| ⊓ |y| = 0 → |T x| ⊓ |T y| = 0 :=
  Iff.rfl

/-- Every vector lattice homomorphism preserves disjointness. -/
theorem IsLatticeHom.isDisjointnessPreserving {E G : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] [Module ℝ G]
    {T : E →ₗ[ℝ] G} (hT : IsLatticeHom T) :
    IsDisjointnessPreserving T := by
  intro x y hxy
  rw [← hT.map_abs x, ← hT.map_abs y, ← hT.map_inf, hxy, map_zero]

/-- Any positive disjointness-preserving real linear map between ordered vector lattices is a
vector lattice homomorphism. -/
theorem isLatticeHom_of_isPositiveLinearMap_of_isDisjointnessPreserving {E G : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] [Module ℝ G]
    {T : E →ₗ[ℝ] G} (hpos : IsPositiveLinearMap T) (hdisj : IsDisjointnessPreserving T) :
    IsLatticeHom T := by
  rw [isLatticeHom_iff_map_abs]
  intro x
  have hxp : 0 ≤ T x⁺ := hpos (posPart_nonneg x)
  have hxn : 0 ≤ T x⁻ := hpos (negPart_nonneg x)
  have hxinf : |x⁺| ⊓ |x⁻| = 0 :=
    (_root_.VectorLattice.disjoint_iff x⁺ x⁻).1 (_root_.VectorLattice.disjoint_posPart_negPart x)
  have hTdisj : _root_.VectorLattice.Disjoint (T x⁺) (T x⁻) :=
    (_root_.VectorLattice.disjoint_iff (T x⁺) (T x⁻)).2 (hdisj hxinf)
  calc T |x| = T (x⁺ + x⁻) := by rw [posPart_add_negPart]
    _ = T x⁺ + T x⁻ := map_add T x⁺ x⁻
    _ = |T x⁺| + |T x⁻| := by rw [abs_of_nonneg hxp, abs_of_nonneg hxn]
    _ = |T x⁺ - T x⁻| := (_root_.VectorLattice.abs_sub_eq_of_disjoint hTdisj).symm
    _ = |T (x⁺ - x⁻)| := by rw [map_sub]
    _ = |T x| := by rw [posPart_sub_negPart]

end LatticeOperators

end VectorLattice

/-! ### Domination Theorems for Weakly Demi Dunford–Pettis Operators -/

namespace ContinuousLinearMap

section Domination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

omit [HasSolidNorm E] in
private lemma abs_map_eq_map_abs_of_nonneg_le_id (P : E →ₗ[ℝ] E)
    (hpos : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ P u) (hle : ∀ ⦃u : E⦄, 0 ≤ u → P u ≤ u) (x : E) :
    |P x| = P |x| := by
  have hxp : 0 ≤ P x⁺ := hpos (posPart_nonneg x)
  have hxn : 0 ≤ P x⁻ := hpos (negPart_nonneg x)
  have hinf : P x⁺ ⊓ P x⁻ = 0 := by
    refine le_antisymm ?_ (le_inf hxp hxn)
    calc P x⁺ ⊓ P x⁻ ≤ x⁺ ⊓ x⁻ := inf_le_inf (hle (posPart_nonneg x)) (hle (negPart_nonneg x))
      _ = 0 := (_root_.VectorLattice.disjoint_iff_of_nonneg
          (posPart_nonneg x) (negPart_nonneg x)).1 (_root_.VectorLattice.disjoint_posPart_negPart x)
  have hPdisj : _root_.VectorLattice.Disjoint (P x⁺) (P x⁻) := by
    rw [_root_.VectorLattice.disjoint_iff, abs_of_nonneg hxp, abs_of_nonneg hxn, hinf]
  calc |P x| = |P (x⁺ - x⁻)| := by rw [posPart_sub_negPart]
    _ = |P x⁺ - P x⁻| := by rw [map_sub]
    _ = |P x⁺| + |P x⁻| := _root_.VectorLattice.abs_sub_eq_of_disjoint hPdisj
    _ = P x⁺ + P x⁻ := by rw [abs_of_nonneg hxp, abs_of_nonneg hxn]
    _ = P (x⁺ + x⁻) := (map_add P x⁺ x⁻).symm
    _ = P |x| := by rw [posPart_add_negPart]

/-- **Central domination below the identity**: on a normed Riesz space (in particular a Banach
lattice), if `0 ≤ S x ≤ T x ≤ x` for all `0 ≤ x` and `T` is weakly demi Dunford–Pettis, then
`S` is also weakly demi Dunford–Pettis. -/
theorem isWeaklyDemiDunfordPettis_of_nonneg_le_id {S T : E →L[ℝ] E}
    (hS : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x)
    (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hTid : ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ x)
    (hTwddp : IsWeaklyDemiDunfordPettis T) :
    IsWeaklyDemiDunfordPettis S := by
  refine isWeaklyDemiDunfordPettis_iff.2 fun x f hx hf hdiff ↦ ?_
  let PT : E →ₗ[ℝ] E := LinearMap.id - (T : E →ₗ[ℝ] E)
  let PS : E →ₗ[ℝ] E := LinearMap.id - (S : E →ₗ[ℝ] E)
  have hPT_pos : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ PT u := fun u hu ↦ sub_nonneg.mpr (hTid hu)
  have hPT_le : ∀ ⦃u : E⦄, 0 ≤ u → PT u ≤ u := fun u hu ↦
    sub_le_self u ((hS hu).trans (hST hu))
  have hPS_pos : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ PS u := fun u hu ↦
    sub_nonneg.mpr ((hST hu).trans (hTid hu))
  have hPS_le : ∀ ⦃u : E⦄, 0 ≤ u → PS u ≤ u := fun u hu ↦ sub_le_self u (hS hu)
  have hnorm_le : ∀ n : ℕ, ‖x n - T (x n)‖ ≤ ‖x n - S (x n)‖ := by
    intro n
    have habs_le : |x n - T (x n)| ≤ |x n - S (x n)| := by
      change |PT (x n)| ≤ |PS (x n)|
      rw [abs_map_eq_map_abs_of_nonneg_le_id PT hPT_pos hPT_le (x n),
        abs_map_eq_map_abs_of_nonneg_le_id PS hPS_pos hPS_le (x n)]
      change |x n| - T |x n| ≤ |x n| - S |x n|
      exact sub_le_sub_left (hST (abs_nonneg (x n))) |x n|
    simpa only [norm_abs_eq_norm] using norm_le_norm_of_nonneg_of_le (abs_nonneg _) habs_le
  have hTdiff : Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (tendsto_zero_iff_norm_tendsto_zero.1 hdiff))
  exact isWeaklyDemiDunfordPettis_iff.1 hTwddp hx hf hTdiff

omit [HasSolidNorm E] in
/-- Equivalence between `R ≤ S ≤ T ≤ Id + R` and `0 ≤ S - R ≤ T - R ≤ Id` on the positive cone. -/
theorem le_add_id_iff_nonneg_le_id (R S T : E →L[ℝ] E) :
    (∀ ⦃x : E⦄, 0 ≤ x → R x ≤ S x ∧ S x ≤ T x ∧ T x ≤ x + R x) ↔
      (∀ ⦃x : E⦄, 0 ≤ x →
        0 ≤ (S - R) x ∧ (S - R) x ≤ (T - R) x ∧ (T - R) x ≤ x) := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h hx
    simp only [sub_apply, sub_nonneg, sub_le_sub_iff_right]
    exact ⟨h1, h2, sub_le_iff_le_add.mpr h3⟩
  · obtain ⟨h1, h2, h3⟩ := h hx
    simp only [sub_apply, sub_nonneg, sub_le_sub_iff_right] at h1 h2 h3
    exact ⟨h1, h2, sub_le_iff_le_add.mp h3⟩

/-- **Shifted order-interval domination**: on a normed Riesz space, if `R x ≤ S x ≤ T x ≤ x + R x`
for all `0 ≤ x`, `R` is Dunford–Pettis, and `T` is weakly demi Dunford–Pettis, then `S` is
weakly demi Dunford–Pettis. -/
theorem isWeaklyDemiDunfordPettis_of_le_add_id {R S T : E →L[ℝ] E}
    (hRS : ∀ ⦃x : E⦄, 0 ≤ x → R x ≤ S x)
    (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hTR : ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ x + R x)
    (hRdp : _root_.ContinuousLinearMap.IsDunfordPettis R)
    (hTwddp : IsWeaklyDemiDunfordPettis T) :
    IsWeaklyDemiDunfordPettis S := by
  have hint := (le_add_id_iff_nonneg_le_id R S T).1 fun x hx ↦ ⟨hRS hx, hST hx, hTR hx⟩
  have hTRwddp : IsWeaklyDemiDunfordPettis (T - R) :=
    IsWeaklyDemiDunfordPettis.sub_isDunfordPettis hTwddp hRdp
  have hSRwddp : IsWeaklyDemiDunfordPettis (S - R) :=
    isWeaklyDemiDunfordPettis_of_nonneg_le_id
      (fun _ hx ↦ (hint hx).1) (fun _ hx ↦ (hint hx).2.1) (fun _ hx ↦ (hint hx).2.2) hTRwddp
  have hSeq : S = (S - R) + R := by ext x; simp
  rw [hSeq]
  exact IsWeaklyDemiDunfordPettis.add_isDunfordPettis hSRwddp hRdp

/-- **Lattice-homomorphism domination above the identity**: on a normed Riesz space, if
`x ≤ S x ≤ T x` for all `0 ≤ x`, `T` is a vector lattice homomorphism, and `S` is weakly demi
Dunford–Pettis, then `T` is weakly demi Dunford–Pettis. -/
theorem isWeaklyDemiDunfordPettis_of_id_le_of_isLatticeHom {S T : E →L[ℝ] E}
    (hidS : ∀ ⦃x : E⦄, 0 ≤ x → x ≤ S x)
    (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hThom : PaperLib.VectorLattice.IsLatticeHom (T : E →ₗ[ℝ] E))
    (hSwddp : IsWeaklyDemiDunfordPettis S) :
    IsWeaklyDemiDunfordPettis T := by
  refine isWeaklyDemiDunfordPettis_iff.2 fun x f hx hf hdiff ↦ ?_
  let P : E →ₗ[ℝ] E := (S : E →ₗ[ℝ] E) - LinearMap.id
  have hPmono : Monotone P := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢
    have h0 : 0 ≤ (S b - b) - (S a - a) := by
      have hba := sub_nonneg.mpr (hidS hab)
      rw [map_sub] at hba
      convert hba using 1
      abel
    simpa only [map_sub, P, LinearMap.sub_apply, _root_.ContinuousLinearMap.coe_coe,
      LinearMap.id_apply] using h0
  have hnorm_le : ∀ n : ℕ, ‖x n - S (x n)‖ ≤ ‖x n - T (x n)‖ := by
    intro n
    have h1 : |x n - S (x n)| ≤ S |x n| - |x n| := by
      rw [← abs_neg]
      have hneg : -(x n - S (x n)) = P (x n) := by
        simp [P]
      rw [hneg]
      refine sup_le ?_ ?_
      · exact hPmono (le_abs_self (x n))
      · rw [← map_neg P (x n)]
        exact hPmono (neg_le_abs (x n))
    have h2 : S |x n| - |x n| ≤ T |x n| - |x n| :=
      sub_le_sub_right (hST (abs_nonneg (x n))) |x n|
    have h3 : T |x n| - |x n| ≤ |x n - T (x n)| := by
      change (T : E →ₗ[ℝ] E) |x n| - |x n| ≤ |x n - T (x n)|
      rw [hThom.map_abs (x n), abs_sub_comm]
      exact sub_le_iff_le_add.mpr (by simpa using abs_add_le (T (x n) - x n) (x n))
    simpa only [norm_abs_eq_norm] using
      norm_le_norm_of_nonneg_of_le (abs_nonneg _) (h1.trans (h2.trans h3))
  have hSdiff : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (tendsto_zero_iff_norm_tendsto_zero.1 hdiff))
  exact isWeaklyDemiDunfordPettis_iff.1 hSwddp hx hf hSdiff

end Domination

end ContinuousLinearMap

/-! ### Dunford–Pettis Property of `C(K, ℝ)` -/

namespace MeasureTheory

namespace RadonSignedMeasure

section DisjointSets

open _root_.MeasureTheory.RadonSignedMeasure

variable {α : Type*} [MeasurableSpace α]

private lemma abs_apply_le_abs_map (μ : _root_.MeasureTheory.RadonSignedMeasure α)
    {s : Set α} (hs : MeasurableSet s) :
    |μ s| ≤ |μ| s := by
  rw [abs_le]
  exact ⟨neg_le.mp (le_iff.mp (neg_le_abs μ) s hs), le_iff.mp (le_abs_self μ) s hs⟩

private lemma exists_subset_abs_ge_of_abs_apply_ge (μ : _root_.MeasureTheory.RadonSignedMeasure α)
    {s : Set α} (hs : MeasurableSet s) {ε : ℝ} (hε : 2 * ε ≤ |μ| s) :
    ∃ B : Set α, MeasurableSet B ∧ B ⊆ s ∧ ε ≤ |μ B| := by
  obtain ⟨S, hS, hSpos, hSneg⟩ := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  have h1 : μ.toSignedMeasure.toJordanDecomposition.posPart (s ∩ S) = 0 :=
    measure_mono_null inter_subset_right hSpos
  have h2 : μ.toSignedMeasure.toJordanDecomposition.negPart (s ∩ Sᶜ) = 0 :=
    measure_mono_null inter_subset_right hSneg
  have hp_eq : μ (s ∩ Sᶜ) = μ.toSignedMeasure.toJordanDecomposition.posPart.real (s ∩ Sᶜ) := by
    rw [← coe_toSignedMeasure,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (hs.inter hS.compl),
      measureReal_def, measureReal_def, h2, ENNReal.toReal_zero, sub_zero]
  have hn_eq : μ (s ∩ S) = -μ.toSignedMeasure.toJordanDecomposition.negPart.real (s ∩ S) := by
    rw [← coe_toSignedMeasure,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (hs.inter hS),
      measureReal_def, measureReal_def, h1, ENNReal.toReal_zero, zero_sub]
  have hsplit : s = (s ∩ Sᶜ) ∪ (s ∩ S) := (inter_union_compl s S).symm.trans (union_comm _ _)
  have hdisj : Disjoint (s ∩ Sᶜ) (s ∩ S) :=
    disjoint_compl_left.mono inter_subset_right inter_subset_right
  have hp_tot : μ.toSignedMeasure.toJordanDecomposition.posPart.real s =
      μ.toSignedMeasure.toJordanDecomposition.posPart.real (s ∩ Sᶜ) := by
    conv_lhs => rw [hsplit]
    rw [measureReal_union hdisj (hs.inter hS), measureReal_def (s := s ∩ S),
      h1, ENNReal.toReal_zero, add_zero]
  have hn_tot : μ.toSignedMeasure.toJordanDecomposition.negPart.real s =
      μ.toSignedMeasure.toJordanDecomposition.negPart.real (s ∩ S) := by
    conv_lhs => rw [hsplit]
    rw [measureReal_union hdisj (hs.inter hS), measureReal_def (s := s ∩ Sᶜ),
      h2, ENNReal.toReal_zero, zero_add]
  have habs_eq : |μ| s = μ (s ∩ Sᶜ) - μ (s ∩ S) := by
    rw [abs_eq_totalVariation μ, ofMeasure_apply hs,
      _root_.MeasureTheory.SignedMeasure.totalVariation,
      measureReal_add_apply, hp_tot, hn_tot, hp_eq, hn_eq, sub_neg_eq_add]
  by_cases hleft : ε ≤ |μ (s ∩ Sᶜ)|
  · exact ⟨s ∩ Sᶜ, hs.inter hS.compl, inter_subset_left, hleft⟩
  · refine ⟨s ∩ S, hs.inter hS, inter_subset_left, ?_⟩
    push Not at hleft
    have h1' : μ (s ∩ Sᶜ) < ε := (le_abs_self _).trans_lt hleft
    have h2' : ε ≤ -μ (s ∩ S) := by linarith
    exact h2'.trans (neg_le_abs _)

private lemma sum_abs_le_norm_of_pairwise_disjoint (ν : _root_.MeasureTheory.RadonSignedMeasure α)
    {E : ℕ → Set α} (hEm : ∀ k, MeasurableSet (E k))
    (hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j)) (s : Finset ℕ) :
    ∑ k ∈ s, |ν| (E k) ≤ ‖ν‖ := by
  calc ∑ k ∈ s, |ν| (E k)
      = ∑ k ∈ s, ν.toSignedMeasure.totalVariation.real (E k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_eq_totalVariation ν, ofMeasure_apply (hEm k)]
    _ = ν.toSignedMeasure.totalVariation.real (⋃ k ∈ s, E k) :=
        (measureReal_biUnion_finset (fun i _ j _ hij ↦ hEdisj hij)
          (fun k _ ↦ hEm k)).symm
    _ ≤ ν.toSignedMeasure.totalVariation.real Set.univ :=
        measureReal_mono (subset_univ _)
    _ = ‖ν‖ := by
        rw [← norm_abs_eq_norm ν, abs_eq_totalVariation ν, norm_ofMeasure]

private lemma summable_abs_of_pairwise_disjoint (ν : _root_.MeasureTheory.RadonSignedMeasure α)
    {E : ℕ → Set α} (hEm : ∀ k, MeasurableSet (E k))
    (hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j)) :
    Summable (fun k : ℕ ↦ |ν| (E k)) :=
  summable_of_sum_le (fun k ↦ nonneg_iff.mp (abs_nonneg ν) (E k) (hEm k))
    (c := ‖ν‖) (sum_abs_le_norm_of_pairwise_disjoint ν hEm hEdisj)

private noncomputable def disjointEvalCLM (B : ℕ → Set α) (hBm : ∀ j, MeasurableSet (B j))
    (hBdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    _root_.MeasureTheory.RadonSignedMeasure α →L[ℝ] _root_.lp (fun _ : ℕ ↦ ℝ) 1 := by
  have hbound : ∀ (μ : _root_.MeasureTheory.RadonSignedMeasure α) (s : Finset ℕ),
      ∑ j ∈ s, ‖μ (B j)‖ ^ (1 : ℝ≥0∞).toReal ≤ ‖μ‖ := by
    intro μ s
    calc ∑ j ∈ s, ‖μ (B j)‖ ^ (1 : ℝ≥0∞).toReal
        = ∑ j ∈ s, |μ (B j)| := by simp [Real.norm_eq_abs]
      _ ≤ ∑ j ∈ s, |μ| (B j) := Finset.sum_le_sum fun j _ ↦ abs_apply_le_abs_map μ (hBm j)
      _ ≤ ‖μ‖ := sum_abs_le_norm_of_pairwise_disjoint μ hBm hBdisj s
  have hmem : ∀ μ : _root_.MeasureTheory.RadonSignedMeasure α, Memℓp (fun j ↦ μ (B j)) 1 :=
    fun μ ↦ memℓp_gen' (C := ‖μ‖) (hbound μ)
  let L : _root_.MeasureTheory.RadonSignedMeasure α →ₗ[ℝ] _root_.lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun μ ↦ ⟨fun j ↦ μ (B j), hmem μ⟩
      map_add' := fun μ ν ↦ by ext j; rfl
      map_smul' := fun c μ ↦ by ext j; rfl }
  refine LinearMap.mkContinuous L 1 fun μ ↦ ?_
  rw [one_mul]
  refine _root_.lp.norm_le_of_forall_sum_le zero_lt_one (norm_nonneg μ) fun s ↦ ?_
  calc ∑ i ∈ s, ‖(L μ) i‖ ^ (1 : ℝ≥0∞).toReal
      = ∑ j ∈ s, ‖μ (B j)‖ ^ (1 : ℝ≥0∞).toReal := rfl
    _ ≤ ‖μ‖ := hbound μ s
    _ = ‖μ‖ ^ (1 : ℝ≥0∞).toReal := by simp

/-- If `μ : ℕ → RadonSignedMeasure α` converges weakly to `0` and `(E k)` is a sequence of
pairwise disjoint measurable sets, then `|μ n| (E k) → 0` uniformly in `n` as `k → ∞`. -/
theorem tendsto_totalVariation_of_pairwise_disjoint
    {μ : ℕ → _root_.MeasureTheory.RadonSignedMeasure α}
    (hμ : Tendsto (fun n ↦ toWeakSpace ℝ (_root_.MeasureTheory.RadonSignedMeasure α) (μ n))
      atTop (𝓝 0))
    {E : ℕ → Set α} (hEm : ∀ k, MeasurableSet (E k))
    (hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, |μ n| (E k) < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hsingle : ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ n ≤ N, |μ n| (E k) < ε / 2 := by
    intro N
    induction N with
    | zero =>
      have hsum : Summable (fun k : ℕ ↦ |μ 0| (E k)) :=
        summable_abs_of_pairwise_disjoint (μ 0) hEm hEdisj
      obtain ⟨K, hK⟩ := (Filter.eventually_atTop.1
        (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hε))))
      exact ⟨K, fun k hk n hn ↦ by obtain rfl : n = 0 := Nat.le_zero.1 hn; exact hK k hk⟩
    | succ N ih =>
      obtain ⟨K₁, hK₁⟩ := ih
      have hsum : Summable (fun k : ℕ ↦ |μ (N + 1)| (E k)) :=
        summable_abs_of_pairwise_disjoint (μ (N + 1)) hEm hEdisj
      obtain ⟨K₂, hK₂⟩ := (Filter.eventually_atTop.1
        (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hε))))
      refine ⟨max K₁ K₂, fun k hk n hn ↦ ?_⟩
      rcases Nat.le_succ_iff.1 hn with hle | rfl
      · exact hK₁ k ((le_max_left K₁ K₂).trans hk) n hle
      · exact hK₂ k ((le_max_right K₁ K₂).trans hk)
  have hstep : ∀ (K₀ N₀ : ℕ), ∃ k n : ℕ, K₀ < k ∧ N₀ < n ∧ ε ≤ |μ n| (E k) := by
    intro K₀ N₀
    obtain ⟨K₁, hK₁⟩ := hsingle N₀
    obtain ⟨k, hk, n, hn⟩ := hnot (max (K₀ + 1) K₁)
    refine ⟨k, n, Nat.lt_of_succ_le ((le_max_left (K₀ + 1) K₁).trans hk), ?_, hn⟩
    by_contra hle
    push Not at hle
    exact absurd (hK₁ k ((le_max_right _ _).trans hk) n hle) (by linarith)
  choose k_step n_step hk_gt hn_gt hstep_ge using hstep
  let pair : ℕ → ℕ × ℕ := fun j ↦
    Nat.recOn j (k_step 0 0, n_step 0 0) fun _ p ↦ (k_step p.1 p.2, n_step p.1 p.2)
  let kj : ℕ → ℕ := fun j ↦ (pair j).1
  let nj : ℕ → ℕ := fun j ↦ (pair j).2
  have hkj_mono : StrictMono kj := strictMono_nat_of_lt_succ fun j ↦ hk_gt (pair j).1 (pair j).2
  have hnj_mono : StrictMono nj := strictMono_nat_of_lt_succ fun j ↦ hn_gt (pair j).1 (pair j).2
  have hge : ∀ j : ℕ, 2 * (ε / 2) ≤ |μ (nj j)| (E (kj j)) := by
    intro j
    rw [mul_div_cancel₀ ε two_ne_zero]
    cases j with
    | zero => exact hstep_ge 0 0
    | succ j => exact hstep_ge (pair j).1 (pair j).2
  choose B hBm hBsub hBge using fun j ↦
    exists_subset_abs_ge_of_abs_apply_ge (μ (nj j)) (hEm (kj j)) (hge j)
  have hBdisj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦
    (hEdisj (hkj_mono.injective.ne hij)).mono (hBsub i) (hBsub j)
  let T := disjointEvalCLM B hBm hBdisj
  have hμ_sub : Tendsto (fun j ↦ toWeakSpace ℝ (_root_.MeasureTheory.RadonSignedMeasure α)
      (μ (nj j))) atTop (𝓝 0) :=
    hμ.comp hnj_mono.tendsto_atTop
  have hT_weak : Tendsto (fun j ↦ toWeakSpace ℝ (_root_.lp (fun _ : ℕ ↦ ℝ) 1) (T (μ (nj j))))
      atTop (𝓝 0) := by
    rw [← map_zero (toWeakSpace ℝ (_root_.lp (fun _ : ℕ ↦ ℝ) 1)),
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    rw [← map_zero (toWeakSpace ℝ (_root_.MeasureTheory.RadonSignedMeasure α)),
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hμ_sub
    simpa using hμ_sub (g.comp T)
  have hT_norm : Tendsto (fun j ↦ T (μ (nj j))) atTop (𝓝 0) :=
    _root_.lp.tendsto_of_tendsto_toWeakSpace_one hT_weak
  obtain ⟨j, hj⟩ := (hT_norm.norm.eventually
    (gt_mem_nhds (by simpa only [norm_zero] using half_pos hε))).exists
  have hle_norm : ε / 2 ≤ ‖T (μ (nj j))‖ := by
    calc ε / 2 ≤ |μ (nj j) (B j)| := hBge j
      _ = ‖μ (nj j) (B j)‖ := (Real.norm_eq_abs (μ (nj j) (B j))).symm
      _ = ‖(T (μ (nj j))) j‖ := rfl
      _ ≤ ‖T (μ (nj j))‖ := _root_.lp.norm_apply_le_norm one_ne_zero (T (μ (nj j))) j
  exact hj.not_ge hle_norm

private lemma tendsto_totalVariation_of_antitone_iInter_empty
    {μ : ℕ → _root_.MeasureTheory.RadonSignedMeasure α}
    (hμ : Tendsto (fun n ↦ toWeakSpace ℝ (_root_.MeasureTheory.RadonSignedMeasure α) (μ n))
      atTop (𝓝 0))
    {V : ℕ → Set α} (hVm : ∀ N, MeasurableSet (V N))
    (hVanti : Antitone V) (hVempty : (⋂ N : ℕ, V N) = ∅) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, |μ n| (V N) < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hnext : ∀ (N₀ : ℕ), ∃ N₁ : ℕ, N₀ < N₁ ∧ ∃ n : ℕ, ε / 2 < |μ n| (V N₀ \ V N₁) := by
    intro N₀
    obtain ⟨n, hn⟩ := hnot N₀
    have htend : Tendsto (fun k : ℕ ↦ (μ n).toSignedMeasure.totalVariation (V k))
        atTop (𝓝 ((μ n).toSignedMeasure.totalVariation (⋂ k : ℕ, V k))) :=
      tendsto_measure_iInter_atTop (fun k ↦ (hVm k).nullMeasurableSet) hVanti
        ⟨0, measure_ne_top _ _⟩
    rw [hVempty, measure_empty] at htend
    have hreal : Tendsto (fun k : ℕ ↦ |μ n| (V k)) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ |μ n| (V k)) =
          fun k ↦ ((μ n).toSignedMeasure.totalVariation (V k)).toReal := by
        ext k
        rw [abs_eq_totalVariation (μ n), ofMeasure_apply (hVm k), measureReal_def]
      rw [heq]
      have hc : Tendsto (fun k ↦ ((μ n).toSignedMeasure.totalVariation (V k)).toReal)
          atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
      simpa only [ENNReal.toReal_zero] using hc
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
      (hreal.eventually (gt_mem_nhds (half_pos hε)))
    let N₂ : ℕ := max N₁ (N₀ + 1)
    have hlt : N₀ < N₂ := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_max_right N₁ (N₀ + 1))
    have h1 : |μ n| (V N₂) < ε / 2 := hN₁ N₂ (le_max_left N₁ (N₀ + 1))
    refine ⟨N₂, hlt, n, ?_⟩
    have hsplit : V N₀ = (V N₀ \ V N₂) ∪ V N₂ :=
      (sdiff_union_of_subset (hVanti hlt.le)).symm
    have hmeas_eq : |μ n| (V N₀) = |μ n| (V N₀ \ V N₂) + |μ n| (V N₂) := by
      rw [abs_eq_totalVariation (μ n), ofMeasure_apply (hVm N₀),
        ofMeasure_apply ((hVm N₀).diff (hVm N₂)), ofMeasure_apply (hVm N₂)]
      conv_lhs => rw [hsplit]
      exact measureReal_union disjoint_sdiff_self_left (hVm N₂)
    linarith
  choose N_next hN_gt hN_ex using hnext
  let seqN : ℕ → ℕ := fun k ↦ Nat.recOn k 0 fun _ m ↦ N_next m
  have hseqN_mono : StrictMono seqN := strictMono_nat_of_lt_succ fun k ↦ hN_gt (seqN k)
  let E : ℕ → Set α := fun k ↦ V (seqN k) \ V (seqN (k + 1))
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦ (hVm (seqN k)).diff (hVm (seqN (k + 1)))
  have hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
      change x ∈ V (seqN i) \ V (seqN (i + 1)) at hxi
      change x ∈ V (seqN j) \ V (seqN (j + 1)) at hxj
      exact hxi.2 (hVanti (hseqN_mono.monotone (Nat.succ_le_of_lt hlt)) hxj.1)
    · exact False.elim (hij rfl)
    · refine (Set.disjoint_left.2 fun x hxj hxi ↦ ?_).symm
      change x ∈ V (seqN j) \ V (seqN (j + 1)) at hxj
      change x ∈ V (seqN i) \ V (seqN (i + 1)) at hxi
      exact hxj.2 (hVanti (hseqN_mono.monotone (Nat.succ_le_of_lt hgt)) hxi.1)
  obtain ⟨K, hK⟩ := tendsto_totalVariation_of_pairwise_disjoint hμ hEm hEdisj (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hN_ex (seqN K)
  exact (hK K le_rfl n).not_gt hn

end DisjointSets

end RadonSignedMeasure

end MeasureTheory

namespace ContinuousMap

section DunfordPettis

private lemma abs_integral_signed_le {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) {V : Set K} (hV : MeasurableSet V)
    {δ : ℝ} (hδ : 0 ≤ δ) (hVc : ∀ x ∈ Vᶜ, |f x| ≤ δ) :
    |φ f| ≤ ‖f‖ * |_root_.MeasureTheory.signedRieszMarkovEquiv φ| V +
      δ * ‖_root_.MeasureTheory.signedRieszMarkovEquiv φ‖ := by
  let μ := _root_.MeasureTheory.signedRieszMarkovEquiv φ
  let ρ₁ := μ.toSignedMeasure.toJordanDecomposition.posPart
  let ρ₂ := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hbound : ∀ (ρ : _root_.MeasureTheory.Measure K) [IsFiniteMeasure ρ],
      |∫ x, f x ∂ρ| ≤ ‖f‖ * ρ.real V + δ * ρ.real Set.univ := by
    intro ρ _
    have hf_int : Integrable f ρ :=
      integrableOn_univ.1 (ContinuousOn.integrableOn_compact isCompact_univ
        f.continuous.continuousOn)
    rw [← Real.norm_eq_abs, ← integral_add_compl hV hf_int]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∫ x in V, f x ∂ρ‖
          ≤ ∫ x in V, ‖f x‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in V, ‖f‖ ∂ρ := setIntegral_mono_on hf_int.norm.integrableOn
            (integrableOn_const (measure_ne_top ρ V)) hV
            fun x _ ↦ _root_.ContinuousMap.norm_coe_le_norm f x
        _ = ‖f‖ * ρ.real V := by simp [mul_comm]
    · calc ‖∫ x in Vᶜ, f x ∂ρ‖
          ≤ ∫ x in Vᶜ, ‖f x‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Vᶜ, δ ∂ρ := setIntegral_mono_on hf_int.norm.integrableOn
            (integrableOn_const (measure_ne_top ρ Vᶜ)) hV.compl
            fun x hx ↦ by simpa [Real.norm_eq_abs] using hVc x hx
        _ = δ * ρ.real Vᶜ := by simp [mul_comm]
        _ ≤ δ * ρ.real Set.univ :=
            mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hδ
  have h1 := hbound ρ₁
  have h2 := hbound ρ₂
  have hφ : φ f = (∫ x, f x ∂ρ₁) - ∫ x, f x ∂ρ₂ :=
    _root_.MeasureTheory.signedRieszMarkovEquiv_apply_integral φ f
  have hV_eq : |μ| V = ρ₁.real V + ρ₂.real V := by
    rw [_root_.MeasureTheory.RadonSignedMeasure.abs_eq_totalVariation μ,
      _root_.MeasureTheory.RadonSignedMeasure.ofMeasure_apply hV,
      _root_.MeasureTheory.SignedMeasure.totalVariation, measureReal_add_apply]
  have huniv_eq : ‖μ‖ = ρ₁.real Set.univ + ρ₂.real Set.univ := by
    rw [← norm_abs_eq_norm μ, _root_.MeasureTheory.RadonSignedMeasure.abs_eq_totalVariation μ,
      _root_.MeasureTheory.RadonSignedMeasure.norm_ofMeasure,
      _root_.MeasureTheory.SignedMeasure.totalVariation, measureReal_add_apply]
  calc |φ f| = |(∫ x, f x ∂ρ₁) - ∫ x, f x ∂ρ₂| := by rw [hφ]
    _ ≤ |∫ x, f x ∂ρ₁| + |∫ x, f x ∂ρ₂| := abs_sub _ _
    _ ≤ (‖f‖ * ρ₁.real V + δ * ρ₁.real Set.univ) +
        (‖f‖ * ρ₂.real V + δ * ρ₂.real Set.univ) := add_le_add h1 h2
    _ = ‖f‖ * (ρ₁.real V + ρ₂.real V) + δ * (ρ₁.real Set.univ + ρ₂.real Set.univ) := by ring
    _ = ‖f‖ * |μ| V + δ * ‖μ‖ := by rw [hV_eq, huniv_eq]

private theorem hasDunfordPettisProperty_of_borelSpace {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    TauCeti.HasDunfordPettisProperty ℝ C(K, ℝ) := by
  refine TauCeti.hasDunfordPettisProperty_iff.2 fun f φ hf hφ ↦ ?_
  rw [← map_zero (toWeakSpace ℝ C(K, ℝ))] at hf
  rw [← map_zero (toWeakSpace ℝ (StrongDual ℝ C(K, ℝ)))] at hφ
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range_of_toWeakSpace
  let e := (_root_.MeasureTheory.signedRieszMarkovEquiv (K := K)).toContinuousLinearEquiv
  let μ : ℕ → _root_.MeasureTheory.RadonSignedMeasure K := fun n ↦ e (φ n)
  have hμ_weak : Tendsto (fun n ↦ toWeakSpace ℝ (_root_.MeasureTheory.RadonSignedMeasure K)
      (μ n)) atTop (𝓝 0) := by
    rw [← map_zero (toWeakSpace ℝ (_root_.MeasureTheory.RadonSignedMeasure K)),
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hφ
    simpa [μ] using
      hφ (g.comp (e : StrongDual ℝ C(K, ℝ) →L[ℝ] _root_.MeasureTheory.RadonSignedMeasure K))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hμ_weak.isBounded_range_of_toWeakSpace
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM _ ⟨0, rfl⟩)
  have hC0 : 0 ≤ C := (norm_nonneg (μ 0)).trans (hC _ ⟨0, rfl⟩)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  let U : ℕ → Set K := fun n ↦ {x : K | δ < |f n x|}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    isOpen_lt continuous_const (f n).continuous.abs
  let V : ℕ → Set K := fun N ↦ ⋃ k : ℕ, U (N + k)
  have hVm : ∀ N : ℕ, MeasurableSet (V N) := fun N ↦
    MeasurableSet.iUnion fun k ↦ (hU_open (N + k)).measurableSet
  have hVanti : Antitone V := by
    intro N₁ N₂ hN x hx
    rw [mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨d + k, ?_⟩
    simpa [add_assoc] using hk
  have hVempty : (⋂ N : ℕ, V N) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    let ev : StrongDual ℝ C(K, ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun g : C(K, ℝ) ↦ g x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun g ↦ by
          simpa using _root_.ContinuousMap.norm_coe_le_norm g x
    have hfx : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
      simpa [ev] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hf ev
    have hk := Filter.eventually_atTop.1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hfx).eventually (gt_mem_nhds hδ))
    obtain ⟨N', hN'⟩ := hk
    refine ⟨N', ?_⟩
    simp only [V, U, mem_iUnion, mem_ofPred_eq, not_exists, not_lt, ← Real.norm_eq_abs]
    intro k
    exact (hN' (N' + k) (Nat.le_add_right N' k)).le
  obtain ⟨N₀, hN₀⟩ :=
    MeasureTheory.RadonSignedMeasure.tendsto_totalVariation_of_antitone_iInter_empty
    hμ_weak hVm hVanti hVempty (ε / (2 * (M + 1))) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hVc : ∀ x ∈ (V N₀)ᶜ, |f n x| ≤ δ := by
    intro x hx
    simp only [V, U, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hx d
  have habs := abs_integral_signed_le (φ n) (f n) (hVm N₀) hδ.le hVc
  have hterm1 : ‖f n‖ * |μ n| (V N₀) < ε / 2 := by
    have hfn_le : ‖f n‖ ≤ M := hM _ ⟨n, rfl⟩
    have hV_nonneg : 0 ≤ |μ n| (V N₀) :=
      _root_.MeasureTheory.RadonSignedMeasure.nonneg_iff.mp (abs_nonneg (μ n)) (V N₀) (hVm N₀)
    calc ‖f n‖ * |μ n| (V N₀)
        ≤ M * |μ n| (V N₀) := mul_le_mul_of_nonneg_right hfn_le hV_nonneg
      _ < (M + 1) * (ε / (2 * (M + 1))) :=
          mul_lt_mul' (by linarith) (hN₀ n) hV_nonneg (by positivity)
      _ = ε / 2 := by field_simp
  have hterm2 : δ * ‖μ n‖ < ε / 2 := by
    have hμ_le : ‖μ n‖ ≤ C := hC _ ⟨n, rfl⟩
    calc δ * ‖μ n‖ ≤ δ * C := mul_le_mul_of_nonneg_left hμ_le hδ.le
      _ < (ε / (2 * (C + 1))) * (C + 1) := by
          exact mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_norm, Real.norm_eq_abs]
  have habs' : |φ n (f n)| ≤ ‖f n‖ * |μ n| (V N₀) + δ * ‖μ n‖ := habs
  linarith

/-- **Dunford–Pettis property of `C(K, ℝ)`**: for any compact metric space `K`, the Banach space
`C(K, ℝ)` equipped with the supremum norm has the Dunford–Pettis property. -/
theorem hasDunfordPettisProperty {K : Type*} [MetricSpace K] [CompactSpace K] :
    TauCeti.HasDunfordPettisProperty ℝ C(K, ℝ) :=
  @hasDunfordPettisProperty_of_borelSpace K _ _ (borel K) (@BorelSpace.mk K _ (borel K) rfl)

end DunfordPettis

end ContinuousMap

end PaperLib

end
