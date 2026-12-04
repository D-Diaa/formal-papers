module

public import PaperLib.Analysis.BanachLatticeAlgebra.Basic
public import PaperLib.Analysis.BanachLatticeAlgebra.RegularOperator

/-!
# Central Operators, Orthomorphisms, and the Principal-Unit Ideal

This module develops central operators, orthomorphisms, band-preserving operators, the principal
order-unit ideal $A_e$ of a unital Banach lattice algebra, and Wickstead's theorem on the center
$\mathcal{Z}(X)$ of a real Banach lattice:
1. **Abramovich–Veksler–Koldunov equivalence**: `IsCentral ↔ IsOrthomorphism ↔ IsBandPreserving`
   on any real normed Riesz space, with the sharp norm bound `|T x| ≤ ‖T‖ • |x|`.
2. **Principal-unit ideal `BanachLatticeAlgebra.OrderUnitIdeal (1 : A)`**: commutative `AM`-algebra
   structure, isometric `C(K, ℝ)` representation, `orderUnitSubmodule (1 : A) = principalBand
   (1 : A)` as a projection band in `A`, and inverse-closedness in `A`.
3. **Wickstead's theorem on `BanachLatticeAlgebra.CentralOperator X`**: modulus and Riesz lattice
   structure on any complete Banach lattice `X`, commutative `AM`-algebra structure,
   inverse-closedness, and Dedekind-complete identification with
   `BanachLatticeAlgebra.OrderUnitIdeal (1 : BanachLatticeAlgebra.RegularOperator X X)`.
4. **Non-vacuity and separation witnesses** on `Fin 2 → ℝ`.

## Main declarations

- `ContinuousLinearMap.IsCentral`, `ContinuousLinearMap.IsOrthomorphism`,
  `ContinuousLinearMap.IsBandPreserving`, `ContinuousLinearMap.isCentral_iff_isOrthomorphism`,
  `ContinuousLinearMap.isOrthomorphism_iff_isBandPreserving`,
  `ContinuousLinearMap.isCentral_iff_isBandPreserving`,
  `ContinuousLinearMap.IsCentral.abs_apply_le_opNorm_smul`
- `BanachLatticeAlgebra.OrderUnitIdeal.instRing`,
  `BanachLatticeAlgebra.OrderUnitIdeal.instCommRing`,
  `BanachLatticeAlgebra.OrderUnitIdeal.instNormedRing`,
  `BanachLatticeAlgebra.OrderUnitIdeal.instNormedAlgebra`,
  `BanachLatticeAlgebra.OrderUnitIdeal.instIsAMAlgebraWithUnit`,
  `BanachLatticeAlgebra.OrderUnitIdeal.exists_algEquiv_continuousMap`,
  `BanachLatticeAlgebra.OrderUnitIdeal.isUnit_iff_isUnit_val`,
  `BanachLatticeAlgebra.mul_comm_of_mem_orderUnitSubmodule_one`,
  `BanachLatticeAlgebra.orderUnitSubmodule_one_eq_principalBand`,
  `BanachLatticeAlgebra.isProjectionBand_orderUnitSubmodule_one`,
  `BanachLatticeAlgebra.inv_mem_orderUnitSubmodule_one`
- `BanachLatticeAlgebra.CentralOperator`, `BanachLatticeAlgebra.CentralOperator.instLattice`,
  `BanachLatticeAlgebra.CentralOperator.instCommRing`,
  `BanachLatticeAlgebra.CentralOperator.instIsAMAlgebraWithUnit`,
  `BanachLatticeAlgebra.CentralOperator.instIsNonnegElemOne`,
  `BanachLatticeAlgebra.CentralOperator.abs_apply_of_nonneg`,
  `BanachLatticeAlgebra.CentralOperator.abs_apply_abs`,
  `BanachLatticeAlgebra.CentralOperator.exists_algEquiv_continuousMap`,
  `BanachLatticeAlgebra.CentralOperator.isUnit_toContinuousLinearMap_iff`,
  `BanachLatticeAlgebra.CentralOperator.isUnit_toRegularOperator_iff`,
  `BanachLatticeAlgebra.CentralOperator.range_toRegularOperator_eq_orderUnitSubmodule_one`,
  `BanachLatticeAlgebra.CentralOperator.equivOrderUnitIdealOne`
-/

@[expose] public section
open Filter Metric Topology
open BanachLatticeAlgebra (IsLatticeOrderedRing IsNonnegElem
  isArchimedeanLatticeGroup_of_hasSolidNorm orderUnitSubmodule mem_orderUnitSubmodule_self
  OrderUnitIdeal RegularOperator)
universe u

/-! ### Section 1: Central Operators, Orthomorphisms, and the Abramovich–Veksler–Koldunov Theorem -/
namespace ContinuousLinearMap
section Definitions
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

/-- A continuous linear operator `T : X →L[ℝ] X` on a normed lattice `X` is *central* if there
exists `r > 0` such that `|T x| ≤ r • |x|` for every `x : X`. -/
def IsCentral (T : X →L[ℝ] X) : Prop := ∃ r > (0 : ℝ), ∀ x : X, |T x| ≤ r • |x|
theorem isCentral_def (T : X →L[ℝ] X) :
    T.IsCentral = (∃ r > (0 : ℝ), ∀ x : X, |T x| ≤ r • |x|) := rfl
@[simp, grind =] theorem isCentral_iff {T : X →L[ℝ] X} :
    T.IsCentral ↔ ∃ r > (0 : ℝ), ∀ x : X, |T x| ≤ r • |x| := Iff.rfl

/-- The identity continuous linear operator is central. -/
theorem isCentral_id : (ContinuousLinearMap.id ℝ X).IsCentral := ⟨1, zero_lt_one, fun x ↦ by simp⟩
/-- The multiplicative unit `1 : X →L[ℝ] X` is central. -/
theorem isCentral_one : (1 : X →L[ℝ] X).IsCentral := isCentral_id
/-- Central operators are closed under negation. -/
theorem IsCentral.neg {T : X →L[ℝ] X} (hT : T.IsCentral) : (-T).IsCentral :=
  let ⟨r, hr, hbd⟩ := hT; ⟨r, hr, fun x ↦ by simpa only [neg_apply, abs_neg] using hbd x⟩

/-- A continuous linear operator `T : X →L[ℝ] X` is an *orthomorphism* if `|x| ⊓ |y| = 0` implies
`|x| ⊓ |T y| = 0` for all `x, y : X`. -/
def IsOrthomorphism (T : X →L[ℝ] X) : Prop := ∀ ⦃x y : X⦄, |x| ⊓ |y| = 0 → |x| ⊓ |T y| = 0
theorem isOrthomorphism_def (T : X →L[ℝ] X) :
    T.IsOrthomorphism = (∀ ⦃x y : X⦄, |x| ⊓ |y| = 0 → |x| ⊓ |T y| = 0) := rfl
@[simp, grind =] theorem isOrthomorphism_iff {T : X →L[ℝ] X} :
    T.IsOrthomorphism ↔ ∀ ⦃x y : X⦄, |x| ⊓ |y| = 0 → |x| ⊓ |T y| = 0 := Iff.rfl

/-- Symmetric disjointness preservation for an orthomorphism: `|x| ⊓ |y| = 0 → |T x| ⊓ |y| = 0`. -/
theorem IsOrthomorphism.abs_apply_inf_eq_zero {T : X →L[ℝ] X} (hT : T.IsOrthomorphism)
    {x y : X} (hxy : |x| ⊓ |y| = 0) : |T x| ⊓ |y| = 0 := by
  rw [inf_comm]; exact hT (by rwa [inf_comm])

/-- A continuous linear operator `T : X →L[ℝ] X` is *band preserving* if `T(B) ⊆ B` for every
band `B : Submodule ℝ X`. -/
def IsBandPreserving (T : X →L[ℝ] X) : Prop :=
  ∀ (B : Submodule ℝ X), VectorLattice.IsBand B → ∀ ⦃x : X⦄, x ∈ B → T x ∈ B
theorem isBandPreserving_def (T : X →L[ℝ] X) :
    T.IsBandPreserving =
      (∀ (B : Submodule ℝ X), VectorLattice.IsBand B → ∀ ⦃x : X⦄, x ∈ B → T x ∈ B) := rfl
@[simp, grind =] theorem isBandPreserving_iff {T : X →L[ℝ] X} :
    T.IsBandPreserving ↔
      ∀ (B : Submodule ℝ X), VectorLattice.IsBand B → ∀ ⦃x : X⦄, x ∈ B → T x ∈ B := Iff.rfl

end Definitions

section OrderedClosure
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]

/-- `T : X →L[ℝ] X` is central if and only if `|T x| ≤ r • |x|` for some nonnegative `r ≥ 0`. -/
theorem isCentral_iff_exists_nonneg {T : X →L[ℝ] X} :
    T.IsCentral ↔ ∃ r : ℝ, 0 ≤ r ∧ ∀ x : X, |T x| ≤ r • |x| :=
  ⟨fun ⟨r, hr, hbd⟩ ↦ ⟨r, hr.le, hbd⟩,
   fun ⟨r, hr, hbd⟩ ↦ ⟨r + 1, by linarith, fun x ↦
     (hbd x).trans (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right (abs_nonneg x))⟩⟩
/-- The zero continuous linear operator is central. -/
theorem isCentral_zero : (0 : X →L[ℝ] X).IsCentral :=
  ⟨1, zero_lt_one, fun x ↦ by simp [abs_nonneg x]⟩
/-- Central operators are closed under addition. -/
theorem IsCentral.add {S T : X →L[ℝ] X} (hS : S.IsCentral) (hT : T.IsCentral) :
    (S + T).IsCentral := by
  obtain ⟨r₁, hr₁, h₁⟩ := hS; obtain ⟨r₂, hr₂, h₂⟩ := hT
  exact ⟨r₁ + r₂, add_pos hr₁ hr₂, fun x ↦
    (abs_add_le (S x) (T x)).trans ((add_le_add (h₁ x) (h₂ x)).trans_eq (add_smul r₁ r₂ |x|).symm)⟩
/-- Central operators are closed under subtraction. -/
theorem IsCentral.sub {S T : X →L[ℝ] X} (hS : S.IsCentral) (hT : T.IsCentral) :
    (S - T).IsCentral := sub_eq_add_neg S T ▸ hS.add hT.neg
end OrderedClosure

section CompClosure
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [PosSMulMono ℝ X]

/-- Central operators are closed under composition. -/
theorem IsCentral.comp {S T : X →L[ℝ] X} (hS : S.IsCentral) (hT : T.IsCentral) :
    (S.comp T).IsCentral := by
  obtain ⟨r₁, hr₁, h₁⟩ := hS; obtain ⟨r₂, hr₂, h₂⟩ := hT
  exact ⟨r₁ * r₂, mul_pos hr₁ hr₂, fun x ↦
    (h₁ (T x)).trans ((smul_le_smul_of_nonneg_left (h₂ x) hr₁.le).trans_eq
      (mul_smul r₁ r₂ |x|).symm)⟩
/-- Central operators are closed under operator multiplication. -/
theorem IsCentral.mul {S T : X →L[ℝ] X} (hS : S.IsCentral) (hT : T.IsCentral) :
    (S * T).IsCentral := hS.comp hT
end CompClosure

section VectorLatticeClosure
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- Central operators are closed under real scalar multiplication. -/
theorem IsCentral.smul (c : ℝ) {T : X →L[ℝ] X} (hT : T.IsCentral) : (c • T).IsCentral := by
  obtain ⟨r, hr, hbd⟩ := hT
  refine isCentral_iff_exists_nonneg.mpr ⟨|c| * r, mul_nonneg (abs_nonneg c) hr.le, fun x ↦ ?_⟩
  rw [smul_apply, VectorLattice.abs_smul, mul_smul]
  exact smul_le_smul_of_nonneg_left (hbd x) (abs_nonneg c)
/-- Central operators are closed under `ℕ`-scalar multiplication. -/
theorem IsCentral.nsmul (n : ℕ) {T : X →L[ℝ] X} (hT : T.IsCentral) : (n • T).IsCentral := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]; exact hT.smul n
/-- Central operators are closed under `ℤ`-scalar multiplication. -/
theorem IsCentral.zsmul (z : ℤ) {T : X →L[ℝ] X} (hT : T.IsCentral) : (z • T).IsCentral := by
  rw [← Int.cast_smul_eq_zsmul ℝ]; exact hT.smul z
/-- Every central operator is a regular operator (`T = (r • 1 + T) - r • 1`). -/
theorem IsCentral.isRegular {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] {T : Y →L[ℝ] Y} (hT : T.IsCentral) : T.IsRegular := by
  obtain ⟨r, hr, hbd⟩ := hT
  refine ⟨r • (1 : Y →L[ℝ] Y) + T, r • (1 : Y →L[ℝ] Y),
    (isPositiveLinearMap_iff _).mpr fun x hx ↦ ?_,
    (isPositiveLinearMap_iff _).mpr fun x hx ↦ smul_nonneg hr.le hx, by abel⟩
  have hneg : -(r • x) ≤ T x :=
    (neg_le_neg (by simpa only [abs_of_nonneg hx] using hbd x)).trans (neg_le.mp (neg_le_abs _))
  simpa only [add_apply, smul_apply, one_apply_eq_self] using neg_le_iff_add_nonneg'.mp hneg
/-- Every central operator is an orthomorphism. -/
theorem IsCentral.isOrthomorphism {T : X →L[ℝ] X} (hT : T.IsCentral) : T.IsOrthomorphism := by
  obtain ⟨r, _, hbd⟩ := hT; intro x y hxy
  exact VectorLattice.disjoint_of_abs_le_right ((hbd y).trans (le_abs_self (r • |y|)))
    (VectorLattice.disjoint_smul_right r (VectorLattice.disjoint_abs_right.mpr hxy))
/-- Every band-preserving operator is an orthomorphism. -/
theorem IsBandPreserving.isOrthomorphism {T : X →L[ℝ] X} (hT : T.IsBandPreserving) :
    T.IsOrthomorphism := by
  intro x y hxy
  have hy_mem : y ∈ VectorLattice.disjointComplementSubmodule {x} := fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; exact ((VectorLattice.disjoint_iff x y).mpr hxy).symm
  have hle : VectorLattice.principalBand y ≤ VectorLattice.disjointComplementSubmodule {x} :=
    (VectorLattice.principalBand_le_iff
      (VectorLattice.isBand_disjointComplementSubmodule {x})).mpr hy_mem
  exact (hle (hT (VectorLattice.principalBand y) (VectorLattice.isBand_principalBand y)
    (VectorLattice.mem_principalBand_self y)) x (Set.mem_singleton x)).symm
end VectorLatticeClosure

section AVKEquivalence
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Every band projection on a real normed Riesz space is central. -/
theorem IsBandProjection.isCentral {P : X →L[ℝ] X} (hP : P.IsBandProjection) : P.IsCentral := by
  obtain ⟨B, hB, rfl⟩ := hP
  exact ⟨1, zero_lt_one, fun x ↦ by
    simpa only [one_smul, VectorLattice.bandProjCLM_apply] using
      (VectorLattice.isFragment_bandProj B hB x).abs_le⟩

/-- In a real normed Riesz space, every orthomorphism preserves bands. -/
theorem IsOrthomorphism.isBandPreserving {T : X →L[ℝ] X} (hT : T.IsOrthomorphism) :
    T.IsBandPreserving := by
  let _ : IsArchimedeanLatticeGroup X := isArchimedeanLatticeGroup_of_hasSolidNorm
  intro B hB y hy
  rw [VectorLattice.isBand_iff_eq_doubleDisjointComplement.mp hB,
    VectorLattice.mem_disjointComplementSubmodule_iff]
  exact fun z hz ↦
    (VectorLattice.disjoint_iff (T y) z).mpr (hT.abs_apply_inf_eq_zero (hz y hy).symm)

omit [NormedSpace ℝ X] [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma le_of_le_add_of_inf_eq_zero {u a b : X} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : u ≤ a + b) (hdisj : u ⊓ b = 0) : u ≤ a := by
  calc u = (a + b) ⊓ u := (inf_eq_right.mpr hle).symm
    _ ≤ (a ⊓ u) + (b ⊓ u) := inf_add_le_add_inf ha hb hu
    _ = a ⊓ u := by rw [inf_comm b u, hdisj, add_zero]
    _ ≤ a := inf_le_left

/-- **Abramovich–Veksler–Koldunov Norm Bound**: on any real normed Riesz space `X`, every
continuous orthomorphism `T : X →L[ℝ] X` satisfies `|T x| ≤ ‖T‖ • |x|` for all `x : X`. -/
theorem IsOrthomorphism.abs_apply_le_opNorm_smul {T : X →L[ℝ] X} (hT : T.IsOrthomorphism)
    (x : X) : |T x| ≤ ‖T‖ • |x| := by
  let _ : IsArchimedeanLatticeGroup X := isArchimedeanLatticeGroup_of_hasSolidNorm
  have hnonneg : ∀ {v : X}, 0 ≤ v → |T v| ≤ ‖T‖ • v := fun {v} hv ↦ by
    refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hv fun ε hε ↦ ?_
    set r : ℝ := ‖T‖ + ε; set μ : ℝ := (‖T‖ + r) / 2
    have hT0 : 0 ≤ ‖T‖ := norm_nonneg T
    have hTμ : ‖T‖ < μ := by dsimp [μ, r]; linarith
    have hμr : μ < r := by dsimp [μ, r]; linarith
    have hμ_pos : 0 < μ := hT0.trans_lt hTμ
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hq_nonneg : 0 ≤ ‖T‖ / μ := div_nonneg hT0 hμ_pos.le
    have hq_lt : ‖T‖ / μ < 1 := (div_lt_one hμ_pos).mpr hTμ
    set u : X := (|T v| - r • v)⁺; have hu0 : 0 ≤ u := posPart_nonneg _
    have hstep : ∀ {z : X}, 0 ≤ z → u ≤ (|T z| - r • z)⁺ →
        let z' := z ⊓ (μ⁻¹ • |T z|)
        0 ≤ z' ∧ u ≤ (|T z'| - r • z')⁺ ∧ ‖z'‖ ≤ (‖T‖ / μ) * ‖z‖ := fun {z} hz huz ↦ by
      set z' : X := z ⊓ (μ⁻¹ • |T z|); set y' : X := (z - μ⁻¹ • |T z|)⁺
      have hz'0 : 0 ≤ z' := le_inf hz (smul_nonneg (inv_nonneg.mpr hμ_pos.le) (abs_nonneg _))
      have hy'0 : 0 ≤ y' := posPart_nonneg _
      have hsub : z - z' = y' := by
        change z - (z ⊓ (μ⁻¹ • |T z|)) = (z - μ⁻¹ • |T z|) ⊔ 0
        rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, sup_comm, ← sub_eq_add_neg]
      have hzy : z = z' + y' := by rw [← hsub, add_sub_cancel]
      have hu_le_μ : u ≤ (|T z| - μ • z)⁺ := huz.trans <| sup_le_sup_right
        (sub_le_sub_left (smul_le_smul_of_nonneg_right hμr.le hz) |T z|) 0
      have hμy' : μ • y' = (|T z| - μ • z)⁻ := by
        rw [← VectorLattice.posPart_smul_of_nonneg hμ_pos.le, smul_sub, smul_inv_smul₀ hμ_pos.ne',
          posPart_def, negPart_def, neg_sub]
      have hdisj_μ : VectorLattice.Disjoint u (μ • y') := by
        rw [VectorLattice.disjoint_iff_of_nonneg hu0 (smul_nonneg hμ_pos.le hy'0), hμy']
        exact le_antisymm
          ((inf_le_inf_right _ hu_le_μ).trans_eq (posPart_inf_negPart_eq_zero _))
          (le_inf hu0 (negPart_nonneg _))
      have hdisj_y' : |u| ⊓ |y'| = 0 := by
        simpa [inv_smul_smul₀ hμ_pos.ne'] using VectorLattice.disjoint_smul_right μ⁻¹ hdisj_μ
      have hdisj_Ty' : u ⊓ |T y'| = 0 := by rw [← abs_of_nonneg hu0]; exact hT hdisj_y'
      have hsub_le : |T z| - r • z ≤ (|T z'| - r • z')⁺ + |T y'| := by
        calc |T z| - r • z = |T (z' + y')| - (r • z' + r • y') := by rw [hzy, smul_add]
          _ ≤ |T (z' + y')| - r • z' :=
              sub_le_sub_left (le_add_of_nonneg_right (smul_nonneg hr_nonneg hy'0)) _
          _ ≤ (|T z'| + |T y'|) - r • z' :=
              sub_le_sub_right (map_add T z' y' ▸ abs_add_le (T z') (T y')) _
          _ = (|T z'| - r • z') + |T y'| := by abel
          _ ≤ (|T z'| - r • z')⁺ + |T y'| := add_le_add_left le_sup_left _
      have hu_z' : u ≤ (|T z'| - r • z')⁺ := le_of_le_add_of_inf_eq_zero hu0 (posPart_nonneg _)
        (abs_nonneg _) (huz.trans (sup_le hsub_le (add_nonneg (posPart_nonneg _) (abs_nonneg _))))
        hdisj_Ty'
      have h1 := norm_le_norm_of_nonneg_of_le hz'0 (inf_le_right : z' ≤ μ⁻¹ • |T z|)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_pos), norm_abs_eq_norm] at h1
      exact ⟨hz'0, hu_z', h1.trans ((mul_le_mul_of_nonneg_left (T.le_opNorm z)
        (inv_nonneg.mpr hμ_pos.le)).trans_eq (by ring))⟩
    let zSeq : ℕ → X := fun k ↦ Nat.rec v (fun _ w ↦ w ⊓ (μ⁻¹ • |T w|)) k
    have hzSeq : ∀ k : ℕ, 0 ≤ zSeq k ∧ u ≤ (|T (zSeq k)| - r • zSeq k)⁺ ∧
        ‖zSeq k‖ ≤ (‖T‖ / μ) ^ k * ‖v‖ := fun k ↦ by
      induction k with
      | zero => exact ⟨hv, le_rfl, by simp [zSeq]⟩
      | succ k ih =>
        obtain ⟨hk0, hku, hknorm⟩ := ih; obtain ⟨hk'0, hk'u, hk'norm⟩ := hstep hk0 hku
        exact ⟨hk'0, hk'u, hk'norm.trans ((mul_le_mul_of_nonneg_left hknorm hq_nonneg).trans_eq
          (by rw [pow_succ', mul_assoc]))⟩
    have hu_norm_le : ∀ k : ℕ, ‖u‖ ≤ (‖T‖ * ‖v‖) * (‖T‖ / μ) ^ k := fun k ↦ by
      obtain ⟨hk0, hku, hknorm⟩ := hzSeq k
      have h1 := norm_le_norm_of_nonneg_of_le hu0
        (hku.trans (sup_le (sub_le_self _ (smul_nonneg hr_nonneg hk0)) (abs_nonneg _)))
      rw [norm_abs_eq_norm] at h1
      exact h1.trans ((T.le_opNorm (zSeq k)).trans
        ((mul_le_mul_of_nonneg_left hknorm hT0).trans_eq (by ring)))
    have htend : Tendsto (fun k : ℕ ↦ (‖T‖ * ‖v‖) * (‖T‖ / μ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul (‖T‖ * ‖v‖)
    have hu_eq : u = 0 :=
      norm_eq_zero.mp (le_antisymm (ge_of_tendsto' htend hu_norm_le) (norm_nonneg u))
    simpa only [r, add_smul] using sub_nonpos.mp (posPart_eq_zero.mp hu_eq)
  calc |T x| = |T x⁺ + (-T x⁻)| := by rw [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]
    _ ≤ |T x⁺| + |T x⁻| := (abs_add_le (T x⁺) (-T x⁻)).trans_eq (by rw [abs_neg])
    _ ≤ ‖T‖ • x⁺ + ‖T‖ • x⁻ :=
        add_le_add (hnonneg (posPart_nonneg x)) (hnonneg (negPart_nonneg x))
    _ = ‖T‖ • |x| := by rw [← smul_add, posPart_add_negPart]

/-- Every continuous orthomorphism on a real normed Riesz space is central. -/
theorem IsOrthomorphism.isCentral {T : X →L[ℝ] X} (hT : T.IsOrthomorphism) : T.IsCentral :=
  isCentral_iff_exists_nonneg.mpr ⟨‖T‖, norm_nonneg T, hT.abs_apply_le_opNorm_smul⟩
/-- **Sharp Operator-Norm Bound for Central Operators**: `|T x| ≤ ‖T‖ • |x|` for all `x : X`. -/
theorem IsCentral.abs_apply_le_opNorm_smul {T : X →L[ℝ] X} (hT : T.IsCentral) (x : X) :
    |T x| ≤ ‖T‖ • |x| := hT.isOrthomorphism.abs_apply_le_opNorm_smul x
/-- Every central operator on a real normed Riesz space preserves bands. -/
theorem IsCentral.isBandPreserving {T : X →L[ℝ] X} (hT : T.IsCentral) : T.IsBandPreserving :=
  hT.isOrthomorphism.isBandPreserving
/-- Every band-preserving continuous linear operator on a real normed Riesz space is central. -/
theorem IsBandPreserving.isCentral {T : X →L[ℝ] X} (hT : T.IsBandPreserving) : T.IsCentral :=
  hT.isOrthomorphism.isCentral

/-- **Abramovich–Veksler–Koldunov Theorem (`IsCentral ↔ IsOrthomorphism`)**. -/
theorem isCentral_iff_isOrthomorphism {T : X →L[ℝ] X} : T.IsCentral ↔ T.IsOrthomorphism :=
  ⟨IsCentral.isOrthomorphism, IsOrthomorphism.isCentral⟩
/-- **Abramovich–Veksler–Koldunov Theorem (`IsOrthomorphism ↔ IsBandPreserving`)**. -/
theorem isOrthomorphism_iff_isBandPreserving {T : X →L[ℝ] X} :
    T.IsOrthomorphism ↔ T.IsBandPreserving :=
  ⟨IsOrthomorphism.isBandPreserving, IsBandPreserving.isOrthomorphism⟩
/-- **Abramovich–Veksler–Koldunov Theorem (`IsCentral ↔ IsBandPreserving`)**. -/
theorem isCentral_iff_isBandPreserving {T : X →L[ℝ] X} : T.IsCentral ↔ T.IsBandPreserving :=
  ⟨IsCentral.isBandPreserving, IsBandPreserving.isCentral⟩
/-- Operator-norm characterization `T.IsCentral ↔ ∀ x, |T x| ≤ ‖T‖ • |x|`. -/
theorem isCentral_iff_abs_apply_le_opNorm_smul {T : X →L[ℝ] X} :
    T.IsCentral ↔ ∀ x : X, |T x| ≤ ‖T‖ • |x| :=
  ⟨fun hT ↦ hT.abs_apply_le_opNorm_smul,
   fun h ↦ isCentral_iff_exists_nonneg.mpr ⟨‖T‖, norm_nonneg T, h⟩⟩

/-- The set `{T : X →L[ℝ] X | T.IsCentral}` is norm-closed in `X →L[ℝ] X`. -/
theorem isClosed_setOf_isCentral : IsClosed {T : X →L[ℝ] X | T.IsCentral} := by
  have habs_cont : Continuous (fun z : X ↦ |z|) := continuous_id.sup continuous_neg
  have hset : {T : X →L[ℝ] X | T.IsCentral} =
      ⋂ x : X, {T : X →L[ℝ] X | |T x| ≤ ‖T‖ • |x|} := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_iInter, isCentral_iff_abs_apply_le_opNorm_smul]
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_le
    (habs_cont.comp (ContinuousLinearMap.apply ℝ X x).continuous)
    (continuous_norm.smul continuous_const)

end AVKEquivalence
end ContinuousLinearMap

/-! ### Section 3: The Principal-Unit Ideal `OrderUnitIdeal (1 : A)` in Banach Lattice Algebras -/

namespace BanachLatticeAlgebra

section OrderUnitSubmoduleCasts
variable {A : Type*} [Ring A] [Lattice A] [IsOrderedAddMonoid A] [Algebra ℝ A] [PosSMulMono ℝ A]

/-- When `0 ≤ (1 : A)`, natural-number casts `(n : A)` belong to `orderUnitSubmodule (1 : A)`. -/
theorem natCast_mem_orderUnitSubmodule_one (h1 : (0 : A) ≤ 1) (n : ℕ) :
    (n : A) ∈ orderUnitSubmodule (1 : A) := by
  have heq : (n : A) = (n : ℝ) • (1 : A) := by rw [Nat.cast_smul_eq_nsmul, nsmul_one]
  exact ⟨n, Nat.cast_nonneg n, by rw [heq, abs_of_nonneg (smul_nonneg (Nat.cast_nonneg n) h1)]⟩

/-- When `0 ≤ (1 : A)`, integer casts `(z : A)` belong to `orderUnitSubmodule (1 : A)`. -/
theorem intCast_mem_orderUnitSubmodule_one (h1 : (0 : A) ≤ 1) (z : ℤ) :
    (z : A) ∈ orderUnitSubmodule (1 : A) := by
  have heq : (z : A) = (z : ℝ) • (1 : A) := by rw [Int.cast_smul_eq_zsmul, zsmul_one]
  exact ⟨|(z : ℝ)|, abs_nonneg _, by rw [heq, VectorLattice.abs_smul, abs_of_nonneg h1]⟩

end OrderUnitSubmoduleCasts

section OrderUnitSubmoduleAlgebra
variable {A : Type*} [Ring A] [Lattice A] [IsOrderedAddMonoid A] [IsLatticeOrderedRing A]
  [Algebra ℝ A] [PosSMulMono ℝ A]

/-- When `0 ≤ (1 : A)`, `orderUnitSubmodule (1 : A)` is closed under multiplication. -/
theorem mul_mem_orderUnitSubmodule_one (h1 : (0 : A) ≤ 1) {x y : A}
    (hx : x ∈ orderUnitSubmodule (1 : A)) (hy : y ∈ orderUnitSubmodule (1 : A)) :
    x * y ∈ orderUnitSubmodule (1 : A) := by
  obtain ⟨r₁, hr₁, hrx⟩ := hx; obtain ⟨r₂, hr₂, hry⟩ := hy
  refine ⟨r₁ * r₂, _root_.mul_nonneg hr₁ hr₂, ?_⟩
  calc |x * y| ≤ |x| * |y| := abs_mul_le x y
    _ ≤ (r₁ • (1 : A)) * |y| := mul_le_mul_of_nonneg_right hrx (abs_nonneg y)
    _ ≤ (r₁ • (1 : A)) * (r₂ • (1 : A)) := mul_le_mul_of_nonneg_left hry (smul_nonneg hr₁ h1)
    _ = (r₁ * r₂) • (1 : A) := by rw [smul_mul_smul_comm, mul_one]

/-- When `0 ≤ (1 : A)`, `orderUnitSubmodule (1 : A)` is closed under natural powers. -/
theorem pow_mem_orderUnitSubmodule_one (h1 : (0 : A) ≤ 1) {x : A}
    (hx : x ∈ orderUnitSubmodule (1 : A)) : ∀ n : ℕ, x ^ n ∈ orderUnitSubmodule (1 : A)
  | 0 => by rw [pow_zero]; exact mem_orderUnitSubmodule_self h1
  | n + 1 => pow_succ x n ▸
      mul_mem_orderUnitSubmodule_one h1 (pow_mem_orderUnitSubmodule_one h1 hx n) hx

end OrderUnitSubmoduleAlgebra

namespace OrderUnitIdeal

section OneAndCasts
variable {A : Type*} [Ring A] [Lattice A] [IsOrderedAddMonoid A] [Algebra ℝ A] [PosSMulMono ℝ A]
  [h1 : IsNonnegElem (1 : A)]
instance instOne : One (OrderUnitIdeal (1 : A)) := ⟨unit (1 : A)⟩
instance instNatCast : NatCast (OrderUnitIdeal (1 : A)) :=
  ⟨fun n ↦ ⟨n, natCast_mem_orderUnitSubmodule_one h1.nonneg n⟩⟩
instance instIntCast : IntCast (OrderUnitIdeal (1 : A)) :=
  ⟨fun z ↦ ⟨z, intCast_mem_orderUnitSubmodule_one h1.nonneg z⟩⟩
@[simp, grind =] theorem val_one : (1 : OrderUnitIdeal (1 : A)).val = 1 := rfl
@[simp, grind =] theorem unit_one_eq_one : unit (1 : A) = 1 := rfl
@[simp, grind =] theorem val_natCast (n : ℕ) : (n : OrderUnitIdeal (1 : A)).val = n := rfl
@[simp, grind =] theorem val_intCast (z : ℤ) : (z : OrderUnitIdeal (1 : A)).val = z := rfl
end OneAndCasts

section AlgebraicRing
variable {A : Type*} [Ring A] [Lattice A] [IsOrderedAddMonoid A] [IsLatticeOrderedRing A]
  [Algebra ℝ A] [PosSMulMono ℝ A] [h1 : IsNonnegElem (1 : A)]
instance instMul : Mul (OrderUnitIdeal (1 : A)) :=
  ⟨fun x y ↦ ⟨x.val * y.val, mul_mem_orderUnitSubmodule_one h1.nonneg x.2 y.2⟩⟩
instance instPow : Pow (OrderUnitIdeal (1 : A)) ℕ :=
  ⟨fun x n ↦ ⟨x.val ^ n, pow_mem_orderUnitSubmodule_one h1.nonneg x.2 n⟩⟩
@[simp, grind =] theorem val_mul (x y : OrderUnitIdeal (1 : A)) :
    (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_pow (x : OrderUnitIdeal (1 : A)) (n : ℕ) :
    (x ^ n).val = x.val ^ n := rfl
/-- Associative unital ring structure on `OrderUnitIdeal (1 : A)`. -/
instance instRing : Ring (OrderUnitIdeal (1 : A)) :=
  { OrderUnitIdeal.instAddCommGroup with
    one := 1, mul := (· * ·), npow := fun n x ↦ x ^ n, natCast := Nat.cast, intCast := Int.cast
    one_mul := fun x ↦ OrderUnitIdeal.ext (one_mul x.val)
    mul_one := fun x ↦ OrderUnitIdeal.ext (mul_one x.val)
    mul_assoc := fun x y z ↦ OrderUnitIdeal.ext (mul_assoc x.val y.val z.val)
    zero_mul := fun x ↦ OrderUnitIdeal.ext (zero_mul x.val)
    mul_zero := fun x ↦ OrderUnitIdeal.ext (mul_zero x.val)
    left_distrib := fun x y z ↦ OrderUnitIdeal.ext (mul_add x.val y.val z.val)
    right_distrib := fun x y z ↦ OrderUnitIdeal.ext (add_mul x.val y.val z.val)
    npow_zero := fun x ↦ OrderUnitIdeal.ext (pow_zero x.val)
    npow_succ := fun n x ↦ OrderUnitIdeal.ext (pow_succ x.val n)
    natCast_zero := OrderUnitIdeal.ext Nat.cast_zero
    natCast_succ := fun n ↦ OrderUnitIdeal.ext (Nat.cast_succ n)
    intCast_ofNat := fun n ↦ OrderUnitIdeal.ext (Int.cast_natCast n)
    intCast_negSucc := fun n ↦ OrderUnitIdeal.ext (Int.cast_negSucc n) }
/-- Unital `ℝ`-algebra structure on `OrderUnitIdeal (1 : A)`. -/
instance instAlgebra : Algebra ℝ (OrderUnitIdeal (1 : A)) :=
  Algebra.ofModule (fun c x y ↦ OrderUnitIdeal.ext (smul_mul_assoc c x.val y.val))
    (fun c x y ↦ OrderUnitIdeal.ext (mul_smul_comm c x.val y.val))
/-- `OrderUnitIdeal (1 : A)` is a lattice-ordered ring. -/
instance instIsLatticeOrderedRing : IsLatticeOrderedRing (OrderUnitIdeal (1 : A)) where
  mul_nonneg _ _ hx hy := IsLatticeOrderedRing.mul_nonneg (A := A) hx hy
end AlgebraicRing

section NormedAlgebraStructure
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [Lattice A]
  [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]
  [h1 : IsNonnegElem (1 : A)]
/-- Submultiplicativity of the order-unit gauge norm on `OrderUnitIdeal (1 : A)`. -/
theorem norm_mul_le (x y : OrderUnitIdeal (1 : A)) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← abs_val_le_smul_iff (_root_.mul_nonneg (norm_nonneg x) (norm_nonneg y)), val_mul]
  calc |x.val * y.val| ≤ |x.val| * |y.val| := abs_mul_le x.val y.val
    _ ≤ (‖x‖ • (1 : A)) * |y.val| :=
        mul_le_mul_of_nonneg_right (abs_val_le_norm_smul x) (abs_nonneg _)
    _ ≤ (‖x‖ • (1 : A)) * (‖y‖ • (1 : A)) :=
        mul_le_mul_of_nonneg_left (abs_val_le_norm_smul y)
          (smul_nonneg (norm_nonneg x) h1.nonneg)
    _ = (‖x‖ * ‖y‖) • (1 : A) := by rw [smul_mul_smul_comm, mul_one]
noncomputable instance instNormedRing : NormedRing (OrderUnitIdeal (1 : A)) where
  dist_eq := NormedAddCommGroup.dist_eq; norm_mul_le := norm_mul_le
noncomputable instance instNormedAlgebra : NormedAlgebra ℝ (OrderUnitIdeal (1 : A)) where
  norm_smul_le := norm_smul_le
instance instNormOneClass [Nontrivial A] : NormOneClass (OrderUnitIdeal (1 : A)) where
  norm_one := norm_unit (one_ne_zero (α := A))
/-- When `A` is nontrivial, `OrderUnitIdeal (1 : A)` is an `AM`-algebra with unit `1`. -/
instance instIsAMAlgebraWithUnit [Nontrivial A] :
    IsAMAlgebraWithUnit (OrderUnitIdeal (1 : A)) where
  exists_abs_le_smul_one x :=
    ⟨‖x‖, norm_nonneg x, le_iff.mpr (by simpa using abs_val_le_norm_smul x)⟩
  norm_eq_sInf _ := rfl
/-- When `A` is a complete unital Banach lattice algebra, `OrderUnitIdeal 1` is commutative. -/
instance instCommRing [CompleteSpace A] : CommRing (OrderUnitIdeal (1 : A)) :=
  { OrderUnitIdeal.instRing with
    mul_comm := fun x y ↦ by
      rcases subsingleton_or_nontrivial A with _ | _
      · exact OrderUnitIdeal.ext (Subsingleton.elim _ _)
      · exact mul_comm x y }
/-- **Principal-Unit Ideal Representation (`AlgEquiv` Form)**. -/
theorem exists_algEquiv_continuousMap [CompleteSpace A] [Nontrivial A] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Ψ : OrderUnitIdeal (1 : A) ≃ₐ[ℝ] C(K, ℝ)),
      (∀ x : OrderUnitIdeal (1 : A), ‖Ψ x‖ = ‖x‖) ∧
      (∀ x y : OrderUnitIdeal (1 : A), Ψ (x ⊔ y) = Ψ x ⊔ Ψ y) ∧
      (∀ x y : OrderUnitIdeal (1 : A), Ψ (x ⊓ y) = Ψ x ⊓ Ψ y) :=
  BanachLatticeAlgebra.exists_algEquiv_continuousMap (A := OrderUnitIdeal (1 : A))
end NormedAlgebraStructure
end OrderUnitIdeal

section UnitIdealBandAndInverses
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Lattice A]
  [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]
  [h1 : IsNonnegElem (1 : A)]

/-- Elements of `orderUnitSubmodule (1 : A)` commute under multiplication in `A`. -/
theorem mul_comm_of_mem_orderUnitSubmodule_one {x y : A}
    (hx : x ∈ orderUnitSubmodule (1 : A)) (hy : y ∈ orderUnitSubmodule (1 : A)) :
    x * y = y * x :=
  congr_arg OrderUnitIdeal.val (_root_.mul_comm (⟨x, hx⟩ : OrderUnitIdeal (1 : A)) ⟨y, hy⟩)

private lemma truncSeq_tendsto_and_lub {a : A} (ha : 0 ≤ a) (h1_ne : (1 : A) ≠ 0) :
    ∃ b : A, Tendsto (fun n : ℕ ↦ a ⊓ ((n : ℝ) • (1 : A))) atTop (𝓝 b) ∧
      IsLUB (Set.range fun n : ℕ ↦ a ⊓ ((n : ℝ) • (1 : A))) b := by
  let _ : Nontrivial A := ⟨⟨1, 0, h1_ne⟩⟩
  obtain ⟨K, tK, cK, hK, neK, Φ, hΦ1, hΦmul, hΦsup, hΦinf⟩ :=
    exists_linearIsometryEquiv_continuousMap_mul (A := OrderUnitIdeal (1 : A))
  let aSeq : ℕ → A := fun n ↦ a ⊓ ((n : ℝ) • (1 : A))
  have haSeq_nonneg : ∀ n : ℕ, 0 ≤ aSeq n := fun n ↦
    le_inf ha (smul_nonneg (Nat.cast_nonneg n) h1.nonneg)
  let xSeq : ℕ → OrderUnitIdeal (1 : A) := fun n ↦
    ⟨aSeq n, n, Nat.cast_nonneg n, by rw [abs_of_nonneg (haSeq_nonneg n)]; exact inf_le_right⟩
  have hxSeq_mono : Monotone xSeq := fun n m hnm ↦
    inf_le_inf_left a (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hnm) h1.nonneg)
  have hΦ_mono : Monotone Φ := fun x y hxy ↦ by
    rw [← sup_eq_right] at hxy ⊢; rw [← hΦsup, hxy]
  have hdiff_le : ∀ {n m : ℕ}, 1 ≤ n → n ≤ m →
      aSeq m - aSeq n ≤ (n : ℝ)⁻¹ • (aSeq m * aSeq n) := fun {n m} hn1 hnm ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hinf_eq : xSeq m ⊓ ((n : ℝ) • (1 : OrderUnitIdeal (1 : A))) = xSeq n := by
      ext; change (a ⊓ ((m : ℝ) • 1)) ⊓ ((n : ℝ) • 1) = a ⊓ ((n : ℝ) • 1)
      rw [inf_assoc, inf_eq_right.mpr
        (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hnm) h1.nonneg)]
    suffices hgoal : xSeq m - xSeq n ≤ (n : ℝ)⁻¹ • (xSeq m * xSeq n) from hgoal
    have hΦ_le : Φ (xSeq m - xSeq n) ≤ Φ ((n : ℝ)⁻¹ • (xSeq m * xSeq n)) := fun t ↦ by
      change (Φ (xSeq m - xSeq n)) t ≤ (Φ ((n : ℝ)⁻¹ • (xSeq m * xSeq n))) t
      have hmin : min ((Φ (xSeq m)) t) (n : ℝ) = (Φ (xSeq n)) t := by
        have hpt := congr_arg (fun f : C(K, ℝ) ↦ f t) (hΦinf (xSeq m) ((n : ℝ) • 1))
        rw [hinf_eq, map_smul, hΦ1] at hpt
        simpa only [ContinuousMap.inf_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one] using hpt.symm
      have hv0_raw : (Φ 0 : C(K, ℝ)) t ≤ (Φ (xSeq n)) t :=
        hΦ_mono ((OrderUnitIdeal.le_iff (x := 0) (y := xSeq n)).mpr (haSeq_nonneg n)) t
      have hv0 : 0 ≤ (Φ (xSeq n)) t := by
        simpa only [map_zero, ContinuousMap.zero_apply] using hv0_raw
      have hvu : (Φ (xSeq n)) t ≤ (Φ (xSeq m)) t := hΦ_mono (hxSeq_mono hnm) t
      simp only [map_sub, map_smul, hΦmul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.mul_apply, smul_eq_mul]
      rcases le_or_gt ((Φ (xSeq m)) t) (n : ℝ) with hle_n | hgt_n
      · rw [← hmin, min_eq_left hle_n, sub_self]
        exact _root_.mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (_root_.mul_nonneg (hv0.trans hvu) (hv0.trans hvu))
      · have heq : (Φ (xSeq n)) t = (n : ℝ) := by rw [← hmin, min_eq_right hgt_n.le]
        have hrhs : (n : ℝ)⁻¹ * ((Φ (xSeq m)) t * (Φ (xSeq n)) t) = (Φ (xSeq m)) t := by
          rw [heq, _root_.mul_comm _ (n : ℝ), ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
        rw [hrhs, heq]; linarith
    rw [← sup_eq_right]; apply Φ.injective; rw [hΦsup, sup_eq_right]; exact hΦ_le
  have hcauchy : CauchySeq aSeq := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (‖a‖ ^ 2 / ε)
    refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
    have bound : ∀ {p q : ℕ}, N + 1 ≤ q → q ≤ p → ‖aSeq p - aSeq q‖ < ε := fun {p q} hq hpq ↦ by
      have hq1 : 1 ≤ q := (Nat.succ_pos N).trans_le hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have h1_norm := norm_le_norm_of_nonneg_of_le
        (sub_nonneg.mpr (OrderUnitIdeal.le_iff.mp (hxSeq_mono hpq))) (hdiff_le hq1 hpq)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos)] at h1_norm
      have hp_le : ‖aSeq p‖ ≤ ‖a‖ := norm_le_norm_of_nonneg_of_le (haSeq_nonneg p) inf_le_left
      have hq_le : ‖aSeq q‖ ≤ ‖a‖ := norm_le_norm_of_nonneg_of_le (haSeq_nonneg q) inf_le_left
      have hmul_le : ‖aSeq p * aSeq q‖ ≤ ‖a‖ ^ 2 := (norm_mul_le _ _).trans
        ((mul_le_mul hp_le hq_le (norm_nonneg _) (norm_nonneg a)).trans_eq (sq ‖a‖).symm)
      have htot : ‖aSeq p - aSeq q‖ ≤ (q : ℝ)⁻¹ * ‖a‖ ^ 2 :=
        h1_norm.trans (mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hq_pos.le))
      have hlt_q : ‖a‖ ^ 2 / ε < (q : ℝ) := hN.trans_le (Nat.cast_le.mpr ((Nat.le_succ N).trans hq))
      refine htot.trans_lt ?_
      rw [inv_mul_eq_div, div_lt_iff₀ hq_pos]; linarith [(div_lt_iff₀ hε).mp hlt_q]
    rw [dist_eq_norm]; rcases le_total n m with hnm | hmn
    · exact bound hn hnm
    · rw [norm_sub_rev]; exact bound hm hmn
  obtain ⟨b, hb_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨b, hb_tend, ⟨?_, fun w hw ↦ le_of_tendsto' hb_tend fun n ↦ hw ⟨n, rfl⟩⟩⟩
  rintro _ ⟨n, rfl⟩
  exact ge_of_tendsto hb_tend (eventually_atTop.mpr ⟨n, fun m hm ↦ hxSeq_mono hm⟩)

omit [CompleteSpace A] [IsLatticeOrderedRing A] in
private lemma sub_mem_disjointComplement_principalBand_one {a b : A}
    (hb_lub : IsLUB (Set.range fun n : ℕ ↦ a ⊓ ((n : ℝ) • (1 : A))) b) :
    a - b ∈ VectorLattice.disjointComplement (VectorLattice.principalBand (1 : A) : Set A) := by
  let _ : IsArchimedeanLatticeGroup A := isArchimedeanLatticeGroup_of_hasSolidNorm
  have hba : b ≤ a := hb_lub.2 (by rintro _ ⟨n, rfl⟩; exact inf_le_left)
  have hstep : ∀ n : ℕ, a ⊓ ((n : ℝ) • (1 : A)) ≤ b - ((a - b) ⊓ 1) := fun n ↦
    le_sub_iff_add_le.mpr <| (le_inf
      ((add_le_add (hb_lub.1 ⟨n, rfl⟩) inf_le_left).trans_eq (add_sub_cancel b a))
      (by rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          exact add_le_add inf_le_right inf_le_right)).trans (hb_lub.1 ⟨n + 1, rfl⟩)
  have hadd : b + ((a - b) ⊓ 1) ≤ b + 0 := by
    rw [add_zero]; exact le_sub_iff_add_le.mp (hb_lub.2 (by rintro _ ⟨n, rfl⟩; exact hstep n))
  have hdisj_one : (a - b) ⊓ (1 : A) = 0 :=
    le_antisymm (le_of_add_le_add_left hadd) (le_inf (sub_nonneg.mpr hba) h1.nonneg)
  rw [VectorLattice.principalBand_eq_doubleDisjointComplement (1 : A),
    VectorLattice.coe_disjointComplementSubmodule, VectorLattice.disjointComplement_idem]
  exact fun z hz ↦ (Set.mem_singleton_iff.mp hz ▸
    (VectorLattice.disjoint_iff_of_nonneg (sub_nonneg.mpr hba) h1.nonneg).mpr hdisj_one)

/-- **Principal-Unit Band Theorem (`principalBand 1`)**: `principalBand (1 : A)` is a projection
band in any complete unital Banach lattice algebra `A` with `0 ≤ (1 : A)`. -/
theorem isProjectionBand_principalBand_one :
    VectorLattice.IsProjectionBand (VectorLattice.principalBand (1 : A)) := by
  let _ : IsArchimedeanLatticeGroup A := isArchimedeanLatticeGroup_of_hasSolidNorm
  rcases eq_or_ne (1 : A) 0 with h1_zero | h1_ne
  · rw [h1_zero, VectorLattice.principalBand_zero]; exact VectorLattice.isProjectionBand_bot
  · refine VectorLattice.isProjectionBand_of_decomp_nonneg fun a ha ↦ ?_
    obtain ⟨b, _, hb_lub⟩ := truncSeq_tendsto_and_lub ha h1_ne
    have hb_mem : b ∈ VectorLattice.principalBand (1 : A) :=
      (VectorLattice.isBand_principalBand (1 : A)).lub_mem (by
        rintro _ ⟨n, rfl⟩
        exact (VectorLattice.isBand_principalBand (1 : A)).isOrderIdeal.mem_of_nonneg_of_le
          (le_inf ha (smul_nonneg (Nat.cast_nonneg n) h1.nonneg)) inf_le_right
          ((VectorLattice.principalBand 1).smul_mem (n : ℝ)
            (VectorLattice.mem_principalBand_self 1))) hb_lub
    exact ⟨b, hb_mem, a - b, sub_mem_disjointComplement_principalBand_one hb_lub,
      (add_sub_cancel b a).symm⟩

/-- **Principal-Unit Ideal Band Equality**: `orderUnitSubmodule (1 : A) = principalBand (1 : A)`. -/
theorem orderUnitSubmodule_one_eq_principalBand :
    orderUnitSubmodule (1 : A) = VectorLattice.principalBand (1 : A) := by
  let B := VectorLattice.principalBand (1 : A)
  have hB : VectorLattice.IsBand B := VectorLattice.isBand_principalBand (1 : A)
  have hle : orderUnitSubmodule (1 : A) ≤ B := fun x ⟨r, hr, hrx⟩ ↦
    hB.isOrderIdeal (hrx.trans (le_abs_self _))
      (B.smul_mem r (VectorLattice.mem_principalBand_self 1))
  refine le_antisymm hle ?_
  rcases eq_or_ne (1 : A) 0 with h1_zero | h1_ne
  · intro x hx; change x ∈ B at hx
    have hB_bot : B = ⊥ := by dsimp [B]; rw [h1_zero, VectorLattice.principalBand_zero]
    rw [hB_bot] at hx; rw [(Submodule.mem_bot ℝ).mp hx]; exact (orderUnitSubmodule 1).zero_mem
  · have hnonneg : ∀ a : A, 0 ≤ a → a ∈ B → a ∈ orderUnitSubmodule (1 : A) := fun a ha haB ↦ by
      obtain ⟨b, hb_tend, hb_lub⟩ := truncSeq_tendsto_and_lub ha h1_ne
      let aSeq : ℕ → A := fun n ↦ a ⊓ ((n : ℝ) • (1 : A))
      have hb_mem : b ∈ B := hB.lub_mem (by
        rintro _ ⟨n, rfl⟩; refine hle ⟨n, Nat.cast_nonneg n, ?_⟩
        rw [abs_of_nonneg (le_inf ha (smul_nonneg (Nat.cast_nonneg n) h1.nonneg))]
        exact inf_le_right) hb_lub
      have hab_zero : a - b = 0 := VectorLattice.disjoint_self_iff.mp
        (sub_mem_disjointComplement_principalBand_one hb_lub (a - b) (B.sub_mem haB hb_mem))
      have ha_tend : Tendsto aSeq atTop (𝓝 a) := sub_eq_zero.mp hab_zero ▸ hb_tend
      let L : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A a
      have hL_ortho : L.IsOrthomorphism := fun x y hxy ↦ by
        have hLn : ∀ n : ℕ, (ContinuousLinearMap.mul ℝ A (aSeq n)).IsCentral := fun n ↦
          ContinuousLinearMap.isCentral_iff_exists_nonneg.mpr ⟨n, Nat.cast_nonneg n, fun z ↦ by
            change |aSeq n * z| ≤ (n : ℝ) • |z|
            calc |aSeq n * z| ≤ |aSeq n| * |z| := abs_mul_le (aSeq n) z
              _ = aSeq n * |z| := by
                  rw [abs_of_nonneg (le_inf ha (smul_nonneg (Nat.cast_nonneg n) h1.nonneg))]
              _ ≤ ((n : ℝ) • 1) * |z| := mul_le_mul_of_nonneg_right inf_le_right (abs_nonneg z)
              _ = (n : ℝ) • |z| := by rw [smul_mul_assoc, one_mul]⟩
        have hcont : Continuous (fun z : A ↦ |x| ⊓ |z * y|) :=
          continuous_const.inf ((continuous_id.sup continuous_neg).comp
            (continuous_id.mul continuous_const))
        exact tendsto_nhds_unique ((hcont.tendsto a).comp ha_tend)
          ((tendsto_const_nhds (x := (0 : A)) (f := atTop)).congr
            fun n ↦ ((hLn n).isOrthomorphism hxy).symm)
      have hbd := hL_ortho.abs_apply_le_opNorm_smul (1 : A)
      change |a * 1| ≤ ‖L‖ • |(1 : A)| at hbd; rw [mul_one, abs_of_nonneg h1.nonneg] at hbd
      exact ⟨‖L‖, norm_nonneg L, hbd⟩
    intro x hxB; rw [← posPart_sub_negPart x]
    exact (orderUnitSubmodule 1).sub_mem
      (hnonneg x⁺ (posPart_nonneg x) (hB.isOrderIdeal.posPart_mem hxB))
      (hnonneg x⁻ (negPart_nonneg x) (hB.isOrderIdeal.negPart_mem hxB))

/-- **Principal-Unit Ideal Projection-Band Theorem**: `orderUnitSubmodule (1 : A)` is a projection
band in `A`. -/
theorem isProjectionBand_orderUnitSubmodule_one :
    VectorLattice.IsProjectionBand (orderUnitSubmodule (1 : A)) :=
  (orderUnitSubmodule_one_eq_principalBand (A := A)).symm ▸ isProjectionBand_principalBand_one

/-- **Inverse-Closedness of `orderUnitSubmodule (1 : A)`**: if `(u : A) ∈ orderUnitSubmodule 1`,
then `(↑u⁻¹ : A) ∈ orderUnitSubmodule 1`. -/
theorem inv_mem_orderUnitSubmodule_one (u : Aˣ) (hu : (u : A) ∈ orderUnitSubmodule (1 : A)) :
    (↑u⁻¹ : A) ∈ orderUnitSubmodule (1 : A) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hdecomp⟩ := isProjectionBand_orderUnitSubmodule_one.2 (↑u⁻¹ : A)
  obtain ⟨r, _, hru⟩ := id hu
  have hua₁ : (u : A) * a₁ ∈ orderUnitSubmodule (1 : A) :=
    mul_mem_orderUnitSubmodule_one h1.nonneg hu ha₁
  have hua₂_mem : (u : A) * a₂ ∈ orderUnitSubmodule (1 : A) := by
    have hmul : (u : A) * (a₁ + a₂) = 1 := by rw [← hdecomp, u.mul_inv]
    rw [mul_add] at hmul; rw [eq_sub_of_add_eq' hmul]
    exact (orderUnitSubmodule 1).sub_mem (mem_orderUnitSubmodule_self h1.nonneg) hua₁
  have hua₂_disj : (u : A) * a₂ ∈
      VectorLattice.disjointComplement (orderUnitSubmodule (1 : A) : Set A) := fun w hw ↦ by
    have habs : |(u : A) * a₂| ≤ |(r • |a₂|)| :=
      (abs_mul_le (u : A) a₂).trans <| (mul_le_mul_of_nonneg_right hru (abs_nonneg a₂)).trans <|
        (by rw [smul_mul_assoc, one_mul] : (r • (1 : A)) * |a₂| = r • |a₂|).le.trans (le_abs_self _)
    exact VectorLattice.disjoint_of_abs_le_left habs
      (VectorLattice.disjoint_smul_left r (VectorLattice.disjoint_abs_left.mpr (ha₂ w hw)))
  have hua₂_zero : (u : A) * a₂ = 0 :=
    VectorLattice.disjoint_self_iff.mp (hua₂_disj ((u : A) * a₂) hua₂_mem)
  have ha₂_zero : a₂ = 0 := by
    calc a₂ = (↑u⁻¹ * (u : A)) * a₂ := by rw [u.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((u : A) * a₂) := mul_assoc _ _ _
      _ = 0 := by rw [hua₂_zero, mul_zero]
  rw [hdecomp, ha₂_zero, add_zero]; exact ha₁
end UnitIdealBandAndInverses

namespace OrderUnitIdeal
/-- **Inverse-Closedness of `OrderUnitIdeal (1 : A)`**: `IsUnit x ↔ IsUnit (x.val : A)`. -/
theorem isUnit_iff_isUnit_val {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [Lattice A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] [IsLatticeOrderedRing A]
    [IsNonnegElem (1 : A)] {x : OrderUnitIdeal (1 : A)} : IsUnit x ↔ IsUnit (x.val : A) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩; subst hv
    exact ⟨⟨(v : OrderUnitIdeal (1 : A)).val, (↑v⁻¹ : OrderUnitIdeal (1 : A)).val,
      congr_arg val v.val_inv, congr_arg val v.inv_val⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hinv_mem := inv_mem_orderUnitSubmodule_one u (hu ▸ x.2)
    exact ⟨⟨x, ⟨↑u⁻¹, hinv_mem⟩, OrderUnitIdeal.ext (by simp [← hu]),
      OrderUnitIdeal.ext (by simp [← hu])⟩, rfl⟩
end OrderUnitIdeal

/-! ### Section 4: Bundled Center `CentralOperator X` and Wickstead's Theorem -/

/-- Bundled central continuous `ℝ`-linear operators $\mathcal{Z}(X)$ on a normed lattice `X`. -/
structure CentralOperator (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] where
  /-- Underlying continuous `ℝ`-linear operator. -/
  toContinuousLinearMap : X →L[ℝ] X
  /-- Certificate that `toContinuousLinearMap` is central. -/
  isCentral' : toContinuousLinearMap.IsCentral
namespace CentralOperator

section Basic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
instance instFunLike : FunLike (CentralOperator X) X X where
  coe T := T.toContinuousLinearMap
  coe_injective S T h := by cases S; cases T; congr; exact DFunLike.coe_injective h
instance instContinuousLinearMapClass : ContinuousLinearMapClass (CentralOperator X) ℝ X X where
  map_add T := map_add T.toContinuousLinearMap
  map_smulₛₗ T := T.toContinuousLinearMap.map_smul'
  map_continuous T := T.toContinuousLinearMap.cont
@[ext] theorem ext {S T : CentralOperator X} (h : ∀ x, S x = T x) : S = T := DFunLike.ext S T h
@[simp, grind =] lemma coe_toContinuousLinearMap (T : CentralOperator X) :
    ⇑T.toContinuousLinearMap = T := rfl
@[simp, grind =] lemma coe_mk (T : X →L[ℝ] X) (hT : T.IsCentral) : ⇑(mk T hT) = T := rfl
@[simp, grind =] lemma mk_apply (T : X →L[ℝ] X) (hT : T.IsCentral) (x : X) : mk T hT x = T x := rfl
@[simp, grind =] lemma toContinuousLinearMap_inj {S T : CentralOperator X} :
    S.toContinuousLinearMap = T.toContinuousLinearMap ↔ S = T :=
  ⟨fun h ↦ ext fun x ↦ DFunLike.congr_fun h x, congr_arg toContinuousLinearMap⟩
/-- Underlying continuous linear map of `T : CentralOperator X` satisfies `IsCentral`. -/
theorem isCentral (T : CentralOperator X) : T.toContinuousLinearMap.IsCentral := T.isCentral'
instance instOne : One (CentralOperator X) := ⟨⟨1, ContinuousLinearMap.isCentral_one⟩⟩
instance instIsOneApply : IsOneApplyEqSelf (CentralOperator X) where
instance instNeg : Neg (CentralOperator X) := ⟨fun T ↦ ⟨-T.1, T.2.neg⟩⟩
instance instIsNegApply : IsNegApply (CentralOperator X) where
@[simp, grind =] lemma toContinuousLinearMap_one :
    (1 : CentralOperator X).toContinuousLinearMap = 1 := rfl
@[simp, grind =] lemma toContinuousLinearMap_neg (T : CentralOperator X) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := rfl
end Basic

section OrderedAddGroup
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
instance instZero : Zero (CentralOperator X) := ⟨⟨0, ContinuousLinearMap.isCentral_zero⟩⟩
instance instIsZeroApply : IsZeroApply (CentralOperator X) where
instance instInhabited : Inhabited (CentralOperator X) := ⟨0⟩
instance instAdd : Add (CentralOperator X) := ⟨fun S T ↦ ⟨S.1 + T.1, S.2.add T.2⟩⟩
instance instIsAddApply : IsAddApply (CentralOperator X) where
instance instSub : Sub (CentralOperator X) := ⟨fun S T ↦ ⟨S.1 - T.1, S.2.sub T.2⟩⟩
instance instIsSubApply : IsSubApply (CentralOperator X) where
@[simp, grind =] lemma toContinuousLinearMap_zero :
    (0 : CentralOperator X).toContinuousLinearMap = 0 := rfl
@[simp, grind =] lemma toContinuousLinearMap_add (S T : CentralOperator X) :
    (S + T).toContinuousLinearMap = S.1 + T.1 := rfl
@[simp, grind =] lemma toContinuousLinearMap_sub (S T : CentralOperator X) :
    (S - T).toContinuousLinearMap = S.1 - T.1 := rfl
/-- Positive-cone partial order `S ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x` on `CentralOperator X`. -/
instance instPartialOrder : PartialOrder (CentralOperator X) where
  le S T := ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 _ hx := (h1 hx).trans (h2 hx)
  le_antisymm S T h1 h2 := ext fun x ↦ by
    rw [← posPart_sub_negPart x, map_sub, map_sub,
      le_antisymm (h1 (posPart_nonneg x)) (h2 (posPart_nonneg x)),
      le_antisymm (h1 (negPart_nonneg x)) (h2 (negPart_nonneg x))]
@[grind =] theorem le_iff {S T : CentralOperator X} :
    S ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x := Iff.rfl
@[grind =] theorem nonneg_iff {T : CentralOperator X} :
    0 ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x := by simp only [le_iff, zero_apply]
/-- A central operator is nonnegative iff its underlying continuous linear map is positive. -/
theorem nonneg_iff_isPositiveLinearMap {T : CentralOperator X} :
    0 ≤ T ↔ IsPositiveLinearMap T.toContinuousLinearMap := nonneg_iff
/-- Every nonnegative central operator is monotone on `X`. -/
theorem monotone_of_nonneg {T : CentralOperator X} (hT : 0 ≤ T) : Monotone T :=
  (nonneg_iff_isPositiveLinearMap.mp hT).monotone
/-- Multiplicative identity `1 : CentralOperator X` is nonnegative. -/
theorem one_nonneg : (0 : CentralOperator X) ≤ 1 := fun _ hx ↦ hx
/-- Positivity `(0 : CentralOperator X) ≤ 1` packaged as `BanachLatticeAlgebra.IsNonnegElem`. -/
instance instIsNonnegElemOne : IsNonnegElem (1 : CentralOperator X) := ⟨one_nonneg⟩
end OrderedAddGroup

section MulOnly
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [PosSMulMono ℝ X]
instance instMul : Mul (CentralOperator X) := ⟨fun T S ↦ ⟨T.1 * S.1, T.2.mul S.2⟩⟩
instance instIsMulApply : IsMulApplyEqComp (CentralOperator X) where
@[simp, grind =] lemma toContinuousLinearMap_mul (T S : CentralOperator X) :
    (T * S).toContinuousLinearMap = T.toContinuousLinearMap * S.toContinuousLinearMap := rfl
end MulOnly

section NormedAlgebraStructure
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
instance instSMulNat : SMul ℕ (CentralOperator X) := ⟨fun n T ↦ ⟨n • T.1, T.2.nsmul n⟩⟩
instance instIsSMulApplyNat : IsSMulApply ℕ (CentralOperator X) where
instance instSMulInt : SMul ℤ (CentralOperator X) := ⟨fun z T ↦ ⟨z • T.1, T.2.zsmul z⟩⟩
instance instIsSMulApplyInt : IsSMulApply ℤ (CentralOperator X) where
instance instSMulReal : SMul ℝ (CentralOperator X) := ⟨fun c T ↦ ⟨c • T.1, T.2.smul c⟩⟩
instance instIsSMulApplyReal : IsSMulApply ℝ (CentralOperator X) where
instance instAddCommGroup : AddCommGroup (CentralOperator X) := FunLike.addCommGroup
instance instModuleReal : Module ℝ (CentralOperator X) := FunLike.module
@[simp, grind =] lemma toContinuousLinearMap_smul (c : ℝ) (T : CentralOperator X) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := rfl
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CentralOperator X) where
  add_le_add_left _ _ h C _ hx := add_le_add_left (h hx) (C _)
instance instPosSMulMono : PosSMulMono ℝ (CentralOperator X) where
  smul_le_smul_of_nonneg_left _ hc _ _ hST _ hx := smul_le_smul_of_nonneg_left (hST hx) hc
/-- Associative unital ring structure on `CentralOperator X`. -/
instance instRing : Ring (CentralOperator X) where
  one_mul T := by ext x; simp
  mul_one T := by ext x; simp
  mul_assoc A B C := by ext x; simp
  zero_mul T := by ext x; simp
  mul_zero T := by ext x; simp
  left_distrib A B C := by ext x; simp
  right_distrib A B C := by ext x; simp
/-- Real unital algebra structure on `CentralOperator X`. -/
instance instAlgebraReal : Algebra ℝ (CentralOperator X) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CentralOperator X) :=
  NormedAddCommGroup.induced (CentralOperator X) (X →L[ℝ] X)
    ({ toFun := toContinuousLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      CentralOperator X →+ (X →L[ℝ] X)) (fun _ _ h ↦ toContinuousLinearMap_inj.mp h)
/-- Definitional formula for the operator norm on `CentralOperator X`. -/
theorem norm_def (T : CentralOperator X) : ‖T‖ = ‖T.toContinuousLinearMap‖ := rfl
@[simp, grind =] theorem norm_toContinuousLinearMap (T : CentralOperator X) :
    ‖T.toContinuousLinearMap‖ = ‖T‖ := rfl
noncomputable instance instNormedSpace : NormedSpace ℝ (CentralOperator X) where
  norm_smul_le c T := norm_smul_le c T.1
noncomputable instance instNormedRing : NormedRing (CentralOperator X) where
  dist_eq := NormedAddCommGroup.dist_eq; norm_mul_le T S := T.1.opNorm_comp_le S.1
noncomputable instance instNormedAlgebra : NormedAlgebra ℝ (CentralOperator X) where
  norm_smul_le := norm_smul_le
instance instNormOneClass [Nontrivial X] : NormOneClass (CentralOperator X) where
  norm_one := norm_one (α := X →L[ℝ] X)
/-- Every bundled central operator decomposes `|T x| = |T x⁺| + |T x⁻|` for all `x : X`. -/
theorem abs_apply_eq_add_posPart_negPart (T : CentralOperator X) (x : X) :
    |T x| = |T x⁺| + |T x⁻| := by
  have horth := T.2.isOrthomorphism
  have hdisj : VectorLattice.Disjoint (T x⁺) (T x⁻) :=
    horth.abs_apply_inf_eq_zero (horth (VectorLattice.disjoint_posPart_negPart x))
  conv_lhs => rw [← posPart_sub_negPart x]
  rw [map_sub, VectorLattice.abs_sub_eq_of_disjoint hdisj]
/-- Canonical embedding of `CentralOperator X` into `RegularOperator X X`. -/
def toRegularOperator (T : CentralOperator X) : RegularOperator X X := ⟨T.1, T.2.isRegular⟩
theorem toRegularOperator_def (T : CentralOperator X) :
    T.toRegularOperator = ⟨T.1, T.2.isRegular⟩ := rfl
@[simp, grind =] theorem toRegularOperator_apply (T : CentralOperator X) (x : X) :
    T.toRegularOperator x = T x := rfl
@[simp, grind =] theorem toContinuousLinearMap_toRegularOperator (T : CentralOperator X) :
    T.toRegularOperator.toContinuousLinearMap = T.toContinuousLinearMap := rfl
/-- `CentralOperator.toRegularOperator` is injective. -/
theorem toRegularOperator_injective : Function.Injective (toRegularOperator (X := X)) :=
  fun _ _ h ↦ toContinuousLinearMap_inj.mp (congr_arg RegularOperator.toContinuousLinearMap h)
@[simp, grind =] theorem toRegularOperator_zero :
    (0 : CentralOperator X).toRegularOperator = 0 := rfl
@[simp, grind =] theorem toRegularOperator_one :
    (1 : CentralOperator X).toRegularOperator = 1 := rfl
@[simp, grind =] theorem toRegularOperator_add (S T : CentralOperator X) :
    (S + T).toRegularOperator = S.toRegularOperator + T.toRegularOperator := rfl
@[simp, grind =] theorem toRegularOperator_neg (T : CentralOperator X) :
    (-T).toRegularOperator = -T.toRegularOperator := rfl
@[simp, grind =] theorem toRegularOperator_sub (S T : CentralOperator X) :
    (S - T).toRegularOperator = S.toRegularOperator - T.toRegularOperator := rfl
@[simp, grind =] theorem toRegularOperator_smul (c : ℝ) (T : CentralOperator X) :
    (c • T).toRegularOperator = c • T.toRegularOperator := rfl
@[simp, grind =] theorem toRegularOperator_mul (S T : CentralOperator X) :
    (S * T).toRegularOperator = S.toRegularOperator * T.toRegularOperator := rfl
@[simp, grind =] theorem toRegularOperator_le_iff {S T : CentralOperator X} :
    S.toRegularOperator ≤ T.toRegularOperator ↔ S ≤ T := Iff.rfl
end NormedAlgebraStructure

section NormedRiesz
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Every bundled central operator satisfies `|T x| ≤ ‖T‖ • |x|`. -/
theorem abs_apply_le_norm_smul (T : CentralOperator X) (x : X) : |T x| ≤ ‖T‖ • |x| :=
  T.2.abs_apply_le_opNorm_smul x

/-- **Order-Unit Gauge Formula for Central Operators**:
`‖T‖ = sInf {r : ℝ | 0 < r ∧ ∀ x : X, |T x| ≤ r • |x|}`. -/
theorem norm_eq_sInf_abs_apply_le (T : CentralOperator X) :
    ‖T‖ = sInf {r : ℝ | 0 < r ∧ ∀ x : X, |T x| ≤ r • |x|} := by
  have hT0 : 0 ≤ ‖T‖ := norm_nonneg T
  have hne : {r : ℝ | 0 < r ∧ ∀ x : X, |T x| ≤ r • |x|}.Nonempty :=
    ⟨‖T‖ + 1, by linarith, fun x ↦ (T.abs_apply_le_norm_smul x).trans
      (by rw [add_smul, one_smul]; exact le_add_of_nonneg_right (abs_nonneg x))⟩
  refine le_antisymm (le_csInf hne fun r ⟨hr, hbd⟩ ↦ T.1.opNorm_le_bound hr.le fun x ↦ ?_) ?_
  · have h1 := HasSolidNorm.solid ((hbd x).trans (le_abs_self _))
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_abs_eq_norm] at h1
  · refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by linarith, ?_⟩
    exact fun x ↦ (T.abs_apply_le_norm_smul x).trans
      (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hε.le) (abs_nonneg x))

/-- When `X` is a complete real Banach lattice, `CentralOperator X` is complete under the operator
norm. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (CentralOperator X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hf_clm : CauchySeq (fun n ↦ (f n).toContinuousLinearMap) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hf ε hε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hf_clm
  have hL_cent : L.IsCentral := ContinuousLinearMap.isClosed_setOf_isCentral.mem_of_tendsto hL
    (Eventually.of_forall fun n ↦ (f n).2)
  exact ⟨⟨L, hL_cent⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ Metric.tendsto_nhds.mp hL ε hε⟩

end NormedRiesz

section WicksteadBanachLattice
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

omit [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] in
private lemma two_smul_sup_eq_add_abs_sub {a b : X} :
    (2 : ℝ) • (a ⊔ b) = a + b + |a - b| := by
  rw [two_smul ℝ (a ⊔ b), sup_eq_add_posPart_sub a b, ← posPart_add_negPart (a - b)]
  calc (b + (a - b)⁺) + (b + (a - b)⁺)
      = b + b + ((a - b)⁺ - (a - b)⁻) + ((a - b)⁺ + (a - b)⁻) := by abel
    _ = b + b + (a - b) + ((a - b)⁺ + (a - b)⁻) := by rw [posPart_sub_negPart]
    _ = a + b + ((a - b)⁺ + (a - b)⁻) := by abel

omit [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] in
private lemma two_smul_inf_eq_sub_abs_sub {a b : X} :
    (2 : ℝ) • (a ⊓ b) = a + b - |a - b| := by
  have hid : a ⊓ b = -((-a) ⊔ (-b)) := by rw [← neg_inf, neg_neg]
  rw [hid, smul_neg, two_smul_sup_eq_add_abs_sub]
  have habs : |-a - -b| = |a - b| := by rw [show -a - -b = -(a - b) by abel, abs_neg]
  rw [habs]; abel

/-- **Wickstead Disjointness Lemma**: for any central operator `T` on a real Banach lattice `X` and
any `0 ≤ a, b` in `X`, `(T a)⁺ ⊓ (T b)⁻ = 0`. -/
theorem posPart_apply_inf_negPart_apply_eq_zero (T : CentralOperator X) {a b : X}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (T a)⁺ ⊓ (T b)⁻ = 0 := by
  set e : X := a + b; have he0 : 0 ≤ e := add_nonneg ha hb
  rcases eq_or_ne e 0 with he_zero | he_ne
  · have ha0 : a = 0 := le_antisymm ((le_add_of_nonneg_right hb).trans_eq he_zero) ha
    have hb0 : b = 0 := le_antisymm ((le_add_of_nonneg_left ha).trans_eq he_zero) hb
    simp [ha0, hb0]
  · let _ : IsNonnegElem e := ⟨he0⟩
    obtain ⟨K, tK, cK, hK, neK, Φ, hΦu, hΦsup, hΦinf⟩ :=
      OrderUnitIdeal.exists_linearIsometryEquiv_continuousMap (u := e) he_ne
    let Te : OrderUnitIdeal e →ₗ[ℝ] OrderUnitIdeal e :=
      { toFun := fun z ↦ ⟨T z.val, by
          obtain ⟨c, hc, hcz⟩ := z.2
          exact ⟨‖T‖ * c, _root_.mul_nonneg (norm_nonneg T) hc,
            (T.abs_apply_le_norm_smul z.val).trans ((smul_le_smul_of_nonneg_left hcz
              (norm_nonneg T)).trans_eq (mul_smul ‖T‖ c e).symm)⟩⟩
        map_add' := fun z₁ z₂ ↦ OrderUnitIdeal.ext (map_add T z₁.val z₂.val)
        map_smul' := fun c z ↦ OrderUnitIdeal.ext (map_smul T c z.val) }
    have hΦ_mono : Monotone Φ := fun z₁ z₂ hz ↦ by
      rw [← sup_eq_right] at hz ⊢; rw [← hΦsup, hz]
    have hΦ_abs : ∀ z : OrderUnitIdeal e, Φ |z| = |Φ z| := fun z ↦ by
      change Φ (z ⊔ -z) = Φ z ⊔ -(Φ z); rw [hΦsup, map_neg]
    have hΦ_pos : ∀ z : OrderUnitIdeal e, Φ z⁺ = (Φ z)⁺ := fun z ↦ by
      change Φ (z ⊔ 0) = Φ z ⊔ 0; rw [hΦsup, map_zero]
    have hΦ_neg : ∀ z : OrderUnitIdeal e, Φ z⁻ = (Φ z)⁻ := fun z ↦ by
      change Φ ((-z) ⊔ 0) = (-Φ z) ⊔ 0; rw [hΦsup, map_neg, map_zero]
    let m : C(K, ℝ) := Φ (Te (OrderUnitIdeal.unit e))
    have hpt_mul : ∀ (z : OrderUnitIdeal e) (t : K), (Φ (Te z)) t = ((Φ z) t) * (m t) :=
      fun z t ↦ by
        let w : OrderUnitIdeal e := z - ((Φ z) t) • OrderUnitIdeal.unit e
        have hwt : (Φ w) t = 0 := by simp [w, map_sub, map_smul, hΦu]
        have hΦ_bd : |Φ (Te w)| ≤ ‖T‖ • |Φ w| := by
          rw [← hΦ_abs, ← hΦ_abs, ← map_smul]
          exact hΦ_mono (OrderUnitIdeal.le_iff.mpr (T.abs_apply_le_norm_smul w.val))
        have hTew_t : (Φ (Te w)) t = 0 := by
          have h1 : |(Φ (Te w)) t| ≤ ‖T‖ * |(Φ w) t| := hΦ_bd t
          rw [hwt, abs_zero, mul_zero] at h1; exact abs_nonpos_iff.mp h1
        have hz_eq : z = w + ((Φ z) t) • OrderUnitIdeal.unit e := by simp [w]
        calc (Φ (Te z)) t = (Φ (Te (w + ((Φ z) t) • OrderUnitIdeal.unit e))) t := by rw [← hz_eq]
          _ = (Φ (Te w)) t + ((Φ z) t) * (m t) := by simp [map_add, map_smul, m]
          _ = ((Φ z) t) * (m t) := by rw [hTew_t, zero_add]
    let a' : OrderUnitIdeal e :=
      ⟨a, 1, zero_le_one, by rw [one_smul, abs_of_nonneg ha]; exact le_add_of_nonneg_right hb⟩
    let b' : OrderUnitIdeal e :=
      ⟨b, 1, zero_le_one, by rw [one_smul, abs_of_nonneg hb]; exact le_add_of_nonneg_left ha⟩
    have hΦ_inf_zero : Φ ((Te a')⁺ ⊓ (Te b')⁻) = 0 := by
      ext t
      rw [hΦinf, hΦ_pos, hΦ_neg, ContinuousMap.inf_apply, ContinuousMap.zero_apply]
      change min (max ((Φ (Te a')) t) 0) (max (-(Φ (Te b')) t) 0) = 0
      rw [hpt_mul a' t, hpt_mul b' t]
      have hat_raw : (Φ 0 : C(K, ℝ)) t ≤ (Φ a') t :=
        hΦ_mono ((OrderUnitIdeal.le_iff (x := 0) (y := a')).mpr ha) t
      have hat : 0 ≤ (Φ a') t := by simpa only [map_zero, ContinuousMap.zero_apply] using hat_raw
      have hbt_raw : (Φ 0 : C(K, ℝ)) t ≤ (Φ b') t :=
        hΦ_mono ((OrderUnitIdeal.le_iff (x := 0) (y := b')).mpr hb) t
      have hbt : 0 ≤ (Φ b') t := by simpa only [map_zero, ContinuousMap.zero_apply] using hbt_raw
      rcases le_or_gt 0 (m t) with hm0 | hm_neg
      · rw [max_eq_right (neg_nonpos.mpr (_root_.mul_nonneg hbt hm0)),
          min_eq_right (le_max_right _ 0)]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hat hm_neg.le),
          min_eq_left (le_max_right _ 0)]
    exact congr_arg OrderUnitIdeal.val (Φ.injective (hΦ_inf_zero.trans (map_zero Φ).symm))

/-- On `{x : X | 0 ≤ x}`, `x ↦ |T x|` is additive for any central operator `T`. -/
theorem abs_apply_add_of_nonneg (T : CentralOperator X) {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |T (a + b)| = |T a| + |T b| := by
  have hab : ((T a)⁺ + (T b)⁺) ⊓ ((T a)⁻ + (T b)⁻) = 0 := by
    have h1 : ((T a)⁺ + (T b)⁺) ⊓ (T a)⁻ = 0 := le_antisymm
      ((inf_add_le_add_inf (posPart_nonneg _) (posPart_nonneg _) (negPart_nonneg _)).trans_eq
        (by rw [posPart_inf_negPart_eq_zero,
              posPart_apply_inf_negPart_apply_eq_zero T hb ha, add_zero]))
      (le_inf (add_nonneg (posPart_nonneg _) (posPart_nonneg _)) (negPart_nonneg _))
    have h2 : ((T a)⁺ + (T b)⁺) ⊓ (T b)⁻ = 0 := le_antisymm
      ((inf_add_le_add_inf (posPart_nonneg _) (posPart_nonneg _) (negPart_nonneg _)).trans_eq
        (by rw [posPart_apply_inf_negPart_apply_eq_zero T ha hb,
              posPart_inf_negPart_eq_zero, add_zero]))
      (le_inf (add_nonneg (posPart_nonneg _) (posPart_nonneg _)) (negPart_nonneg _))
    refine le_antisymm ?_
      (le_inf (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
        (add_nonneg (negPart_nonneg _) (negPart_nonneg _)))
    calc ((T a)⁺ + (T b)⁺) ⊓ ((T a)⁻ + (T b)⁻)
        = ((T a)⁻ + (T b)⁻) ⊓ ((T a)⁺ + (T b)⁺) := inf_comm _ _
      _ ≤ ((T a)⁻ ⊓ ((T a)⁺ + (T b)⁺)) + ((T b)⁻ ⊓ ((T a)⁺ + (T b)⁺)) :=
          inf_add_le_add_inf (negPart_nonneg _) (negPart_nonneg _)
            (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
      _ = (((T a)⁺ + (T b)⁺) ⊓ (T a)⁻) + (((T a)⁺ + (T b)⁺) ⊓ (T b)⁻) := by
          rw [inf_comm (T a)⁻, inf_comm (T b)⁻]
      _ = 0 := by rw [h1, h2, add_zero]
  have hsub : T (a + b) = ((T a)⁺ + (T b)⁺) - ((T a)⁻ + (T b)⁻) := by
    calc T (a + b) = (T a) + (T b) := map_add T a b
      _ = ((T a)⁺ - (T a)⁻) + ((T b)⁺ - (T b)⁻) := by
          rw [posPart_sub_negPart, posPart_sub_negPart]
      _ = ((T a)⁺ + (T b)⁺) - ((T a)⁻ + (T b)⁻) := by abel
  rw [← posPart_add_negPart (T (a + b)), (eq_posPart_of_inf_eq_zero_of_eq_sub hab hsub).symm,
    (eq_negPart_of_inf_eq_zero_of_eq_sub hab hsub).symm,
    ← posPart_add_negPart (T a), ← posPart_add_negPart (T b)]; abel

/-- Explicit Wickstead modulus operator `x ↦ |T x⁺| - |T x⁻|` in `CentralOperator X`. -/
noncomputable def absOp (T : CentralOperator X) : CentralOperator X :=
  let lin : X →ₗ[ℝ] X :=
    { toFun := fun x ↦ |T x⁺| - |T x⁻|
      map_add' := fun x y ↦ by
        have heq : (x + y)⁺ - (x + y)⁻ = (x⁺ - x⁻) + (y⁺ - y⁻) :=
          (posPart_sub_negPart (x + y)).trans
            (congr_arg₂ (· + ·) (posPart_sub_negPart x).symm (posPart_sub_negPart y).symm)
        have hid : (x + y)⁺ + (x⁻ + y⁻) = (x + y)⁻ + (x⁺ + y⁺) := by
          calc (x + y)⁺ + (x⁻ + y⁻) = ((x + y)⁺ - (x + y)⁻) + (x + y)⁻ + (x⁻ + y⁻) := by abel
            _ = ((x⁺ - x⁻) + (y⁺ - y⁻)) + (x + y)⁻ + (x⁻ + y⁻) := by rw [heq]
            _ = (x + y)⁻ + (x⁺ + y⁺) := by abel
        have hsum := congr_arg (fun z ↦ |T z|) hid
        rw [abs_apply_add_of_nonneg T (posPart_nonneg _)
              (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
            abs_apply_add_of_nonneg T (negPart_nonneg x) (negPart_nonneg y),
            abs_apply_add_of_nonneg T (negPart_nonneg _)
              (add_nonneg (posPart_nonneg x) (posPart_nonneg y)),
            abs_apply_add_of_nonneg T (posPart_nonneg x) (posPart_nonneg y)] at hsum
        exact eq_of_sub_eq_zero (by
          calc (|T (x + y)⁺| - |T (x + y)⁻|) - ((|T x⁺| - |T x⁻|) + (|T y⁺| - |T y⁻|))
              = (|T (x + y)⁺| + (|T x⁻| + |T y⁻|)) - (|T (x + y)⁻| + (|T x⁺| + |T y⁺|)) := by abel
            _ = 0 := sub_eq_zero.mpr hsum)
      map_smul' := fun c x ↦ by
        dsimp only [RingHom.id_apply]
        rcases le_or_gt 0 c with hc | hc
        · rw [VectorLattice.posPart_smul_of_nonneg hc, VectorLattice.negPart_smul_of_nonneg hc,
            map_smul, map_smul, VectorLattice.abs_smul, VectorLattice.abs_smul, abs_of_nonneg hc,
            smul_sub]
        · have hnc : 0 ≤ -c := (neg_pos.mpr hc).le
          have hcx : c • x = -((-c) • x) := by simp
          rw [hcx, posPart_neg, negPart_neg, VectorLattice.negPart_smul_of_nonneg hnc,
            VectorLattice.posPart_smul_of_nonneg hnc, map_smul, map_smul, VectorLattice.abs_smul,
            VectorLattice.abs_smul, abs_of_nonneg hnc]
          simp only [neg_smul, sub_neg_eq_add, smul_sub]; abel }
  have habs_eq : ∀ x : X, |lin x| = |T x| := fun x ↦ by
    change |(|T x⁺| - |T x⁻|)| = |T x|
    have horth := T.2.isOrthomorphism
    have hdisj : VectorLattice.Disjoint |T x⁺| |T x⁻| := by
      rw [VectorLattice.disjoint_abs_left, VectorLattice.disjoint_abs_right]
      exact horth.abs_apply_inf_eq_zero (horth (VectorLattice.disjoint_posPart_negPart x))
    rw [VectorLattice.abs_sub_eq_of_disjoint hdisj, abs_abs, abs_abs,
      ← abs_apply_eq_add_posPart_negPart T x]
  let clm : X →L[ℝ] X := lin.mkContinuous ‖T‖ fun x ↦ by
    rw [← norm_abs_eq_norm (lin x), habs_eq x, norm_abs_eq_norm]; exact T.1.le_opNorm x
  ⟨clm, ContinuousLinearMap.isCentral_iff_exists_nonneg.mpr ⟨‖T‖, norm_nonneg T, fun x ↦ by
    change |lin x| ≤ ‖T‖ • |x|; rw [habs_eq x]; exact T.abs_apply_le_norm_smul x⟩⟩

@[simp, grind =] theorem absOp_apply (T : CentralOperator X) (x : X) :
    T.absOp x = |T x⁺| - |T x⁻| := rfl

/-- On `{x : X | 0 ≤ x}`, `T.absOp x = |T x|`. -/
theorem absOp_apply_of_nonneg (T : CentralOperator X) {x : X} (hx : 0 ≤ x) :
    T.absOp x = |T x| := by
  rw [absOp_apply, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, map_zero, abs_zero, sub_zero]

/-- Pointwise identity `((2 : ℝ)⁻¹ • (S + T + (S - T).absOp)) x = S x ⊔ T x` for `0 ≤ x`. -/
theorem smul_add_absOp_apply_of_nonneg (S T : CentralOperator X) {x : X} (hx : 0 ≤ x) :
    ((2 : ℝ)⁻¹ • (S + T + (S - T).absOp)) x = S x ⊔ T x := by
  change (2 : ℝ)⁻¹ • (S x + T x + (S - T).absOp x) = S x ⊔ T x
  rw [absOp_apply_of_nonneg (S - T) hx, sub_apply, ← two_smul_sup_eq_add_abs_sub,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Pointwise identity `((2 : ℝ)⁻¹ • (S + T - (S - T).absOp)) x = S x ⊓ T x` for `0 ≤ x`. -/
theorem smul_sub_absOp_apply_of_nonneg (S T : CentralOperator X) {x : X} (hx : 0 ≤ x) :
    ((2 : ℝ)⁻¹ • (S + T - (S - T).absOp)) x = S x ⊓ T x := by
  change (2 : ℝ)⁻¹ • (S x + T x - (S - T).absOp x) = S x ⊓ T x
  rw [absOp_apply_of_nonneg (S - T) hx, sub_apply, ← two_smul_inf_eq_sub_abs_sub,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Wickstead Lattice Structure**: on any complete real Banach lattice `X`, `CentralOperator X`
is a lattice with `(S ⊔ T) x = S x ⊔ T x` and `(S ⊓ T) x = S x ⊓ T x` for `0 ≤ x`. -/
noncomputable instance instLattice : Lattice (CentralOperator X) where
  sup S T := (2 : ℝ)⁻¹ • (S + T + (S - T).absOp)
  le_sup_left S T _ hx := le_sup_left.trans_eq (smul_add_absOp_apply_of_nonneg S T hx).symm
  le_sup_right S T _ hx := le_sup_right.trans_eq (smul_add_absOp_apply_of_nonneg S T hx).symm
  sup_le S T _ h1 h2 _ hx :=
    (smul_add_absOp_apply_of_nonneg S T hx).le.trans (sup_le (h1 hx) (h2 hx))
  inf S T := (2 : ℝ)⁻¹ • (S + T - (S - T).absOp)
  inf_le_left S T _ hx := (smul_sub_absOp_apply_of_nonneg S T hx).le.trans inf_le_left
  inf_le_right S T _ hx := (smul_sub_absOp_apply_of_nonneg S T hx).le.trans inf_le_right
  le_inf _ S T h1 h2 _ hx :=
    (le_inf (h1 hx) (h2 hx)).trans_eq (smul_sub_absOp_apply_of_nonneg S T hx).symm

/-- Pointwise join formula on `{x : X | 0 ≤ x}`: `(S ⊔ T) x = S x ⊔ T x`. -/
theorem sup_apply_of_nonneg (S T : CentralOperator X) {x : X} (hx : 0 ≤ x) :
    (S ⊔ T) x = S x ⊔ T x := smul_add_absOp_apply_of_nonneg S T hx
/-- Pointwise meet formula on `{x : X | 0 ≤ x}`: `(S ⊓ T) x = S x ⊓ T x`. -/
theorem inf_apply_of_nonneg (S T : CentralOperator X) {x : X} (hx : 0 ≤ x) :
    (S ⊓ T) x = S x ⊓ T x := smul_sub_absOp_apply_of_nonneg S T hx
/-- Pointwise modulus formula on `{x : X | 0 ≤ x}`: `(|T|) x = |T x|`. -/
theorem abs_apply_of_nonneg (T : CentralOperator X) {x : X} (hx : 0 ≤ x) :
    (|T|) x = |T x| := by
  change (T ⊔ -T) x = (T x) ⊔ -(T x); rw [sup_apply_of_nonneg T (-T) hx, neg_apply]
/-- The lattice modulus `|T|` in `CentralOperator X` coincides with `T.absOp`. -/
theorem abs_eq_absOp (T : CentralOperator X) : |T| = T.absOp :=
  le_antisymm (fun _ hx ↦ by rw [abs_apply_of_nonneg T hx, absOp_apply_of_nonneg T hx])
    (fun _ hx ↦ by rw [abs_apply_of_nonneg T hx, absOp_apply_of_nonneg T hx])
/-- **Global Modulus Identity**: `(|T|) |x| = |T x|` for all `T : CentralOperator X` and `x : X`. -/
@[simp, grind =] theorem abs_apply_abs (T : CentralOperator X) (x : X) : (|T|) |x| = |T x| := by
  rw [abs_apply_of_nonneg T (abs_nonneg x), ← posPart_add_negPart x,
    abs_apply_add_of_nonneg T (posPart_nonneg x) (negPart_nonneg x),
    ← abs_apply_eq_add_posPart_negPart T x]

instance instIsLatticeOrderedRing : IsLatticeOrderedRing (CentralOperator X) where
  mul_nonneg _ _ hT hS _ hx := hT (hS hx)
instance instHasSolidNorm : HasSolidNorm (CentralOperator X) where
  solid S T hST := S.1.opNorm_le_bound (norm_nonneg T) fun x ↦ by
    have habs : |S x| ≤ |T x| := by
      rw [← abs_apply_abs S x, ← abs_apply_abs T x]; exact hST (abs_nonneg x)
    exact (HasSolidNorm.solid habs).trans (T.1.le_opNorm x)
/-- Operator norm invariance under taking the modulus: `‖|T|‖ = ‖T‖`. -/
theorem norm_abs (T : CentralOperator X) : ‖|T|‖ = ‖T‖ := norm_abs_eq_norm T
/-- Characterization `|T| ≤ r • 1 ↔ ∀ x : X, |T x| ≤ r • |x|` on `CentralOperator X`. -/
theorem abs_le_smul_one_iff_forall (T : CentralOperator X) (r : ℝ) :
    |T| ≤ r • (1 : CentralOperator X) ↔ ∀ x : X, |T x| ≤ r • |x| :=
  ⟨fun h x ↦ by simpa only [abs_apply_abs, smul_apply, one_apply_eq_self] using h (abs_nonneg x),
   fun h x hx ↦ by
     simpa only [abs_apply_of_nonneg T hx, abs_of_nonneg hx, smul_apply, one_apply_eq_self]
       using h x⟩
/-- Order-unit gauge formula in terms of `|T| ≤ r • (1 : CentralOperator X)`. -/
theorem norm_eq_sInf (T : CentralOperator X) :
    ‖T‖ = sInf {r : ℝ | 0 < r ∧ |T| ≤ r • (1 : CentralOperator X)} := by
  simp_rw [abs_le_smul_one_iff_forall]; exact norm_eq_sInf_abs_apply_le T
/-- When `X` is nontrivial, `CentralOperator X` is an `AM`-algebra with unit `1`. -/
instance instIsAMAlgebraWithUnit [Nontrivial X] : IsAMAlgebraWithUnit (CentralOperator X) where
  exists_abs_le_smul_one T :=
    ⟨‖T‖, norm_nonneg T, (abs_le_smul_one_iff_forall T ‖T‖).mpr T.abs_apply_le_norm_smul⟩
  norm_eq_sInf := norm_eq_sInf
/-- `CentralOperator X` carries an abstract `M`-norm (`HasAMNorm`). -/
instance instHasAMNorm : HasAMNorm (CentralOperator X) := by
  rcases subsingleton_or_nontrivial X with _ | _
  · refine ⟨fun S T _ _ ↦ ?_⟩
    rw [show S = 0 from ext fun _ ↦ Subsingleton.elim _ _,
        show T = 0 from ext fun _ ↦ Subsingleton.elim _ _]; simp
  · exact hasAMNorm_of_isAMAlgebraWithUnit
/-- **Commutativity of the Center**: `CentralOperator X` is a commutative ring (`CommRing`). -/
instance instCommRing : CommRing (CentralOperator X) :=
  { instRing with
    mul_comm := fun S T ↦ by
      rcases subsingleton_or_nontrivial X with _ | _
      · exact ext fun _ ↦ Subsingleton.elim _ _
      · exact mul_comm S T }
/-- **Wickstead's Representation Theorem (`AlgEquiv` Form)**. -/
theorem exists_algEquiv_continuousMap [Nontrivial X] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (_ : Nonempty K)
      (Ψ : CentralOperator X ≃ₐ[ℝ] C(K, ℝ)),
      (∀ T : CentralOperator X, ‖Ψ T‖ = ‖T‖) ∧
      (∀ S T : CentralOperator X, Ψ (S ⊔ T) = Ψ S ⊔ Ψ T) ∧
      (∀ S T : CentralOperator X, Ψ (S ⊓ T) = Ψ S ⊓ Ψ T) :=
  BanachLatticeAlgebra.exists_algEquiv_continuousMap (A := CentralOperator X)
end WicksteadBanachLattice
end CentralOperator
end BanachLatticeAlgebra

/-! #### Inverse-Closedness and Dedekind Complete Identification -/

namespace ContinuousLinearMap

/-- **Wickstead's Inverse-Closedness Theorem**: on a complete real Banach lattice `X`, if
`T : X →L[ℝ] X` is central and `T * S = 1`, `S * T = 1`, then `S` is central. -/
theorem IsCentral.of_mul_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
    {T S : X →L[ℝ] X} (hT : T.IsCentral) (hTS : T * S = 1) (hST : S * T = 1) : S.IsCentral := by
  let Tc : BanachLatticeAlgebra.CentralOperator X := ⟨T, hT⟩
  have hsym : ∀ ⦃x y : X⦄, |x| ⊓ |y| = 0 → |S x| ⊓ |y| = 0 := fun x y hxy ↦ by
    set u : X := |S x| ⊓ |y|; have hu0 : 0 ≤ u := le_inf (abs_nonneg _) (abs_nonneg _)
    have hTu_y : |T u| ≤ ‖Tc‖ • |y| := (Tc.abs_apply_le_norm_smul u).trans <|
      (abs_of_nonneg hu0).symm ▸ smul_le_smul_of_nonneg_left inf_le_right (norm_nonneg Tc)
    have hTu_x : |T u| ≤ |x| := by
      have h2 : (|Tc|) u ≤ (|Tc|) |S x| :=
        BanachLatticeAlgebra.CentralOperator.monotone_of_nonneg (abs_nonneg Tc) inf_le_left
      rw [BanachLatticeAlgebra.CentralOperator.abs_apply_abs Tc (S x),
        show Tc (S x) = x from DFunLike.congr_fun hTS x] at h2
      exact (BanachLatticeAlgebra.CentralOperator.abs_apply_of_nonneg Tc hu0).symm.trans_le h2
    have hd := VectorLattice.disjoint_smul_right ‖Tc‖ (VectorLattice.disjoint_abs_right.mpr hxy)
    rw [VectorLattice.disjoint_iff, abs_of_nonneg (smul_nonneg (norm_nonneg Tc) (abs_nonneg y))]
      at hd
    have habs0 : |T u| = 0 := le_antisymm ((le_inf hTu_x hTu_y).trans_eq hd) (abs_nonneg _)
    have hTu_zero : T u = 0 := le_antisymm ((le_abs_self _).trans_eq habs0)
      (neg_nonpos.mp ((neg_le_abs _).trans_eq habs0))
    calc u = (S * T) u := (DFunLike.congr_fun hST u).symm
      _ = S (T u) := rfl
      _ = 0 := by rw [hTu_zero, map_zero]
  refine IsOrthomorphism.isCentral fun x y hxy ↦ ?_
  rw [inf_comm]; exact hsym (by rwa [inf_comm])

/-- If `u : (X →L[ℝ] X)ˣ` on a complete real Banach lattice is central, its inverse is central. -/
theorem IsCentral.units_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
    (u : (X →L[ℝ] X)ˣ) (hu : (u : X →L[ℝ] X).IsCentral) :
    (↑u⁻¹ : X →L[ℝ] X).IsCentral := hu.of_mul_eq_one u.val_inv u.inv_val
end ContinuousLinearMap

namespace BanachLatticeAlgebra
namespace CentralOperator

section InverseClosedness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
/-- **Inverse-Closedness in `X →L[ℝ] X`**: `IsUnit T.toContinuousLinearMap ↔ IsUnit T`. -/
@[simp, grind =] theorem isUnit_toContinuousLinearMap_iff {T : CentralOperator X} :
    IsUnit T.toContinuousLinearMap ↔ IsUnit T := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩; have hu_cent : (u : X →L[ℝ] X).IsCentral := hu ▸ T.2
    exact ⟨⟨T, ⟨↑u⁻¹, hu_cent.units_inv u⟩, toContinuousLinearMap_inj.mp (by simp [← hu]),
      toContinuousLinearMap_inj.mp (by simp [← hu])⟩, rfl⟩
  · rintro ⟨v, hv⟩; subst hv
    exact ⟨⟨(v : CentralOperator X).1, (↑v⁻¹ : CentralOperator X).1,
      congr_arg toContinuousLinearMap v.val_inv, congr_arg toContinuousLinearMap v.inv_val⟩, rfl⟩
/-- **Inverse-Closedness in `RegularOperator X X`**: `IsUnit T.toRegularOperator ↔ IsUnit T`. -/
@[simp, grind =] theorem isUnit_toRegularOperator_iff {T : CentralOperator X} :
    IsUnit T.toRegularOperator ↔ IsUnit T := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact isUnit_toContinuousLinearMap_iff.mp
      ⟨⟨(u : RegularOperator X X).1, (↑u⁻¹ : RegularOperator X X).1,
        congr_arg RegularOperator.toContinuousLinearMap u.val_inv,
        congr_arg RegularOperator.toContinuousLinearMap u.inv_val⟩,
       congr_arg RegularOperator.toContinuousLinearMap hu⟩
  · rintro ⟨v, hv⟩; subst hv
    exact ⟨⟨(v : CentralOperator X).toRegularOperator,
      (↑v⁻¹ : CentralOperator X).toRegularOperator,
      congr_arg toRegularOperator v.val_inv, congr_arg toRegularOperator v.inv_val⟩, rfl⟩
end InverseClosedness

section DedekindComplete
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ConditionallyCompleteLattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
/-- On a Dedekind complete Banach lattice, `CentralOperator.toRegularOperator` preserves `⊔`. -/
@[simp, grind =] theorem toRegularOperator_sup (S T : CentralOperator X) :
    (S ⊔ T).toRegularOperator = S.toRegularOperator ⊔ T.toRegularOperator := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (toRegularOperator_le_iff.mpr le_sup_left) (toRegularOperator_le_iff.mpr le_sup_right))
  rw [toRegularOperator_apply, sup_apply_of_nonneg S T hx]
  exact sup_le ((le_sup_left : S.toRegularOperator ≤ S.toRegularOperator ⊔ T.toRegularOperator) hx)
    ((le_sup_right : T.toRegularOperator ≤ S.toRegularOperator ⊔ T.toRegularOperator) hx)
/-- On a Dedekind complete Banach lattice, `CentralOperator.toRegularOperator` preserves `⊓`. -/
@[simp, grind =] theorem toRegularOperator_inf (S T : CentralOperator X) :
    (S ⊓ T).toRegularOperator = S.toRegularOperator ⊓ T.toRegularOperator := by
  refine le_antisymm
    (le_inf (toRegularOperator_le_iff.mpr inf_le_left) (toRegularOperator_le_iff.mpr inf_le_right))
    (fun x hx ↦ ?_)
  rw [toRegularOperator_apply, inf_apply_of_nonneg S T hx]
  exact le_inf ((inf_le_left : S.toRegularOperator ⊓ T.toRegularOperator ≤ S.toRegularOperator) hx)
    ((inf_le_right : S.toRegularOperator ⊓ T.toRegularOperator ≤ T.toRegularOperator) hx)
/-- On a Dedekind complete Banach lattice, `CentralOperator.toRegularOperator` preserves `|·|`. -/
@[simp, grind =] theorem toRegularOperator_abs (T : CentralOperator X) :
    (|T|).toRegularOperator = |T.toRegularOperator| := by
  change (T ⊔ -T).toRegularOperator = T.toRegularOperator ⊔ -T.toRegularOperator
  rw [toRegularOperator_sup, toRegularOperator_neg]
/-- On a Dedekind complete Banach lattice, `‖T.toRegularOperator‖ = ‖T‖`. -/
@[simp, grind =] theorem norm_toRegularOperator (T : CentralOperator X) :
    ‖T.toRegularOperator‖ = ‖T‖ := by
  rw [RegularOperator.norm_def, ← toRegularOperator_abs,
    toContinuousLinearMap_toRegularOperator, norm_toContinuousLinearMap, norm_abs]
/-- `R ∈ orderUnitSubmodule 1 ↔ R.toContinuousLinearMap.IsCentral` on Dedekind complete `X`. -/
theorem mem_orderUnitSubmodule_one_iff_isCentral {R : RegularOperator X X} :
    R ∈ orderUnitSubmodule (1 : RegularOperator X X) ↔ R.toContinuousLinearMap.IsCentral := by
  refine ⟨fun ⟨r, hr, hbd⟩ ↦
    ContinuousLinearMap.isCentral_iff_exists_nonneg.mpr ⟨r, hr, fun x ↦ ?_⟩, fun hcent ↦ ?_⟩
  · calc |R x| ≤ |R| |x| := RegularOperator.abs_apply_le_abs_abs R x
      _ ≤ (r • (1 : RegularOperator X X)) |x| := hbd (abs_nonneg x)
      _ = r • |x| := rfl
  · let T : CentralOperator X := ⟨R.1, hcent⟩; have hTR : T.toRegularOperator = R := rfl
    refine ⟨‖T‖, norm_nonneg T, ?_⟩
    rw [← hTR, ← toRegularOperator_abs, ← toRegularOperator_one, ← toRegularOperator_smul,
      toRegularOperator_le_iff, abs_le_smul_one_iff_forall]; exact T.abs_apply_le_norm_smul
/-- **Wickstead's Dedekind Complete Identification (Order-Unit Submodule)**. -/
theorem range_toRegularOperator_eq_orderUnitSubmodule_one :
    Set.range (toRegularOperator (X := X)) =
      (orderUnitSubmodule (1 : RegularOperator X X) : Set (RegularOperator X X)) := by
  ext R; simp only [Set.mem_range, SetLike.mem_coe, mem_orderUnitSubmodule_one_iff_isCentral]
  exact ⟨fun ⟨T, hT⟩ ↦ hT ▸ T.2, fun hR ↦ ⟨⟨R.1, hR⟩, rfl⟩⟩
/-- **Wickstead's Dedekind Complete Identification (Principal Projection Band)**. -/
theorem range_toRegularOperator_eq_principalBand_one :
    Set.range (toRegularOperator (X := X)) =
      (VectorLattice.principalBand (1 : RegularOperator X X) : Set (RegularOperator X X)) := by
  rw [range_toRegularOperator_eq_orderUnitSubmodule_one, orderUnitSubmodule_one_eq_principalBand]
/-- **Isometric Lattice-Algebra Equivalence `CentralOperator X ≃ₗᵢ[ℝ] OrderUnitIdeal 1`**. -/
noncomputable def equivOrderUnitIdealOne :
    CentralOperator X ≃ₗᵢ[ℝ] OrderUnitIdeal (1 : RegularOperator X X) where
  toFun T := ⟨T.toRegularOperator, mem_orderUnitSubmodule_one_iff_isCentral.mpr T.2⟩
  invFun y := ⟨y.val.toContinuousLinearMap, mem_orderUnitSubmodule_one_iff_isCentral.mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' T := by
    let y : OrderUnitIdeal (1 : RegularOperator X X) :=
      ⟨T.toRegularOperator, mem_orderUnitSubmodule_one_iff_isCentral.mpr T.2⟩
    suffices h : ‖y‖ = ‖T‖ from h
    have hiff : ∀ {r : ℝ}, 0 ≤ r → (‖y‖ ≤ r ↔ |T| ≤ r • (1 : CentralOperator X)) := fun {r} hr ↦ by
      rw [← OrderUnitIdeal.abs_val_le_smul_iff hr]
      change |T.toRegularOperator| ≤ r • (1 : RegularOperator X X) ↔ _
      rw [← toRegularOperator_abs, ← toRegularOperator_one, ← toRegularOperator_smul,
        toRegularOperator_le_iff]
    refine le_antisymm
      ((hiff (norm_nonneg T)).mpr ((abs_le_smul_one_iff_forall T ‖T‖).mpr T.abs_apply_le_norm_smul))
      ?_
    have hy_bd : |T| ≤ ‖y‖ • (1 : CentralOperator X) := (hiff (norm_nonneg y)).mp le_rfl
    refine T.1.opNorm_le_bound (norm_nonneg y) fun x ↦ ?_
    have h1 := HasSolidNorm.solid
      (((abs_le_smul_one_iff_forall T ‖y‖).mp hy_bd x).trans (le_abs_self _))
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), norm_abs_eq_norm] at h1
@[simp, grind =] theorem val_equivOrderUnitIdealOne (T : CentralOperator X) :
    (equivOrderUnitIdealOne T).val = T.toRegularOperator := rfl
@[simp, grind =] theorem equivOrderUnitIdealOne_symm_toRegularOperator
    (y : OrderUnitIdeal (1 : RegularOperator X X)) :
    (equivOrderUnitIdealOne.symm y).toRegularOperator = y.val := rfl
@[simp, grind =] theorem equivOrderUnitIdealOne_one :
    equivOrderUnitIdealOne (1 : CentralOperator X) = 1 := rfl
@[simp, grind =] theorem equivOrderUnitIdealOne_mul (S T : CentralOperator X) :
    equivOrderUnitIdealOne (S * T) = equivOrderUnitIdealOne S * equivOrderUnitIdealOne T := rfl
@[simp, grind =] theorem equivOrderUnitIdealOne_sup (S T : CentralOperator X) :
    equivOrderUnitIdealOne (S ⊔ T) = equivOrderUnitIdealOne S ⊔ equivOrderUnitIdealOne T :=
  OrderUnitIdeal.ext (toRegularOperator_sup S T)
@[simp, grind =] theorem equivOrderUnitIdealOne_inf (S T : CentralOperator X) :
    equivOrderUnitIdealOne (S ⊓ T) = equivOrderUnitIdealOne S ⊓ equivOrderUnitIdealOne T :=
  OrderUnitIdeal.ext (toRegularOperator_inf S T)
end DedekindComplete

/-! ### Section 5: Concrete Non-Vacuity and Separation Witnesses on `Fin 2 → ℝ` -/

section NonVacuity
/-- Diagonal multiplication operator on `Fin 2 → ℝ`. -/
noncomputable def finTwoDiagCentral (a b : ℝ) : CentralOperator (Fin 2 → ℝ) where
  toContinuousLinearMap := ContinuousLinearMap.pi fun i ↦
    if i = 0 then a • ContinuousLinearMap.proj 0 else b • ContinuousLinearMap.proj 1
  isCentral' := ContinuousLinearMap.isCentral_iff_exists_nonneg.mpr
    ⟨max |a| |b|, le_max_of_le_left (abs_nonneg a), fun f i ↦ by
      fin_cases i
      · change |a * f 0| ≤ max |a| |b| * |f 0|; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      · change |b * f 1| ≤ max |a| |b| * |f 1|; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)⟩
@[simp] lemma finTwoDiagCentral_apply (a b : ℝ) (f : Fin 2 → ℝ) (i : Fin 2) :
    finTwoDiagCentral a b f i = if i = 0 then a * f 0 else b * f 1 := by
  fin_cases i <;> simp [finTwoDiagCentral]
/-- Coordinate-swap continuous linear operator on `Fin 2 → ℝ`. -/
noncomputable def finTwoSwapCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
  if i = 0 then ContinuousLinearMap.proj 1 else ContinuousLinearMap.proj 0
@[simp] lemma finTwoSwapCLM_apply (f : Fin 2 → ℝ) (i : Fin 2) :
    finTwoSwapCLM f i = if i = 0 then f 1 else f 0 := by fin_cases i <;> simp [finTwoSwapCLM]
/-- **Non-vacuity witness for signed invertible central operators** on `Fin 2 → ℝ`. -/
theorem finTwoDiagCentral_abs_norm_and_isUnit :
    ¬ IsPositiveLinearMap (finTwoDiagCentral 2 (-3)).toContinuousLinearMap ∧
      |finTwoDiagCentral 2 (-3)| = finTwoDiagCentral 2 3 ∧
      ‖finTwoDiagCentral 2 (-3)‖ = 3 ∧ IsUnit (finTwoDiagCentral 2 (-3)) := by
  have hnot_pos : ¬ IsPositiveLinearMap (finTwoDiagCentral 2 (-3)).toContinuousLinearMap :=
    fun hpos ↦ by
      have hval := hpos (x := (![0, 1] : Fin 2 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num) 1
      change (0 : ℝ) ≤ finTwoDiagCentral 2 (-3) ![0, 1] 1 at hval; simp at hval; linarith
  have habs_eval : ∀ {f : Fin 2 → ℝ}, 0 ≤ f →
      (|finTwoDiagCentral 2 (-3)|) f = finTwoDiagCentral 2 3 f := fun {f} hf ↦ by
    have hf0 : 0 ≤ f 0 := hf 0; have hf1 : 0 ≤ f 1 := hf 1
    rw [abs_apply_of_nonneg _ hf]; ext i; fin_cases i
    · change |(2 : ℝ) * f 0| = 2 * f 0; exact abs_of_nonneg (by positivity)
    · change |(-3 : ℝ) * f 1| = 3 * f 1
      rw [abs_mul, abs_of_neg (by norm_num), neg_neg, abs_of_nonneg hf1]
  have habs : |finTwoDiagCentral 2 (-3)| = finTwoDiagCentral 2 3 :=
    le_antisymm (fun _ hf ↦ (habs_eval hf).le) (fun _ hf ↦ (habs_eval hf).ge)
  have hnorm : ‖finTwoDiagCentral 2 (-3)‖ = 3 := by
    refine le_antisymm ((finTwoDiagCentral 2 (-3)).1.opNorm_le_bound (by norm_num) fun f ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · change |(2 : ℝ) * f 0| ≤ 3 * ‖f‖; rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [Real.norm_eq_abs (f 0) ▸ norm_le_pi_norm f 0, norm_nonneg f]
      · change |(-3 : ℝ) * f 1| ≤ 3 * ‖f‖; rw [abs_mul, abs_of_neg (by norm_num), neg_neg]
        linarith [Real.norm_eq_abs (f 1) ▸ norm_le_pi_norm f 1]
    · have hle := (finTwoDiagCentral 2 (-3)).1.le_opNorm (![0, 1] : Fin 2 → ℝ)
      have h1 : ‖(![0, 1] : Fin 2 → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
      have h3 : (3 : ℝ) ≤ ‖finTwoDiagCentral 2 (-3) ![0, 1]‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (finTwoDiagCentral 2 (-3) ![0, 1]) 1
      exact h3.trans (hle.trans (mul_le_of_le_one_right (norm_nonneg _) h1))
  have hunit : IsUnit (finTwoDiagCentral 2 (-3)) :=
    ⟨⟨finTwoDiagCentral 2 (-3), finTwoDiagCentral (1 / 2) (-1 / 3),
      by ext f i; (fin_cases i <;> simp); ring,
      by ext f i; (fin_cases i <;> simp); ring⟩, rfl⟩
  exact ⟨hnot_pos, habs, hnorm, hunit⟩
/-- **Separation witness (`IsRegular` vs `IsCentral`) and properness of `orderUnitSubmodule 1`**. -/
theorem finTwoSwapCLM_positive_regular_not_isCentral :
    IsPositiveLinearMap finTwoSwapCLM ∧ finTwoSwapCLM.IsRegular ∧ ¬ finTwoSwapCLM.IsCentral ∧
      ⊥ < orderUnitSubmodule (1 : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)) ∧
      orderUnitSubmodule (1 : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)) < ⊤ := by
  have hpos : IsPositiveLinearMap finTwoSwapCLM := (isPositiveLinearMap_iff _).mpr fun f hf i ↦ by
    fin_cases i <;> simpa using hf _
  have hreg : finTwoSwapCLM.IsRegular := .of_isPositiveLinearMap hpos
  have hnot_ortho : ¬ finTwoSwapCLM.IsOrthomorphism := fun horth ↦ by
    have hdisj : |![(1 : ℝ), 0]| ⊓ |![(0 : ℝ), 1]| = 0 := by ext i; fin_cases i <;> simp
    have hzero := congr_fun (horth hdisj) 0
    change min |(![(1 : ℝ), 0] : Fin 2 → ℝ) 0| |finTwoSwapCLM ![0, 1] 0| = 0 at hzero
    simp at hzero
  have hnot_cent : ¬ finTwoSwapCLM.IsCentral := fun hc ↦ hnot_ortho hc.isOrthomorphism
  let U := orderUnitSubmodule (1 : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hbot_lt : ⊥ < U := by
    rw [bot_lt_iff_ne_bot]; intro hbot
    have h1_mem : (1 : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ)) ∈ U :=
      mem_orderUnitSubmodule_self RegularOperator.one_nonneg
    rw [hbot] at h1_mem
    have heval := congr_fun (congr_arg (fun R : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ) ↦
      R ![1, 0]) ((Submodule.mem_bot ℝ).mp h1_mem)) 0
    simp at heval
  have hlt_top : U < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    let Sreg : RegularOperator (Fin 2 → ℝ) (Fin 2 → ℝ) := ⟨finTwoSwapCLM, hreg⟩
    have hS_mem : Sreg ∈ U := by rw [htop]; trivial
    exact hnot_cent (mem_orderUnitSubmodule_one_iff_isCentral.mp hS_mem)
  exact ⟨hpos, hreg, hnot_cent, hbot_lt, hlt_top⟩
end NonVacuity
end CentralOperator

end BanachLatticeAlgebra
