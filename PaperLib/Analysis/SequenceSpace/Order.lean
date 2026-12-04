module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.SequenceSpace.Basic

/-!
# Pointwise Lattice Order and Solid AM-Norm on `ConvergentSeq ℝ`

Equips the Banach space `SequenceSpace.ConvergentSeq ℝ` ($c$) of convergent real sequences with
its pointwise partial order, lattice structure, ordered module structure, solid norm
(`HasSolidNorm`), and abstract $M$-norm (`HasAMNorm`).

## Main declarations

- `SequenceSpace.ConvergentSeq.instPartialOrder`,
  `SequenceSpace.ConvergentSeq.le_def`,
  `SequenceSpace.ConvergentSeq.instLattice`,
  `SequenceSpace.ConvergentSeq.instIsOrderedAddMonoid`,
  `SequenceSpace.ConvergentSeq.instPosSMulMono`,
  `SequenceSpace.ConvergentSeq.instHasSolidNorm`,
  `SequenceSpace.ConvergentSeq.instHasAMNorm`
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace SequenceSpace.ConvergentSeq

/-- Pointwise partial order on `ConvergentSeq ℝ`. -/
instance instPartialOrder : PartialOrder (ConvergentSeq ℝ) :=
  PartialOrder.lift (fun x : ConvergentSeq ℝ ↦ (x.1 : ℕ → ℝ))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- Coordinatewise characterization of `≤` on `ConvergentSeq ℝ`. -/
@[simp, grind =]
theorem le_def {x y : ConvergentSeq ℝ} : x ≤ y ↔ ∀ n : ℕ, x.1 n ≤ y.1 n :=
  Iff.rfl

/-- Pointwise binary join on `ConvergentSeq ℝ`. -/
instance instMax : Max (ConvergentSeq ℝ) where
  max x y :=
    ⟨⟨fun n ↦ max (x.1 n) (y.1 n), by
      change Memℓp (fun n ↦ max (x.1 n) (y.1 n)) ∞
      rw [memℓp_infty_iff]
      refine ⟨max ‖x.1‖ ‖y.1‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hx := lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n
      have hy := lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 n
      rw [Real.norm_eq_abs, abs_le] at hx hy ⊢
      exact ⟨le_max_of_le_left (le_trans (neg_le_neg (le_max_left ‖x.1‖ ‖y.1‖)) hx.1),
        max_le (hx.2.trans (le_max_left ‖x.1‖ ‖y.1‖)) (hy.2.trans (le_max_right ‖x.1‖ ‖y.1‖))⟩⟩,
      by
        rw [mem_convergentSeq_iff, memConvergentSeq_def]
        obtain ⟨lx, hlx⟩ := (memConvergentSeq_def _).mp ((mem_convergentSeq_iff ℝ x.1).mp x.2)
        obtain ⟨ly, hly⟩ := (memConvergentSeq_def _).mp ((mem_convergentSeq_iff ℝ y.1).mp y.2)
        exact ⟨max lx ly, hlx.max hly⟩⟩

/-- Pointwise binary meet on `ConvergentSeq ℝ`. -/
instance instMin : Min (ConvergentSeq ℝ) where
  min x y :=
    ⟨⟨fun n ↦ min (x.1 n) (y.1 n), by
      change Memℓp (fun n ↦ min (x.1 n) (y.1 n)) ∞
      rw [memℓp_infty_iff]
      refine ⟨max ‖x.1‖ ‖y.1‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hx := lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n
      have hy := lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 n
      rw [Real.norm_eq_abs, abs_le] at hx hy ⊢
      exact ⟨le_min (le_trans (neg_le_neg (le_max_left ‖x.1‖ ‖y.1‖)) hx.1)
        (le_trans (neg_le_neg (le_max_right ‖x.1‖ ‖y.1‖)) hy.1),
        min_le_of_left_le (hx.2.trans (le_max_left ‖x.1‖ ‖y.1‖))⟩⟩,
      by
        rw [mem_convergentSeq_iff, memConvergentSeq_def]
        obtain ⟨lx, hlx⟩ := (memConvergentSeq_def _).mp ((mem_convergentSeq_iff ℝ x.1).mp x.2)
        obtain ⟨ly, hly⟩ := (memConvergentSeq_def _).mp ((mem_convergentSeq_iff ℝ y.1).mp y.2)
        exact ⟨min lx ly, hlx.min hly⟩⟩

@[simp, grind =]
theorem sup_apply (x y : ConvergentSeq ℝ) (n : ℕ) : (x ⊔ y).1 n = max (x.1 n) (y.1 n) :=
  rfl

@[simp, grind =]
theorem inf_apply (x y : ConvergentSeq ℝ) (n : ℕ) : (x ⊓ y).1 n = min (x.1 n) (y.1 n) :=
  rfl

/-- Pointwise lattice structure on `ConvergentSeq ℝ`. -/
instance instLattice : Lattice (ConvergentSeq ℝ) :=
  Function.Injective.lattice (fun x : ConvergentSeq ℝ ↦ (x.1 : ℕ → ℝ))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise translation invariance of order on `ConvergentSeq ℝ`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ConvergentSeq ℝ) where
  add_le_add_left _ _ hxy z n := add_le_add_left (hxy n) (z.1 n)

/-- Pointwise nonnegative scalar monotonicity on `ConvergentSeq ℝ`. -/
instance instPosSMulMono : PosSMulMono ℝ (ConvergentSeq ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy n := mul_le_mul_of_nonneg_left (hxy n) hc

@[simp, grind =]
theorem abs_apply (x : ConvergentSeq ℝ) (n : ℕ) : |x|.1 n = |x.1 n| := by
  change (x ⊔ -x).1 n = x.1 n ⊔ -x.1 n
  simp [sup_apply]

@[simp, grind =]
theorem posPart_apply (x : ConvergentSeq ℝ) (n : ℕ) : x⁺.1 n = (x.1 n)⁺ := by
  simp [posPart_def, sup_apply]

@[simp, grind =]
theorem negPart_apply (x : ConvergentSeq ℝ) (n : ℕ) : x⁻.1 n = (x.1 n)⁻ := by
  simp [negPart_def, sup_apply]

/-- The supremum norm on `ConvergentSeq ℝ` is solid. -/
instance instHasSolidNorm : HasSolidNorm (ConvergentSeq ℝ) where
  solid {x y} hxy := by
    change ‖x.1‖ ≤ ‖y.1‖
    refine lp.norm_le_of_forall_le (norm_nonneg y.1) fun n ↦ ?_
    have hn : |x.1 n| ≤ |y.1 n| := by
      simpa only [abs_apply] using le_def.mp hxy n
    have hy : |y.1 n| ≤ ‖y.1‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 n
    rw [Real.norm_eq_abs]
    exact hn.trans hy

/-- The supremum norm on `ConvergentSeq ℝ` is an abstract `M`-norm. -/
instance instHasAMNorm : HasAMNorm (ConvergentSeq ℝ) where
  norm_sup_eq_max x y hx hy := by
    apply le_antisymm
    · change ‖(x ⊔ y).1‖ ≤ max ‖x‖ ‖y‖
      refine lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg x)) fun n ↦ ?_
      rw [sup_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (le_def.mp hx n))]
      have hx' : |x.1 n| ≤ ‖x.1‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n
      have hy' : |y.1 n| ≤ ‖y.1‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 n
      exact max_le ((le_abs_self _).trans (hx'.trans (le_max_left _ _)))
        ((le_abs_self _).trans (hy'.trans (le_max_right _ _)))
    · exact max_le
        (norm_le_norm_of_nonneg_of_le hx le_sup_left)
        (norm_le_norm_of_nonneg_of_le hy le_sup_right)

end SequenceSpace.ConvergentSeq
