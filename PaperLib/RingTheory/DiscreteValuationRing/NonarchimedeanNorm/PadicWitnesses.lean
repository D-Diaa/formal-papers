/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.NonarchimedeanNorm.LatticeReduction
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Concrete `p`-adic Witnesses and Hypothesis-Sharpness Counterexamples

Concrete `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples on `Fin 2 → ℚ_[p]` with
the standard `ℤ_[p]`-lattice `ℤ_[p]^2` for the DVR non-Archimedean norm, reduction, and lifting
theory in `PaperLib.RingTheory.DiscreteValuationRing.NonarchimedeanNorm.LatticeReduction`:

## Main declarations

- `IsDiscreteValuationRing.stdPadicLattice`, `IsDiscreteValuationRing.stdPadicBasis`: the standard
  full `ℤ_[p]`-lattice `ℤ_[p]^2 ⊆ ℚ_[p]^2` and its canonical `ℤ_[p]`-basis.
- `IsDiscreteValuationRing.witness_unitSpread_bijection`: positive `[Nontrivial]` witness on
  `ℚ_[p]^2` verifying the exact reduction–lifting bijection and relative weight preservation
  `{0, 1}` under `HasUnitSpread`.
- `IsDiscreteValuationRing.witness_relativeMaxWeight_strict_triangle`: strict triangle inequality
  witness for `NonarchimedeanNorm.relativeMaxWeight` on `ℚ_[p]^2`.
- `IsDiscreteValuationRing.witness_latticeNorm_basis_sharpness`: sharpness of
  `diagonalizes_latticeNorm_tfae` (diagonalizing bases need not lie in `Λ`, and primitive `K`-bases
  need not diagonalize `latticeNorm`).
- `IsDiscreteValuationRing.witness_hasUnitSpread_sharpness`: sharpness of `HasUnitSpread` (weights
  `(0, 2)` on `ℚ_[p]^2` give two distinct norms with the same reduction and a canonical lift whose
  reduction fails to recover `η`).
-/

@[expose] public section

namespace IsDiscreteValuationRing

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- The standard `ℤ_[p]`-lattice `ℤ_[p]^2 ⊆ ℚ_[p]^2`. -/
noncomputable def stdPadicLattice : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) :=
  Submodule.span ℤ_[p] (Set.range (Pi.basisFun ℚ_[p] (Fin 2)))

instance : Submodule.IsFullLattice ℚ_[p] (stdPadicLattice p) where
  toIsLattice := Submodule.IsLattice.of_fg ℚ_[p] (Submodule.fg_span (Set.finite_range _))
  span_eq_top := eq_top_iff.mpr <|
    (Pi.basisFun ℚ_[p] (Fin 2)).span_eq.symm.le.trans (Submodule.span_mono Submodule.subset_span)

/-- Equivalence `(Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] stdPadicLattice p` sending `c ↦ ∑ i, c i • e_i`. -/
noncomputable def stdPadicEquiv :
    (Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] stdPadicLattice p :=
  LinearEquiv.ofBijective
    ({ toFun := fun c ↦
        ⟨fun i ↦ algebraMap ℤ_[p] ℚ_[p] (c i), by
          have hsum : (fun i : Fin 2 ↦ algebraMap ℤ_[p] ℚ_[p] (c i)) =
              ∑ i : Fin 2, c i • Pi.basisFun ℚ_[p] (Fin 2) i := by
            ext j
            fin_cases j <;> simp [Pi.basisFun_apply, Pi.single_apply, Algebra.smul_def]
          rw [hsum]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)⟩
       map_add' := fun c d ↦ Subtype.ext <| by ext i; simp
       map_smul' := fun r c ↦ Subtype.ext <| by ext i; simp [Algebra.smul_def] } :
      (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] stdPadicLattice p)
    ⟨fun c d h ↦ funext fun i ↦
      IsFractionRing.injective ℤ_[p] ℚ_[p] (congrFun (congrArg Subtype.val h) i),
     fun ⟨x, hx⟩ ↦ by
      rw [stdPadicLattice, Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨fun i ↦ c i, Subtype.ext <| ?_⟩
      ext j; dsimp only
      rw [← hc, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      fin_cases j <;> simp [Pi.basisFun_apply, Algebra.smul_def]⟩

/-- Applying `stdPadicEquiv p` embeds each coordinate via `algebraMap ℤ_[p] ℚ_[p]`. -/
@[simp] lemma stdPadicEquiv_apply (c : Fin 2 → ℤ_[p]) (i : Fin 2) :
    (stdPadicEquiv p c).1 i = algebraMap ℤ_[p] ℚ_[p] (c i) := rfl

/-- The standard `ℤ_[p]`-basis of `stdPadicLattice p`. -/
noncomputable def stdPadicBasis : Module.Basis (Fin 2) ℤ_[p] (stdPadicLattice p) :=
  (Pi.basisFun ℤ_[p] (Fin 2)).map (stdPadicEquiv p)

/-- Coordinates of the standard `ℤ_[p]`-basis vectors agree with the standard `ℚ_[p]`-basis. -/
@[simp] lemma stdPadicBasis_apply_val (i j : Fin 2) :
    (stdPadicBasis p i).1 j = Pi.basisFun ℚ_[p] (Fin 2) i j := by
  rw [stdPadicBasis, Module.Basis.map_apply]
  change algebraMap ℤ_[p] ℚ_[p] (Pi.basisFun ℤ_[p] (Fin 2) i j) = Pi.basisFun ℚ_[p] (Fin 2) i j
  fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]

/-- Extending `stdPadicBasis p` to `ℚ_[p]` recovers `Pi.basisFun ℚ_[p] (Fin 2)`. -/
@[simp] lemma stdPadicBasis_extend :
    (stdPadicBasis p).extendOfIsFullLattice ℚ_[p] = Pi.basisFun ℚ_[p] (Fin 2) := by
  ext i j
  rw [Module.Basis.extendOfIsFullLattice_apply, stdPadicBasis_apply_val]

private lemma stdPadicBasis_repr_eq_val (s : stdPadicLattice p) (i : Fin 2) :
    (Pi.basisFun ℚ_[p] (Fin 2)).repr s.1 i =
      algebraMap ℤ_[p] ℚ_[p] ((stdPadicBasis p).repr s i) := by
  have h := congrFun (congrArg Subtype.val ((stdPadicEquiv p).apply_symm_apply s)) i
  rw [Pi.basisFun_repr, stdPadicBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Pi.basisFun_repr]
  exact h.symm

private lemma latticeNorm_stdPadic :
    latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) =
      NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
        (Pi.basisFun ℚ_[p] (Fin 2)) (fun _ ↦ 0) := by
  rw [latticeNorm_eq_ofBasis ℤ_[p] ℚ_[p] (stdPadicLattice p) (stdPadicBasis p),
    stdPadicBasis_extend]

/-- **Positive `[Nontrivial]` witness**: on `ℚ_[p]^2` with lattice `ℤ_[p]^2`, the unit-spread
norm with weights `(0, 1)` satisfies the exact reduction–lifting bijection and preserves relative
weights `{0, 1}`. -/
theorem witness_unitSpread_bijection :
    ∃ (χ : NonarchimedeanNorm (dvrAddVal ℤ_[p] ℚ_[p]) (Fin 2 → ℚ_[p])) (hχ : χ.IsDiagonalizable),
      HasUnitSpread (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ hχ) ∧
      liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ hχ) =
        χ ∧
      NonarchimedeanNorm.relativeWeightMultiset χ (latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)) =
        {0, 1} := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  let χ := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![0, 1]
  have hdiag : χ.Diagonalizes ((stdPadicBasis p).extendOfIsFullLattice ℚ_[p]) := by
    rw [stdPadicBasis_extend]; exact NonarchimedeanNorm.diagonalizes_ofBasis b ![0, 1]
  have hχ : χ.IsDiagonalizable :=
    ⟨b.reindex (Fin.castOrderIso (Module.finrank_fin_fun ℚ_[p]).symm).toEquiv,
      NonarchimedeanNorm.diagonalizes_reindex
        (NonarchimedeanNorm.diagonalizes_ofBasis b ![0, 1]) _⟩
  obtain ⟨hred_d, hred_v⟩ :=
    reduceNorm_diagonalizes_of_simultaneous ℤ_[p] ℚ_[p] (stdPadicLattice p) hχ hdiag
  have hv : ∀ k, χ (stdPadicBasis p k).1 = ((![0, 1] : Fin 2 → ℝ) k : WithTop ℝ) := fun k ↦ by
    rw [← Module.Basis.extendOfIsFullLattice_apply (A := ℚ_[p]), stdPadicBasis_extend,
      NonarchimedeanNorm.ofBasis_apply_basis]
  have hsp : HasUnitSpread (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ hχ) := by
    rw [hasUnitSpread_iff_of_diagonalizes hred_d]; intro i j
    rw [basisOfRes₀_apply, basisOfRes₀_apply, hred_v i, hred_v j, hv i, hv j]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨χ, hχ, hsp, liftNorm_reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) hχ hsp, ?_⟩
  have hlat_diag :=
    latticeNorm_diagonalizes_extendOfIsLattice ℤ_[p] ℚ_[p] (stdPadicLattice p) (stdPadicBasis p)
  rw [NonarchimedeanNorm.relativeWeightMultiset_eq_of_diagonalizes hdiag hlat_diag,
    NonarchimedeanNorm.relativeWeightMultisetOfBasis_def, stdPadicBasis_extend,
    latticeNorm_stdPadic]
  rw [show (Finset.univ : Finset (Fin 2)).val = ({0, 1} : Multiset (Fin 2)) from rfl]
  simp only [χ, b, NonarchimedeanNorm.ofBasis_apply_basis, WithTop.untopD_coe]
  norm_num

/-- **Strict triangle inequality witness for `relativeMaxWeight`** on `ℚ_[p]^2`:
`λ_max(χ₁, χ₁) = 0 < 2 = λ_max(χ₁, χ₂) + λ_max(χ₂, χ₁)`. -/
theorem witness_relativeMaxWeight_strict_triangle :
    ∃ χ₁ χ₂ : NonarchimedeanNorm (dvrAddVal ℤ_[p] ℚ_[p]) (Fin 2 → ℚ_[p]),
      NonarchimedeanNorm.relativeMaxWeight χ₁ χ₁ <
        NonarchimedeanNorm.relativeMaxWeight χ₁ χ₂ +
          NonarchimedeanNorm.relativeMaxWeight χ₂ χ₁ := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  let χ₁ := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![1, 0]
  let χ₂ := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![0, 1]
  refine ⟨χ₁, χ₂, ?_⟩
  have h11 : NonarchimedeanNorm.relativeMaxWeight χ₁ χ₁ = 0 := by
    rw [NonarchimedeanNorm.relativeMaxWeight_eq_max'_of_diagonalizes χ₁ χ₁
      (NonarchimedeanNorm.diagonalizes_ofBasis b ![1, 0])]
    simp [Fin.univ_succ]
  have h12 : NonarchimedeanNorm.relativeMaxWeight χ₁ χ₂ = 1 := by
    rw [NonarchimedeanNorm.relativeMaxWeight_eq_max'_of_diagonalizes χ₁ χ₂
      (NonarchimedeanNorm.diagonalizes_ofBasis b ![1, 0])]
    simp [χ₁, χ₂, Fin.univ_succ]
  have h21 : NonarchimedeanNorm.relativeMaxWeight χ₂ χ₁ = 1 := by
    rw [NonarchimedeanNorm.relativeMaxWeight_eq_max'_of_diagonalizes χ₂ χ₁
      (NonarchimedeanNorm.diagonalizes_ofBasis b ![0, 1])]
    simp [χ₁, χ₂, Fin.univ_succ]
  linarith

/-- **Sharpness of `diagonalizes_latticeNorm_tfae`**:
1. Diagonalizing bases of `latticeNorm` can have vectors outside `Λ` (`b_i ∈ Kˣ` cannot be
   restricted to `R`).
2. A `K`-basis of primitive elements of `Λ` need NOT diagonalize `latticeNorm` when it fails to
   form an `R`-basis of `Λ`. -/
theorem witness_latticeNorm_basis_sharpness :
    (∃ s : Module.Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p]),
      (latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)).Diagonalizes s ∧
      s 0 ∉ stdPadicLattice p) ∧
    (∃ t : Module.Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p]),
      (∀ i, IsPrimitive ℤ_[p] ℚ_[p] (stdPadicLattice p) (t i)) ∧
      ¬ (latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)).Diagonalizes t) := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  have hpK : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_alg : algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) = (p : ℚ_[p]) := map_natCast _ p
  have hp_val : dvrAddVal ℤ_[p] ℚ_[p] (p : ℚ_[p]) = (1 : WithTop ℝ) := by
    rw [← hp_alg]; exact dvrAddVal_uniformizer ℤ_[p] ℚ_[p] PadicInt.irreducible_p
  refine ⟨?_, ?_⟩
  · let u : Fin 2 → ℚ_[p]ˣ := ![Units.mk0 (p : ℚ_[p])⁻¹ (inv_ne_zero hpK), 1]
    refine ⟨b.unitsSMul u, ?_, ?_⟩
    · have hd := latticeNorm_diagonalizes_extendOfIsLattice ℤ_[p] ℚ_[p] (stdPadicLattice p)
        (stdPadicBasis p)
      rw [stdPadicBasis_extend] at hd
      exact NonarchimedeanNorm.diagonalizes_scale hd u
    · rw [← latticeNorm_nonneg_iff ℤ_[p] ℚ_[p] (stdPadicLattice p), Module.Basis.unitsSMul_apply,
        Units.smul_def, (latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)).map_smul,
        latticeNorm_stdPadic, NonarchimedeanNorm.ofBasis_apply_basis, WithTop.coe_zero, add_zero]
      have hval : dvrAddVal ℤ_[p] ℚ_[p] (u 0 : ℚ_[p]) = ((-1 : ℝ) : WithTop ℝ) := by
        simp [u, hp_val]
      rw [hval, ← WithTop.coe_zero, WithTop.coe_le_coe]
      norm_num
  · let fwd : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
      { toFun := fun v ↦ ![v 0 + v 1, (p : ℚ_[p]) * v 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
    let inv : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
      { toFun := fun v ↦ ![v 0 - (p : ℚ_[p])⁻¹ * v 1, (p : ℚ_[p])⁻¹ * v 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
    let e : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
      LinearEquiv.ofLinearMap fwd inv
        (by ext v i; fin_cases i <;> simp [fwd, inv, mul_inv_cancel_left₀ hpK])
        (by ext v i; fin_cases i <;> simp [fwd, inv, inv_mul_cancel_left₀ hpK])
    let t := b.map e
    have ht0 : t 0 = b 0 := by ext j; fin_cases j <;> simp [t, b, e, fwd]
    have ht1 : t 1 = b 0 + (p : ℚ_[p]) • b 1 := by ext j; fin_cases j <;> simp [t, b, e, fwd]
    have ht1_val : latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) (t 1) = 0 := by
      rw [latticeNorm_stdPadic, ht1, NonarchimedeanNorm.ofBasis_def]
      refine le_antisymm ((NonarchimedeanNorm.iInf_withTop_le _ 0).trans_eq (by simp [b]))
        ((NonarchimedeanNorm.le_iInf_withTop_iff _ _).mpr fun j ↦ ?_)
      fin_cases j <;> simp [b, hp_val]
    refine ⟨t, fun i ↦ ?_, fun hdiag ↦ ?_⟩
    · rw [isPrimitive_iff_latticeNorm_eq_zero]
      fin_cases i
      · change latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) (t 0) = 0
        rw [latticeNorm_stdPadic, ht0, NonarchimedeanNorm.ofBasis_apply_basis]; rfl
      · exact ht1_val
    · have hdiff := hdiag (t 1 - t 0)
      have hsub : t 1 - t 0 = (p : ℚ_[p]) • b 1 := by rw [ht1, ht0]; abel
      have hlhs : latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) (t 1 - t 0) = 1 := by
        rw [hsub, (latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)).map_smul, latticeNorm_stdPadic,
          NonarchimedeanNorm.ofBasis_apply_basis, hp_val, WithTop.coe_zero, add_zero]
      have hle : latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) (t 1 - t 0) ≤
          dvrAddVal ℤ_[p] ℚ_[p] (t.repr (t 1 - t 0) 1) +
            latticeNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) (t 1) := by
        rw [hdiff]; exact NonarchimedeanNorm.iInf_withTop_le _ 1
      have hle' : ((1 : ℝ) : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ) := by
        simpa [hlhs, map_sub, t.repr_self, ht1_val] using hle
      exact absurd (WithTop.coe_le_coe.mp hle') (by norm_num)

private lemma witness_hasUnitSpread_sheared_res :
    ∀ i, res₀ (stdPadicLattice p)
      ((![stdPadicBasis p 0, stdPadicBasis p 1 + (p : ℤ_[p]) • stdPadicBasis p 0] :
          Fin 2 → stdPadicLattice p) i) =
      basisOfRes₀ ℤ_[p] (stdPadicLattice p) (stdPadicBasis p) i := fun i ↦ by
  have hres_p : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((PadicInt.irreducible_p (p := p)).maximalIdeal_eq ▸ Ideal.subset_span rfl)
  fin_cases i
  · simp [basisOfRes₀_apply]
  · change res₀ (stdPadicLattice p) (stdPadicBasis p 1 + (p : ℤ_[p]) • stdPadicBasis p 0) =
      basisOfRes₀ ℤ_[p] (stdPadicLattice p) (stdPadicBasis p) 1
    rw [map_add, res₀_smul, hres_p, zero_smul, add_zero, basisOfRes₀_apply]

private lemma witness_hasUnitSpread_liftNorm_eq
    (h₁ : (NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
      (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2]).IsDiagonalizable)
    (hr1_d : (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
      (NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
        (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2]) h₁).Diagonalizes
      (basisOfRes₀ ℤ_[p] (stdPadicLattice p) (stdPadicBasis p)))
    (hr1_v : ∀ i, reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
      (NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
        (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2]) h₁
      (res₀ (stdPadicLattice p) (stdPadicBasis p i)) =
      NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
        (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2] (stdPadicBasis p i).1)
    (hge1 : ((1 : ℝ) : WithTop ℝ) ≤ liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
      (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
        (NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
          (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2]) h₁) (Pi.basisFun ℚ_[p] (Fin 2) 0))
    (hge2 : ((2 : ℝ) : WithTop ℝ) ≤ liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
      (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
        (NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
          (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2]) h₁) (Pi.basisFun ℚ_[p] (Fin 2) 1)) :
    liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
      (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
        (NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p])
          (Pi.basisFun ℚ_[p] (Fin 2)) ![0, 2]) h₁) =
    NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) (Pi.basisFun ℚ_[p] (Fin 2)) ![1, 2] := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  let E0 := stdPadicBasis p
  let χ₁ := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![0, 2]
  let η := reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁
  let χL := liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) η
  let ψ12 := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![1, 2]
  have hE0_val : ∀ i, (E0 i).1 = b i := fun i ↦ by
    rw [← Module.Basis.extendOfIsFullLattice_apply (A := ℚ_[p]), stdPadicBasis_extend]
  have hη_le2 : ∀ t : stdPadicLattice p, res₀ (stdPadicLattice p) t ≠ 0 →
      η (res₀ (stdPadicLattice p) t) ≤ (2 : WithTop ℝ) := by
    intro t hres
    obtain ⟨s', hs', hval'⟩ := exists_lift_eq_reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) h₁ hres
    rw [← hval', NonarchimedeanNorm.ofBasis_def]
    by_cases hu0 : IsUnit (E0.repr s' 0)
    · refine (NonarchimedeanNorm.iInf_withTop_le _ 0).trans ?_
      rw [stdPadicBasis_repr_eq_val p s' 0,
        (dvrAddVal_eq_zero_iff_isUnit ℤ_[p] ℚ_[p] _).mpr hu0, zero_add]; norm_num
    · have hu1 : IsUnit (E0.repr s' 1) := by
        by_contra hu1
        have : res₀ (stdPadicLattice p) s' = 0 := by
          rw [← E0.sum_repr s', map_sum, Fin.sum_univ_two]
          have hm0 : IsLocalRing.residue ℤ_[p] (E0.repr s' 0) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hu0)
          have hm1 : IsLocalRing.residue ℤ_[p] (E0.repr s' 1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hu1)
          rw [res₀_smul, res₀_smul, hm0, hm1, zero_smul, zero_smul, add_zero]
        exact hres (hs' ▸ this)
      refine (NonarchimedeanNorm.iInf_withTop_le _ 1).trans ?_
      rw [stdPadicBasis_repr_eq_val p s' 1,
        (dvrAddVal_eq_zero_iff_isUnit ℤ_[p] ℚ_[p] _).mpr hu1, zero_add]; norm_num
  have hgen_le : ∀ t : stdPadicLattice p, res₀ (stdPadicLattice p) t ≠ 0 →
      η (res₀ (stdPadicLattice p) t) ≤ ψ12 t.1 := by
    intro t hres
    rw [NonarchimedeanNorm.ofBasis_def, NonarchimedeanNorm.le_iInf_withTop_iff]; intro i
    have hti : (0 : WithTop ℝ) ≤ dvrAddVal ℤ_[p] ℚ_[p] (b.repr t.1 i) := by
      rw [dvrAddVal_nonneg_iff_mem_range]
      exact ⟨E0.repr t i, (stdPadicBasis_repr_eq_val p t i).symm⟩
    fin_cases i
    · change η (res₀ (stdPadicLattice p) t) ≤
        dvrAddVal ℤ_[p] ℚ_[p] (b.repr t.1 0) + ((1 : ℝ) : WithTop ℝ)
      by_cases hu : IsUnit (E0.repr t 0)
      · have hη0 : η (res₀ (stdPadicLattice p) t) ≤ (0 : WithTop ℝ) := by
          rw [hr1_d (res₀ (stdPadicLattice p) t)]
          let e0 := basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0
          have hrc : e0.repr (res₀ (stdPadicLattice p) t) 0 =
              IsLocalRing.residue ℤ_[p] (E0.repr t 0) := by
            have h1 := congrArg (fun σ ↦ e0.repr σ 0)
              (congrArg (res₀ (stdPadicLattice p)) (E0.sum_repr t).symm)
            rw [map_sum, Fin.sum_univ_two, res₀_smul, res₀_smul, map_add,
              LinearEquiv.map_smul, LinearEquiv.map_smul] at h1
            have he00 : res₀ (stdPadicLattice p) (E0 0) = e0 0 :=
              (basisOfRes₀_apply ℤ_[p] (stdPadicLattice p) E0 0).symm
            have he01 : res₀ (stdPadicLattice p) (E0 1) = e0 1 :=
              (basisOfRes₀_apply ℤ_[p] (stdPadicLattice p) E0 1).symm
            rw [he00, he01, e0.repr_self, e0.repr_self] at h1; simpa using h1
          have hne0 : e0.repr (res₀ (stdPadicLattice p) t) 0 ≠ 0 := fun h0 ↦
            (IsLocalRing.mem_maximalIdeal _).mp
              (Ideal.Quotient.eq_zero_iff_mem.mp (hrc ▸ h0)) hu
          refine (NonarchimedeanNorm.iInf_withTop_le _ 0).trans_eq ?_
          rw [NonarchimedeanNorm.trivAddVal_of_ne_zero hne0, zero_add, basisOfRes₀_apply,
            hr1_v 0, hE0_val 0, NonarchimedeanNorm.ofBasis_apply_basis]; rfl
        exact hη0.trans (le_trans (by norm_num : (0 : WithTop ℝ) ≤ 0 + 1)
          (add_le_add_left hti 1))
      · have hpos : (1 : WithTop ℝ) ≤ dvrAddVal ℤ_[p] ℚ_[p] (b.repr t.1 0) := by
          rw [stdPadicBasis_repr_eq_val p t 0]
          by_cases h0 : E0.repr t 0 = 0
          · rw [show (stdPadicBasis p).repr t 0 = 0 from h0, map_zero]; simp
          have h0K : algebraMap ℤ_[p] ℚ_[p] (E0.repr t 0) ≠ 0 := by
            simpa [map_eq_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])] using h0
          obtain ⟨n, hn⟩ := dvrAddVal_eq_int_of_ne_zero ℤ_[p] ℚ_[p] h0K
          have hgt := (dvrAddVal_pos_iff ℤ_[p] ℚ_[p] _).mpr
            ((IsLocalRing.mem_maximalIdeal _).mpr hu)
          rw [hn, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hgt
          have h0n : (0 : ℤ) < n := by exact_mod_cast hgt
          have h1n : (1 : ℤ) ≤ n := by omega
          rw [hn, ← WithTop.coe_one, WithTop.coe_le_coe]; exact_mod_cast h1n
        exact (hη_le2 t hres).trans (by
          calc (2 : WithTop ℝ) = (1 : WithTop ℝ) + 1 := by norm_num
            _ ≤ dvrAddVal ℤ_[p] ℚ_[p] (b.repr t.1 0) + 1 := add_le_add_left hpos 1)
    · change η (res₀ (stdPadicLattice p) t) ≤
        dvrAddVal ℤ_[p] ℚ_[p] (b.repr t.1 1) + ((2 : ℝ) : WithTop ℝ)
      exact (hη_le2 t hres).trans (by
        calc (2 : WithTop ℝ) = 0 + 2 := by norm_num
          _ ≤ dvrAddVal ℤ_[p] ℚ_[p] (b.repr t.1 1) + 2 := add_le_add_left hti 2)
  have hψ : ∀ l s, s ∈ liftFiltration ℤ_[p] ℚ_[p] (stdPadicLattice p) η l ↔
      (l : WithTop ℝ) ≤ ψ12 s := fun l s ↦ ⟨fun hs ↦
    liftFiltration_induction ℤ_[p] ℚ_[p] (stdPadicLattice p) η
      (fun a t hres hl ↦ by rw [ψ12.map_smul]; exact hl.trans (add_le_add_right (hgen_le t hres) _))
      (by simp) (fun x y _ _ hx hy ↦ le_trans (le_min hx hy) (ψ12.min_le_map_add x y))
      (fun x _ hx ↦ by simpa [ψ12.map_neg] using hx) hs,
    fun hle ↦ by
      rw [← b.sum_repr s, Fin.sum_univ_two]
      refine AddSubgroup.add_mem _ ?_ ?_
      · have hle0 : (l : WithTop ℝ) ≤ dvrAddVal ℤ_[p] ℚ_[p] (b.repr s 0) + 1 := by
          have := hle.trans (NonarchimedeanNorm.iInf_withTop_le _ 0); simpa using this
        rw [← liftNorm_toFiltration_eq, NonarchimedeanNorm.mem_toFiltration_iff, χL.map_smul]
        exact hle0.trans (add_le_add_right hge1 _)
      · have hle1 : (l : WithTop ℝ) ≤ dvrAddVal ℤ_[p] ℚ_[p] (b.repr s 1) + 2 := by
          have := hle.trans (NonarchimedeanNorm.iInf_withTop_le _ 1); simpa using this
        rw [← liftNorm_toFiltration_eq, NonarchimedeanNorm.mem_toFiltration_iff, χL.map_smul]
        exact hle1.trans (add_le_add_right hge2 _)⟩
  ext s; by_cases hs : s = 0; · simp [hs]
  lift χL s to ℝ using χL.map_ne_top_iff.mpr hs with a ha
  lift ψ12 s to ℝ using ψ12.map_ne_top_iff.mpr hs with c hc
  have hiff : ∀ l : ℝ,
      (l : WithTop ℝ) ≤ (a : WithTop ℝ) ↔ (l : WithTop ℝ) ≤ (c : WithTop ℝ) := fun l ↦ by
    have h1 := hψ l s
    rw [← liftNorm_toFiltration_eq, NonarchimedeanNorm.mem_toFiltration_iff] at h1
    change (l : WithTop ℝ) ≤ χL s ↔ (l : WithTop ℝ) ≤ ψ12 s at h1
    rwa [← ha, ← hc] at h1
  change χL s = ψ12 s
  rw [← ha, ← hc, WithTop.coe_eq_coe]
  exact le_antisymm (WithTop.coe_le_coe.mp ((hiff a).mp le_rfl))
    (WithTop.coe_le_coe.mp ((hiff c).mpr le_rfl))

/-- **Sharpness of `HasUnitSpread`**: when the spread exceeds `1` (here weights `(0, 2)` on
`ℚ_[p]^2`), two distinct norms `χ₁ ≠ χ₂` have the exact same central-fiber reduction `η`, and
lifting `η` fails to invert reduction (`reduceNorm (liftNorm η) ≠ η`). -/
theorem witness_hasUnitSpread_sharpness :
    ∃ (χ₁ χ₂ : NonarchimedeanNorm (dvrAddVal ℤ_[p] ℚ_[p]) (Fin 2 → ℚ_[p]))
      (h₁ : χ₁.IsDiagonalizable) (h₂ : χ₂.IsDiagonalizable),
      χ₁ ≠ χ₂ ∧
      reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁ =
        reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₂ h₂ ∧
      ∃ hL : (liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
          (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁)).IsDiagonalizable,
        reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
          (liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p)
            (reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁)) hL ≠
          reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁ := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  have hpK : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_alg : algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) = (p : ℚ_[p]) := map_natCast _ p
  have hp_val : dvrAddVal ℤ_[p] ℚ_[p] (p : ℚ_[p]) = (1 : WithTop ℝ) := by
    rw [← hp_alg]; exact dvrAddVal_uniformizer ℤ_[p] ℚ_[p] PadicInt.irreducible_p
  let E0 := stdPadicBasis p
  let E1_vec : Fin 2 → stdPadicLattice p := ![E0 0, E0 1 + (p : ℤ_[p]) • E0 0]
  have hE1_res : ∀ i : Fin 2, res₀ (stdPadicLattice p) (E1_vec i) =
      basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0 i := witness_hasUnitSpread_sheared_res p
  let E1 := basisOfRes₀Lift ℤ_[p] ℚ_[p] (stdPadicLattice p)
    (basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0) E1_vec hE1_res
  let b1 := E1.extendOfIsFullLattice ℚ_[p]
  let χ₁ := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![0, 2]
  let χ₂ := NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b1 ![0, 2]
  have h₁ : χ₁.IsDiagonalizable :=
    ⟨b.reindex (Fin.castOrderIso (Module.finrank_fin_fun ℚ_[p]).symm).toEquiv,
      NonarchimedeanNorm.diagonalizes_reindex
        (NonarchimedeanNorm.diagonalizes_ofBasis b ![0, 2]) _⟩
  have h₂ : χ₂.IsDiagonalizable :=
    ⟨b1.reindex (Fin.castOrderIso (Module.finrank_fin_fun ℚ_[p]).symm).toEquiv,
      NonarchimedeanNorm.diagonalizes_reindex
        (NonarchimedeanNorm.diagonalizes_ofBasis b1 ![0, 2]) _⟩
  have hd1 : χ₁.Diagonalizes (E0.extendOfIsFullLattice ℚ_[p]) := by
    rw [stdPadicBasis_extend]; exact NonarchimedeanNorm.diagonalizes_ofBasis b ![0, 2]
  have hd2 : χ₂.Diagonalizes (E1.extendOfIsFullLattice ℚ_[p]) :=
    NonarchimedeanNorm.diagonalizes_ofBasis b1 ![0, 2]
  obtain ⟨hr1_d, hr1_v⟩ :=
    reduceNorm_diagonalizes_of_simultaneous ℤ_[p] ℚ_[p] (stdPadicLattice p) h₁ hd1
  obtain ⟨hr2_d, hr2_v⟩ :=
    reduceNorm_diagonalizes_of_simultaneous ℤ_[p] ℚ_[p] (stdPadicLattice p) h₂ hd2
  have hE0_val : ∀ i, (E0 i).1 = b i := fun i ↦ by
    rw [← Module.Basis.extendOfIsFullLattice_apply (A := ℚ_[p]), stdPadicBasis_extend]
  have hred_eq : reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁ =
      reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₂ h₂ := by
    have hbeq : basisOfRes₀ ℤ_[p] (stdPadicLattice p) E1 =
        basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0 := by
      ext i; rw [basisOfRes₀_apply, basisOfRes₀Lift_apply, hE1_res i]
    ext σ; rw [hr1_d σ, hr2_d σ, hbeq]; congr 1; ext i; congr 1
    have hres_eq : res₀ (stdPadicLattice p) (E0 i) = res₀ (stdPadicLattice p) (E1 i) := by
      simpa [basisOfRes₀_apply] using congrFun (congrArg DFunLike.coe hbeq.symm) i
    rw [basisOfRes₀_apply, hr1_v i, hres_eq, hr2_v i, hE0_val i,
      ← Module.Basis.extendOfIsFullLattice_apply (A := ℚ_[p]),
      NonarchimedeanNorm.ofBasis_apply_basis, NonarchimedeanNorm.ofBasis_apply_basis]
  have hb1_0 : b1 0 = b 0 := by
    rw [Module.Basis.extendOfIsFullLattice_apply]; simp [E1, E1_vec, hE0_val]
  have hb1_1 : b1 1 = b 1 + (p : ℚ_[p]) • b 0 := by
    rw [Module.Basis.extendOfIsFullLattice_apply]
    simp only [E1, basisOfRes₀Lift_apply, E1_vec, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, ← algebraMap_smul ℚ_[p], hp_alg,
      hE0_val 1, hE0_val 0]
  have hne : χ₁ ≠ χ₂ := fun heq ↦ by
    have hb_eq : b 1 = b1 1 - (p : ℚ_[p]) • b1 0 := by rw [hb1_1, hb1_0]; abel
    have hv1 : χ₁ (b 1) = (2 : WithTop ℝ) := by
      rw [NonarchimedeanNorm.ofBasis_apply_basis]; norm_num
    have hv2 : χ₂ (b 1) ≤ (1 : WithTop ℝ) := by
      rw [hb_eq, NonarchimedeanNorm.ofBasis_def]
      refine (NonarchimedeanNorm.iInf_withTop_le _ 0).trans_eq ?_
      simp [map_sub, map_smul, b1.repr_self, (dvrAddVal ℤ_[p] ℚ_[p]).map_neg, hp_val]
    rw [← heq, hv1] at hv2; norm_num at hv2
  refine ⟨χ₁, χ₂, h₁, h₂, hne, hred_eq, ?_⟩
  set η := reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) χ₁ h₁
  set χL := liftNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) η
  have h1_mem : b 1 ∈ liftFiltration ℤ_[p] ℚ_[p] (stdPadicLattice p) η 2 := by
    rw [← one_smul ℚ_[p] (b 1), ← hE0_val 1]
    exact mem_liftFiltration_of_smul ℤ_[p] ℚ_[p] (stdPadicLattice p) η 1 (E0 1)
      (by rw [← basisOfRes₀_apply ℤ_[p] (stdPadicLattice p) E0 1]
          exact (basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0).ne_zero 1)
      (by rw [dvrAddVal_one, zero_add, hr1_v 1, hE0_val 1, NonarchimedeanNorm.ofBasis_apply_basis]
          norm_num)
  have h2_mem : (b 1 + (p : ℚ_[p]) • b 0) ∈ liftFiltration ℤ_[p] ℚ_[p] (stdPadicLattice p) η 2 := by
    rw [← hb1_1, ← one_smul ℚ_[p] (b1 1), Module.Basis.extendOfIsFullLattice_apply]
    exact mem_liftFiltration_of_smul ℤ_[p] ℚ_[p] (stdPadicLattice p) η 1 (E1 1)
      (by rw [basisOfRes₀Lift_apply, hE1_res 1]
          exact (basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0).ne_zero 1)
      (by rw [dvrAddVal_one, zero_add, basisOfRes₀Lift_apply, hE1_res 1, basisOfRes₀_apply,
            hr1_v 1, hE0_val 1, NonarchimedeanNorm.ofBasis_apply_basis]; norm_num)
  have hge1 : ((1 : ℝ) : WithTop ℝ) ≤ χL (b 0) := by
    rw [← NonarchimedeanNorm.mem_toFiltration_iff, liftNorm_toFiltration_eq]
    have hdiff_mem : (p : ℚ_[p]) • b 0 ∈ liftFiltration ℤ_[p] ℚ_[p] (stdPadicLattice p) η 2 := by
      simpa [add_sub_cancel_left] using AddSubgroup.sub_mem _ h2_mem h1_mem
    have hcompat :=
      (isVectorSpaceFiltration_liftFiltration ℤ_[p] ℚ_[p] (stdPadicLattice p) η).2.2.2.2
        (p : ℚ_[p])⁻¹ ((p : ℚ_[p]) • b 0) (-1) 2 (by simp [hp_val]) hdiff_mem
    rwa [inv_smul_smul₀ hpK, show (-1 : ℝ) + 2 = 1 by norm_num] at hcompat
  have hge2 : ((2 : ℝ) : WithTop ℝ) ≤ χL (b 1) := by
    rwa [← NonarchimedeanNorm.mem_toFiltration_iff, liftNorm_toFiltration_eq]
  have hχL_eq : χL = NonarchimedeanNorm.ofBasis (dvrAddVal ℤ_[p] ℚ_[p]) b ![1, 2] :=
    witness_hasUnitSpread_liftNorm_eq p h₁ hr1_d hr1_v hge1 hge2
  have hχL_diag : χL.IsDiagonalizable :=
    ⟨b.reindex (Fin.castOrderIso (Module.finrank_fin_fun ℚ_[p]).symm).toEquiv,
      NonarchimedeanNorm.diagonalizes_reindex
        (hχL_eq ▸ NonarchimedeanNorm.diagonalizes_ofBasis b ![1, 2]) _⟩
  refine ⟨hχL_diag, fun heq ↦ ?_⟩
  have h1_le : (1 : WithTop ℝ) ≤ χL (E0 0).1 := by rw [hE0_val 0]; exact hge1
  have hne0 : res₀ (stdPadicLattice p) (E0 0) ≠ 0 := by
    rw [← basisOfRes₀_apply ℤ_[p] (stdPadicLattice p) E0 0]
    exact (basisOfRes₀ ℤ_[p] (stdPadicLattice p) E0).ne_zero 0
  have hval0 : η (res₀ (stdPadicLattice p) (E0 0)) = 0 := by
    rw [hr1_v 0, hE0_val 0, NonarchimedeanNorm.ofBasis_apply_basis]; rfl
  have hcontra : (1 : WithTop ℝ) ≤ 0 :=
    h1_le.trans ((le_reduceNorm ℤ_[p] ℚ_[p] (stdPadicLattice p) hχL_diag hne0).trans
      (by rw [heq, hval0]))
  exact absurd (WithTop.coe_le_coe.mp hcontra) (by norm_num)

end PadicWitnesses

end IsDiscreteValuationRing
