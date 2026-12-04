module

public import PaperLib.Algebra.BiHomLie.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Weights.IsSimple

/-!
# Low-Dimensional Simple Lie Algebras, `𝔰𝔩₂` Automorphisms, and Yau Twisting

This module develops low-dimensional Lie classification results, the adjoint conjugation
representation of `Aut(sl (Fin 2) K)` by `GL (Fin 2) K`, and simplicity of Yau twists of
finite-dimensional simple Lie algebras:

1. **Low-dimensional solvable/perfect Lie classification**
   (`LieAlgebra.lieSolvable_of_finrank_le_two`,
   `LieAlgebra.isSimple_of_finrank_eq_three_of_perfect`, `LieAlgebra.nonempty_lieEquiv_slFinTwo`):
   any finite-dimensional Lie algebra of dimension `≤ 2` is solvable, any perfect `3`-dimensional
   Lie algebra is simple, and over an algebraically closed field of characteristic zero every
   `3`-dimensional perfect Lie algebra is isomorphic to `sl (Fin 2) K`.
2. **Adjoint automorphisms and simplicity of `sl (Fin 2) K`**
   (`LieAlgebra.SpecialLinear.slFinTwoAd`, `LieAlgebra.SpecialLinear.slFinTwoAd_eq_refl_iff`,
   `LieAlgebra.SpecialLinear.slFinTwo_lieEquiv_eq_ad`,
   `LieAlgebra.SpecialLinear.isSimple_slFinTwo`): conjugation `X ↦ g * X * g⁻¹` by `GL (Fin 2) R`,
   its scalar kernel, surjectivity onto `Aut(sl (Fin 2) K)` when `(2 : K) ≠ 0`, and simplicity of
   `sl (Fin 2) K` when `(2 : K) ≠ 0`.
3. **Simplicity of Yau twists** (`PaperLib.BiHomAlgebra.isSimple_yauTwist`): in finite dimensions,
   the Yau twist of any simple Lie algebra by two commuting Lie algebra automorphisms is a simple
   multiplicative BiHom-Lie algebra.

## Main declarations

- `LieAlgebra.lieSolvable_of_finrank_le_two`
- `LieAlgebra.isSimple_of_finrank_eq_three_of_perfect`
- `LieAlgebra.nonempty_lieEquiv_slFinTwo`
- `LieAlgebra.SpecialLinear.slFinTwoAd`, `LieAlgebra.SpecialLinear.slFinTwoAd_val`,
  `LieAlgebra.SpecialLinear.slFinTwoAd_symm_val`, `LieAlgebra.SpecialLinear.slFinTwoAd_one`,
  `LieAlgebra.SpecialLinear.slFinTwoAd_mul`, `LieAlgebra.SpecialLinear.slFinTwoAd_symm_eq_inv`,
  `LieAlgebra.SpecialLinear.slFinTwoAd_scalar`, `LieAlgebra.SpecialLinear.slFinTwoAd_eq_refl_iff`,
  `LieAlgebra.SpecialLinear.slFinTwo_lieEquiv_eq_ad`,
  `LieAlgebra.SpecialLinear.isSimple_slFinTwo`
- `PaperLib.BiHomAlgebra.isSimple_yauTwist`
-/

@[expose] public section

namespace LieAlgebra

section LowDimClassification

private lemma isLieAbelian_of_finrank_le_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (hdim : Module.finrank K L ≤ 1) : IsLieAbelian L := ⟨fun x y ↦ by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_lie]
  · have hpos : 0 < Module.finrank K L := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, hx⟩
    have hsp : Submodule.span K ({x} : Set L) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hx).trans (by omega))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_top : y ∈ _)
    rw [lie_smul, lie_self, smul_zero]⟩

/-- Every finite-dimensional Lie algebra of dimension at most `2` over a field `K` is solvable. -/
theorem lieSolvable_of_finrank_le_two {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (hdim : Module.finrank K L ≤ 2) : LieAlgebra.IsSolvable L := by
  by_cases h1 : Module.finrank K L ≤ 1
  · have _ := isLieAbelian_of_finrank_le_one h1; exact inferInstance
  · let b : Module.Basis (Fin 2) K L := Module.finBasisOfFinrankEq K L (by omega)
    let w : L := ⁅b 0, b 1⁆
    have hD1_le : (derivedSeries K L 1 : Submodule K L) ≤ Submodule.span K ({w} : Set L) := by
      rw [coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      have hrep : ∀ z : L, z = b.repr z 0 • b 0 + b.repr z 1 • b 1 := fun z ↦
        (b.sum_repr z).symm.trans (Fin.sum_univ_two fun i ↦ b.repr z i • b i)
      have hbr : ⁅x, y⁆ = (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) • w := by
        conv_lhs => rw [hrep x, hrep y]
        have h10 : ⁅b 1, b 0⁆ = -w := by rw [← lie_skew]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h10, smul_zero, zero_add,
          add_zero, smul_neg, smul_smul, w, sub_eq_add_neg, ← neg_smul, ← add_smul]
        congr 1; ring
      rw [hbr]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hD1_dim : Module.finrank K (derivedSeries K L 1) ≤ 1 :=
      (Submodule.finrank_mono hD1_le).trans (by
        by_cases hw : w = 0
        · rw [Submodule.span_eq_bot.mpr (fun _ hx ↦ hx ▸ hw), finrank_bot]; exact zero_le_one
        · exact (finrank_span_singleton hw).le)
    have hD1_ab : IsLieAbelian (derivedSeries K L 1) := isLieAbelian_of_finrank_le_one hD1_dim
    exact (LieAlgebra.isSolvable_iff K L).mpr ⟨2, by
      rw [derivedSeries_def, show (2 : ℕ) = 1 + 1 by rfl, ← abelian_iff_derived_succ_eq_bot]
      exact hD1_ab⟩

/-- Any `3`-dimensional Lie algebra `L` over a field `K` that is perfect
(`derivedSeries K L 1 = ⊤`) is simple. -/
theorem isSimple_of_finrank_eq_three_of_perfect {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (hdim : Module.finrank K L = 3)
    (hperf : LieAlgebra.derivedSeries K L 1 = ⊤) : LieAlgebra.IsSimple K L := by
  let _ : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  refine ⟨fun I ↦ ?_, fun hAb ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hne_bot, hne_top⟩ := hnot
    have hI_pos : 0 < Module.finrank K I.toSubmodule := Nat.pos_iff_ne_zero.mpr <|
      ne_eq _ 0 ▸ Submodule.finrank_eq_zero.not.mpr fun h ↦
        hne_bot (LieSubmodule.toSubmodule_injective h)
    have hI_lt : Module.finrank K I.toSubmodule < 3 := by
      simpa [hdim] using Submodule.finrank_lt fun h ↦ hne_top (LieSubmodule.toSubmodule_injective h)
    have hQ_add : Module.finrank K (L ⧸ I.toSubmodule) + Module.finrank K I.toSubmodule = 3 := by
      simpa [hdim] using Submodule.finrank_quotient_add_finrank I.toSubmodule
    let _ : FiniteDimensional K I := FiniteDimensional.finiteDimensional_submodule I.toSubmodule
    let _ : FiniteDimensional K (L ⧸ I) :=
      FiniteDimensional.finiteDimensional_quotient I.toSubmodule
    let _ : LieAlgebra.IsSolvable L := LieAlgebra.isSolvable_of_isSolvable_ideal_quotient I
      (lieSolvable_of_finrank_le_two (by change Module.finrank K I.toSubmodule ≤ 2; omega))
      (lieSolvable_of_finrank_le_two (by change Module.finrank K (L ⧸ I.toSubmodule) ≤ 2; omega))
    exact (LieAlgebra.derivedSeries_lt_top_of_solvable K L).ne hperf
  · exact bot_ne_top (((LieAlgebra.abelian_iff_derived_one_eq_bot (I := (⊤ : LieIdeal K L))).mp
      ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mpr hAb)).symm.trans hperf)

/-- Over an algebraically closed field of characteristic zero, every `3`-dimensional perfect Lie
algebra is isomorphic to `sl (Fin 2) K`. -/
theorem nonempty_lieEquiv_slFinTwo {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] (hdim : Module.finrank K L = 3)
    (hperf : LieAlgebra.derivedSeries K L 1 = ⊤) :
    Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) := by
  let _ : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  let _ : LieAlgebra.IsSimple K L := isSimple_of_finrank_eq_three_of_perfect hdim hperf
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  let H : LieSubalgebra K L := LieSubalgebra.engel K x
  let _ : H.IsCartanSubalgebra := hx
  obtain ⟨α⟩ := TauCeti.LieAlgebra.IsKilling.nonempty_root_of_isSimple (K := K) (L := L) (H := H)
  obtain ⟨h, e, f, ht, -, -⟩ :=
    LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root α)
  have hli : LinearIndependent K ![e, f, h] := TauCeti.linearIndependent_isSl2Triple ht
  have hspan : ⊤ ≤ Submodule.span K (Set.range ![e, f, h]) := top_le_iff.mpr
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]))
  let b : Module.Basis (Fin 3) K L := Module.Basis.mk hli hspan
  let φ : L →ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K := TauCeti.lieHomOfSl2Basis b
    (by rw [Module.Basis.mk_apply, Module.Basis.mk_apply, Module.Basis.mk_apply]; exact ht.lie_e_f)
    (by rw [Module.Basis.mk_apply, Module.Basis.mk_apply]; exact ht.lie_h_e_smul K)
    (by rw [Module.Basis.mk_apply, Module.Basis.mk_apply]; exact ht.lie_lie_smul_f K)
    (TauCeti.slFinTwoBasis K 0) (TauCeti.slFinTwoBasis K 1) (TauCeti.slFinTwoBasis K 2)
    (TauCeti.lie_slFinTwoBasis_zero_one K) (TauCeti.lie_slFinTwoBasis_two_zero K)
    (TauCeti.lie_slFinTwoBasis_two_one K)
  have hφ_eq : φ.toLinearMap =
      (b.equiv (TauCeti.slFinTwoBasis K) (Equiv.refl (Fin 3))).toLinearMap := b.ext fun i ↦ by
    change φ (b i) = (b.equiv (TauCeti.slFinTwoBasis K) (Equiv.refl (Fin 3))) (b i)
    rw [Module.Basis.equiv_apply]; dsimp only [φ]; rw [TauCeti.lieHomOfSl2Basis_apply]
    fin_cases i <;> rfl
  let e' := LinearEquiv.ofBijective φ.toLinearMap
    (hφ_eq ▸ (b.equiv (TauCeti.slFinTwoBasis K) (Equiv.refl (Fin 3))).bijective)
  exact ⟨{ __ := e', map_lie' := φ.map_lie' }⟩

end LowDimClassification

namespace SpecialLinear

section AdjointAutomorphisms

private lemma gl_inv_mul_val {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g⁻¹.val * g.val = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]

private lemma gl_mul_inv_val {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g.val * g⁻¹.val = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]

/-- Adjoint conjugation automorphism `X ↦ g * X * g⁻¹` of `sl (Fin 2) R` associated to
`g : GL (Fin 2) R`. -/
def slFinTwoAd {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    sl (Fin 2) R ≃ₗ⁅R⁆ sl (Fin 2) R where
  toFun X := ⟨g.val * X.val * g⁻¹.val, by
    rw [mem_sl_iff, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_inv_mul_val g,
      Matrix.one_mul, mem_sl_iff.mp X.2]⟩
  invFun X := ⟨g⁻¹.val * X.val * g.val, by
    rw [mem_sl_iff, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_mul_inv_val g,
      Matrix.one_mul, mem_sl_iff.mp X.2]⟩
  left_inv X := Subtype.ext <| by
    calc g⁻¹.val * (g.val * X.val * g⁻¹.val) * g.val
        = (g⁻¹.val * g.val) * X.val * (g⁻¹.val * g.val) := by simp only [Matrix.mul_assoc]
      _ = X.val := by rw [gl_inv_mul_val g, Matrix.one_mul, Matrix.mul_one]
  right_inv X := Subtype.ext <| by
    calc g.val * (g⁻¹.val * X.val * g.val) * g⁻¹.val
        = (g.val * g⁻¹.val) * X.val * (g.val * g⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = X.val := by rw [gl_mul_inv_val g, Matrix.one_mul, Matrix.mul_one]
  map_add' _ _ := Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := Subtype.ext <| by simp
  map_lie' {X Y} := Subtype.ext <| by
    have h1 (A B : Matrix (Fin 2) (Fin 2) R) :
        (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val) = g.val * (A * B) * g⁻¹.val := by
      calc g.val * A * g⁻¹.val * (g.val * B * g⁻¹.val)
          = g.val * A * ((g⁻¹.val * g.val) * B) * g⁻¹.val := by simp only [Matrix.mul_assoc]
        _ = g.val * (A * B) * g⁻¹.val := by
            rw [gl_inv_mul_val g, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    change g.val * (X.val * Y.val - Y.val * X.val) * g⁻¹.val =
      (g.val * X.val * g⁻¹.val) * (g.val * Y.val * g⁻¹.val) -
        (g.val * Y.val * g⁻¹.val) * (g.val * X.val * g⁻¹.val)
    rw [h1, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]

@[simp, grind =]
theorem slFinTwoAd_val {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (X : sl (Fin 2) R) : (slFinTwoAd g X).val = g.val * X.val * g⁻¹.val := rfl

@[simp, grind =]
theorem slFinTwoAd_symm_val {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (X : sl (Fin 2) R) : ((slFinTwoAd g).symm X).val = g⁻¹.val * X.val * g.val := rfl

@[simp]
theorem slFinTwoAd_one {R : Type*} [CommRing R] :
    slFinTwoAd (1 : Matrix.GeneralLinearGroup (Fin 2) R) =
      (LieEquiv.refl : sl (Fin 2) R ≃ₗ⁅R⁆ sl (Fin 2) R) := by ext X i j; simp

theorem slFinTwoAd_mul {R : Type*} [CommRing R] (g h : Matrix.GeneralLinearGroup (Fin 2) R) :
    slFinTwoAd (g * h) = (slFinTwoAd h).trans (slFinTwoAd g) := by
  ext X i j; simp [Matrix.mul_assoc]

@[simp]
theorem slFinTwoAd_symm_eq_inv {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (slFinTwoAd g).symm = slFinTwoAd g⁻¹ := by ext X i j; simp

theorem slFinTwoAd_scalar {R : Type*} [CommRing R] (c : Rˣ) :
    slFinTwoAd (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
      (LieEquiv.refl : sl (Fin 2) R ≃ₗ⁅R⁆ sl (Fin 2) R) := by
  ext X i j
  have hc : (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹.val =
      Matrix.scalar (Fin 2) (c⁻¹ : Rˣ).1 := rfl
  simp only [slFinTwoAd_val, hc, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
      TauCeti.val_one_one_eq_neg_val_zero_zero, mul_neg, neg_mul, LieEquiv.refl_apply, neg_inj] <;>
    rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem slFinTwoAd_eq_refl_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin 2) K) :
    slFinTwoAd g = (LieEquiv.refl : sl (Fin 2) K ≃ₗ⁅K⁆ sl (Fin 2) K) ↔
      ∃ c : Kˣ, g = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ slFinTwoAd_scalar c⟩
  have hcomm : ∀ X : sl (Fin 2) K, g.val * X.val = X.val * g.val := fun X ↦ by
    have hX := congrArg (fun φ : sl (Fin 2) K ≃ₗ⁅K⁆ sl (Fin 2) K ↦ (φ X).val) hg
    simp only [slFinTwoAd_val, LieEquiv.refl_apply] at hX
    calc g.val * X.val
        = g.val * X.val * (g⁻¹.val * g.val) := by rw [gl_inv_mul_val g, Matrix.mul_one]
      _ = (g.val * X.val * g⁻¹.val) * g.val := by simp only [Matrix.mul_assoc]
      _ = X.val * g.val := by rw [hX]
  have h01 : g.val 0 1 = 0 := by
    have h := congrFun (congrFun (hcomm (singleSubSingle (0 : Fin 2) 1 (1 : K))) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, val_singleSubSingle, Matrix.sub_apply,
      Matrix.single_apply, Fin.isValue, Fin.ext_iff] at h; norm_num at h
    exact (mul_eq_zero.mp (by linear_combination -h : (2 : K) * g.val 0 1 = 0)).resolve_left h2
  have h10 : g.val 1 0 = 0 := by
    have h := congrFun (congrFun (hcomm (singleSubSingle (0 : Fin 2) 1 (1 : K))) 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, val_singleSubSingle, Matrix.sub_apply,
      Matrix.single_apply, Fin.isValue, Fin.ext_iff] at h; norm_num at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * g.val 1 0 = 0)).resolve_left h2
  have h00_11 : g.val 0 0 = g.val 1 1 := by
    have h := congrFun (congrFun (hcomm (single (0 : Fin 2) 1 zero_ne_one (1 : K))) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, val_single, Matrix.single_apply,
      Fin.isValue, Fin.ext_iff] at h; norm_num at h; exact h
  have hne : g.val 0 0 ≠ 0 := fun hz ↦ Matrix.GeneralLinearGroup.det_ne_zero g <| by
    rw [Matrix.det_fin_two, hz, h01, h10]; ring
  refine ⟨Units.mk0 (g.val 0 0) hne, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h00_11]

private lemma slFinTwo_sq_eq_smul_one {K : Type*} [Field K] (X : sl (Fin 2) K) :
    X.val * X.val = (X.val 0 0 * X.val 0 0 + X.val 0 1 * X.val 1 0) •
      (1 : Matrix (Fin 2) (Fin 2) K) := by
  have h11 : X.val 1 1 = -X.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero X
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring

private lemma slFinTwo_mul_eigen_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {h' e' : sl (Fin 2) K} (he0 : e' ≠ 0) (hhe : ⁅h', e'⁆ = (2 : K) • e') :
    h'.val * e'.val = e'.val ∧ e'.val * h'.val = -e'.val ∧
      h'.val * h'.val = (1 : Matrix (Fin 2) (Fin 2) K) := by
  set d : K := h'.val 0 0 * h'.val 0 0 + h'.val 0 1 * h'.val 1 0
  have hsq : h'.val * h'.val = d • (1 : Matrix (Fin 2) (Fin 2) K) := slFinTwo_sq_eq_smul_one h'
  have hbr : h'.val * e'.val - e'.val * h'.val = (2 : K) • e'.val := congrArg Subtype.val hhe
  have hanti : h'.val * e'.val + e'.val * h'.val = 0 := (smul_eq_zero.mp (by
    calc (2 : K) • (h'.val * e'.val + e'.val * h'.val)
        = h'.val * ((2 : K) • e'.val) + ((2 : K) • e'.val) * h'.val := by simp [smul_add]
      _ = (h'.val * h'.val) * e'.val - e'.val * (h'.val * h'.val) := by
            rw [← hbr]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hsq]; simp)).resolve_left h2
  have hhe_mul : h'.val * e'.val = e'.val := smul_right_injective (Matrix (Fin 2) (Fin 2) K) h2 (by
    dsimp only; rw [← hbr, two_smul]
    calc h'.val * e'.val + h'.val * e'.val
        = (h'.val * e'.val - e'.val * h'.val) + (h'.val * e'.val + e'.val * h'.val) := by abel
      _ = h'.val * e'.val - e'.val * h'.val := by rw [hanti, add_zero])
  have heh_mul : e'.val * h'.val = -e'.val := by
    calc e'.val * h'.val = (h'.val * e'.val + e'.val * h'.val) - h'.val * e'.val := by abel
      _ = -e'.val := by rw [hanti, zero_sub, hhe_mul]
  have hd_mul : (d - 1) • e'.val = 0 := by
    calc (d - 1) • e'.val = d • ((1 : Matrix (Fin 2) (Fin 2) K) * e'.val) - e'.val := by
          rw [sub_smul, one_smul, Matrix.one_mul]
      _ = (h'.val * h'.val) * e'.val - e'.val := by rw [← Matrix.smul_mul, ← hsq]
      _ = 0 := by rw [Matrix.mul_assoc, hhe_mul, hhe_mul, sub_self]
  exact ⟨hhe_mul, heh_mul, by
    rw [hsq, sub_eq_zero.mp ((smul_eq_zero.mp hd_mul).resolve_right fun h ↦ he0 (Subtype.ext h)),
      one_smul]⟩

private noncomputable def glOfCols {K : Type*} [Field K] (v₀ v₁ : Fin 2 → K)
    (hli : ∀ c₀ c₁ : K, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    Matrix.GeneralLinearGroup (Fin 2) K :=
  let G : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if j = 0 then v₀ i else v₁ i
  Matrix.GeneralLinearGroup.mkOfDetNeZero G <| fun h0 ↦ by
    obtain ⟨u, hu0, huG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨h0, h1⟩ := hli (u 0) (u 1) <| by
      ext i; have hi := congrFun huG i
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ite_true, one_ne_zero, ite_false, Pi.zero_apply] at hi
      simpa [mul_comm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact hu0 (by ext i; fin_cases i <;> assumption)

private lemma glOfCols_mulVec_zero {K : Type*} [Field K] (v₀ v₁ : Fin 2 → K)
    (hli : ∀ c₀ c₁ : K, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    Matrix.mulVec (glOfCols v₀ v₁ hli).val (Pi.single 0 (1 : K)) = v₀ := by
  ext i; simp [glOfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma glOfCols_mulVec_one {K : Type*} [Field K] (v₀ v₁ : Fin 2 → K)
    (hli : ∀ c₀ c₁ : K, c₀ • v₀ + c₁ • v₁ = 0 → c₀ = 0 ∧ c₁ = 0) :
    Matrix.mulVec (glOfCols v₀ v₁ hli).val (Pi.single 1 (1 : K)) = v₁ := by
  ext i; simp [glOfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma slFinTwoAd_eq_of_single {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin 2) K) {X Y : sl (Fin 2) K}
    (h0 : Matrix.mulVec (X.val * g.val) (Pi.single 0 (1 : K)) =
      Matrix.mulVec (g.val * Y.val) (Pi.single 0 (1 : K)))
    (h1 : Matrix.mulVec (X.val * g.val) (Pi.single 1 (1 : K)) =
      Matrix.mulVec (g.val * Y.val) (Pi.single 1 (1 : K))) :
    X = slFinTwoAd g Y := Subtype.ext <| by
  have hm : g.val * Y.val = X.val * g.val := Eq.symm <| by
    ext i j; fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 i
  rw [slFinTwoAd_val, hm, Matrix.mul_assoc, gl_mul_inv_val g, Matrix.mul_one]

/-- Every Lie algebra automorphism of `sl (Fin 2) K` over a field with `(2 : K) ≠ 0` is given by
adjoint conjugation by some element of `GL (Fin 2) K`. -/
theorem slFinTwo_lieEquiv_eq_ad {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (φ : sl (Fin 2) K ≃ₗ⁅K⁆ sl (Fin 2) K) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) K, φ = slFinTwoAd g := by
  let E : sl (Fin 2) K := single (0 : Fin 2) 1 zero_ne_one (1 : K)
  let F : sl (Fin 2) K := single (1 : Fin 2) 0 one_ne_zero (1 : K)
  let H : sl (Fin 2) K := singleSubSingle (0 : Fin 2) 1 (1 : K)
  let t : IsSl2Triple H E F := TauCeti.isSl2Triple_single zero_ne_one
  let e' : sl (Fin 2) K := φ E; let f' : sl (Fin 2) K := φ F; let h' : sl (Fin 2) K := φ H
  have he0 : e' ≠ 0 := fun h ↦ t.e_ne_zero (φ.injective (h.trans φ.map_zero.symm))
  have hf0 : f' ≠ 0 := fun h ↦ t.f_ne_zero (φ.injective (h.trans φ.map_zero.symm))
  have hhe : ⁅h', e'⁆ = (2 : K) • e' := by
    change ⁅φ H, φ E⁆ = (2 : K) • φ E; rw [← LieEquiv.map_lie, t.lie_h_e_smul K, map_smul]
  have hhf : ⁅-h', f'⁆ = (2 : K) • f' := by
    change ⁅-φ H, φ F⁆ = (2 : K) • φ F
    rw [neg_lie, ← LieEquiv.map_lie, t.lie_lie_smul_f K, map_neg, map_smul, neg_neg]
  obtain ⟨_, heh_mul, hsq⟩ := slFinTwo_mul_eigen_one h2 he0 hhe
  obtain ⟨hhf_mul', hfh_mul', _⟩ := slFinTwo_mul_eigen_one h2 hf0 hhf
  have hhf_mul : h'.val * f'.val = -f'.val := neg_eq_iff_eq_neg.mp
    (by rwa [show (-h').val * f'.val = -(h'.val * f'.val) from Matrix.neg_mul _ _] at hhf_mul')
  have hfh_mul : f'.val * h'.val = f'.val := neg_inj.mp
    (by rwa [show f'.val * (-h').val = -(f'.val * h'.val) from Matrix.mul_neg _ _] at hfh_mul')
  have hplus_ne : h'.val + 1 ≠ 0 := fun h0 ↦ by
    have htr : Matrix.trace h'.val = 0 := mem_sl_iff.mp h'.2
    rw [eq_neg_of_add_eq_zero_left h0, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin] at htr
    exact h2 (by simpa using neg_eq_zero.mp htr)
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin 2, (h'.val + 1) i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hplus_ne (Matrix.ext hall)
  let vpos : Fin 2 → K := Matrix.mulVec (h'.val + 1) (Pi.single j₀ (1 : K))
  have hvpos_ne : vpos ≠ 0 := fun hz ↦ hij <| by
    have hc := congrFun hz i₀
    change Matrix.mulVec (h'.val + 1) (Pi.single j₀ (1 : K)) i₀ = 0 at hc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc; fin_cases j₀ <;> simpa using hc
  have hvpos_eig : Matrix.mulVec h'.val vpos = vpos := by
    have hmul : (h'.val - 1) * (h'.val + 1) = 0 := by
      calc (h'.val - 1) * (h'.val + 1) = h'.val * h'.val + h'.val - h'.val - 1 := by
            simp [Matrix.sub_mul, Matrix.mul_add]
        _ = 0 := by rw [hsq]; abel
    have hz : Matrix.mulVec (h'.val - 1) vpos = 0 := by
      rw [show vpos = Matrix.mulVec (h'.val + 1) (Pi.single j₀ (1 : K)) from rfl,
        Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
  let vneg : Fin 2 → K := Matrix.mulVec f'.val vpos
  have hevpos : Matrix.mulVec e'.val vpos = 0 := (smul_eq_zero.mp <| by
    calc (2 : K) • Matrix.mulVec e'.val vpos
        = Matrix.mulVec e'.val (Matrix.mulVec h'.val vpos) -
            Matrix.mulVec (e'.val * h'.val) vpos := by
            rw [two_smul, hvpos_eig, heh_mul, Matrix.neg_mulVec, sub_neg_eq_add]
      _ = 0 := by rw [Matrix.mulVec_mulVec, sub_self]).resolve_left h2
  have hvneg_eig : Matrix.mulVec h'.val vneg = -vneg := by
    calc Matrix.mulVec h'.val vneg = Matrix.mulVec (h'.val * f'.val) vpos := by simp [vneg]
      _ = -vneg := by rw [hhf_mul, Matrix.neg_mulVec]
  have hevneg : Matrix.mulVec e'.val vneg = vpos := by
    have hef : e'.val * f'.val - f'.val * e'.val = h'.val := congrArg Subtype.val <| by
      change ⁅φ E, φ F⁆ = φ H; rw [← LieEquiv.map_lie, t.lie_e_f]
    calc Matrix.mulVec e'.val vneg
        = Matrix.mulVec (h'.val + f'.val * e'.val) vpos := by
            simp only [vneg, Matrix.mulVec_mulVec, ← hef, sub_add_cancel]
      _ = vpos := by
            rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hvpos_eig, hevpos,
              Matrix.mulVec_zero, add_zero]
  have hfvneg : Matrix.mulVec f'.val vneg = 0 := by
    have hfsq : f'.val * f'.val = 0 := (smul_eq_zero.mp (by
      calc (2 : K) • (f'.val * f'.val)
          = (f'.val * h'.val) * f'.val - f'.val * (h'.val * f'.val) := by
              rw [two_smul, hfh_mul, hhf_mul, Matrix.mul_neg, sub_neg_eq_add]
        _ = 0 := by rw [Matrix.mul_assoc, sub_self])).resolve_left h2
    calc Matrix.mulVec f'.val vneg = Matrix.mulVec (f'.val * f'.val) vpos := by simp [vneg]
      _ = 0 := by rw [hfsq, Matrix.zero_mulVec]
  have hvneg_ne : vneg ≠ 0 := fun hz ↦ hvpos_ne <| by rw [← hevneg, hz, Matrix.mulVec_zero]
  have hli : ∀ c₀ c₁ : K, c₀ • vpos + c₁ • vneg = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hcomb ↦ by
    have heig : c₀ • vpos - c₁ • vneg = 0 := calc
      c₀ • vpos - c₁ • vneg = Matrix.mulVec h'.val (c₀ • vpos + c₁ • vneg) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hvpos_eig, hvneg_eig,
              smul_neg, sub_eq_add_neg]
      _ = 0 := by rw [hcomb, Matrix.mulVec_zero]
    have hc0 : (2 : K) • (c₀ • vpos) = 0 := by
      rw [two_smul]
      calc c₀ • vpos + c₀ • vpos = (c₀ • vpos + c₁ • vneg) + (c₀ • vpos - c₁ • vneg) := by abel
        _ = 0 := by rw [hcomb, heig, add_zero]
    have hc1 : (2 : K) • (c₁ • vneg) = 0 := by
      rw [two_smul]
      calc c₁ • vneg + c₁ • vneg = (c₀ • vpos + c₁ • vneg) - (c₀ • vpos - c₁ • vneg) := by abel
        _ = 0 := by rw [hcomb, heig, sub_zero]
    exact ⟨(smul_eq_zero.mp ((smul_eq_zero.mp hc0).resolve_left h2)).resolve_right hvpos_ne,
      (smul_eq_zero.mp ((smul_eq_zero.mp hc1).resolve_left h2)).resolve_right hvneg_ne⟩
  let g : Matrix.GeneralLinearGroup (Fin 2) K := glOfCols vpos vneg hli
  have hg0 : Matrix.mulVec g.val (Pi.single 0 (1 : K)) = vpos := glOfCols_mulVec_zero _ _ _
  have hg1 : Matrix.mulVec g.val (Pi.single 1 (1 : K)) = vneg := glOfCols_mulVec_one _ _ _
  have he_conj : e' = slFinTwoAd g E := slFinTwoAd_eq_of_single g
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg0, hevpos,
      show Matrix.mulVec E.val (Pi.single 0 (1 : K)) = 0 by
        ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      Matrix.mulVec_zero])
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg1, hevneg,
      show Matrix.mulVec E.val (Pi.single 1 (1 : K)) = Pi.single 0 (1 : K) by
        ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two], hg0])
  have hf_conj : f' = slFinTwoAd g F := slFinTwoAd_eq_of_single g
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg0,
      show Matrix.mulVec F.val (Pi.single 0 (1 : K)) = Pi.single 1 (1 : K) by
        ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two], hg1])
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg1, hfvneg,
      show Matrix.mulVec F.val (Pi.single 1 (1 : K)) = 0 by
        ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      Matrix.mulVec_zero])
  exact ⟨g, LieEquiv.ext fun x ↦ congrArg (fun ψ : sl (Fin 2) K →ₗ⁅K⁆ sl (Fin 2) K ↦ ψ x)
    (TauCeti.lieHom_ext_slFinTwo (φ := φ.toLieHom) (ψ := (slFinTwoAd g).toLieHom) he_conj hf_conj)⟩

end AdjointAutomorphisms

/-- Over any field `K` with `(2 : K) ≠ 0`, `sl (Fin 2) K` is a simple Lie algebra. -/
theorem isSimple_slFinTwo {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    LieAlgebra.IsSimple K (sl (Fin 2) K) := by
  refine LieAlgebra.isSimple_of_finrank_eq_three_of_perfect
    (by rw [TauCeti.finrank_sl, Fintype.card_fin]; norm_num) (eq_top_iff.mpr fun X _ ↦ ?_)
  change X ∈ (LieAlgebra.derivedSeries K (sl (Fin 2) K) 1 : Submodule K (sl (Fin 2) K))
  rw [LieAlgebra.coe_derivedSeries_one_eq]; let b := TauCeti.slFinTwoBasis K
  have hX : X = b.repr X 0 • b 0 + b.repr X 1 • b 1 + b.repr X 2 • b 2 :=
    (b.sum_repr X).symm.trans (Fin.sum_univ_three fun i ↦ b.repr X i • b i)
  have hm : ∀ u v : sl (Fin 2) K, ⁅u, v⁆ ∈ Submodule.span K
      {⁅x, y⁆ | (x : sl (Fin 2) K) (y : sl (Fin 2) K)} := fun u v ↦
    Submodule.subset_span ⟨u, v, rfl⟩
  rw [hX, (TauCeti.lie_slFinTwoBasis_zero_one K).symm,
    show b 0 = (2 : K)⁻¹ • ⁅b 2, b 0⁆ by
      rw [TauCeti.lie_slFinTwoBasis_two_zero K, smul_smul, inv_mul_cancel₀ h2, one_smul],
    show b 1 = (-(2 : K)⁻¹) • ⁅b 2, b 1⁆ by
      rw [TauCeti.lie_slFinTwoBasis_two_one K, smul_neg, smul_smul, neg_mul,
        inv_mul_cancel₀ h2, neg_smul, one_smul, neg_neg]]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (hm _ _))) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hm _ _))))
    (Submodule.smul_mem _ _ (hm _ _))

end SpecialLinear

end LieAlgebra

namespace PaperLib.BiHomAlgebra

section YauTwistSimplicity

/-- In finite dimensions, the Yau twist of a simple Lie algebra by two commuting Lie algebra
automorphisms is a simple multiplicative BiHom-Lie algebra. -/
theorem isSimple_yauTwist {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (α β : L ≃ₗ⁅K⁆ L) [hS : LieAlgebra.IsSimple K L]
    (hcomm : ∀ x : L, α (β x) = β (α x)) :
    (yauTwistLie α.toLieHom β.toLieHom hcomm).IsSimple := by
  have _ := isBiHomLieAlgebra_yauTwistLie α.toLieHom β.toLieHom hcomm
  refine ⟨?_, fun I ↦ ?_⟩
  · have hna : ¬ ∀ x y : L, ⁅x, y⁆ = 0 := fun h ↦ hS.non_abelian ⟨h⟩
    push Not at hna; obtain ⟨u, v, huv⟩ := hna
    exact ⟨α.symm u, β.symm v, by simpa [yauTwistLie_mul] using huv⟩
  · have hβ_surj : Set.SurjOn β.toLinearMap I.toSubmodule I.toSubmodule :=
      (LinearMap.injOn_iff_surjOn fun x hx ↦ I.rightTwist_mem hx).mp fun _ _ _ _ h ↦ β.injective h
    have hβ_symm : ∀ {v : L}, v ∈ I → β.symm v ∈ I := fun {v} hv ↦ by
      obtain ⟨w, hw, hwv⟩ := hβ_surj hv
      exact (β.injective (by change β w = β (β.symm v); rw [β.apply_symm_apply]; exact hwv)) ▸ hw
    let J : LieIdeal K L :=
      { toSubmodule := I.toSubmodule
        lie_mem := fun {u v} hv ↦ by
          have hmem := I.mul_mem_left (α.symm u) (hβ_symm hv)
          change (yauTwistLie α.toLieHom β.toLieHom hcomm).mul (α.symm u) (β.symm v) ∈ I.toSubmodule
            at hmem
          simpa [yauTwistLie_mul] using hmem }
    rcases hS.eq_bot_or_eq_top J with hbot | htop
    · left; exact BiHomIdeal.ext fun x ↦
        SetLike.ext_iff.mp (congrArg LieSubmodule.toSubmodule hbot) x
    · right; exact BiHomIdeal.ext fun x ↦
        SetLike.ext_iff.mp (congrArg LieSubmodule.toSubmodule htop) x

end YauTwistSimplicity

end PaperLib.BiHomAlgebra
